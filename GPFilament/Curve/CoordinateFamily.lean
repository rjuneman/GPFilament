/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinatePerturbation
public import GPFilament.Curve.CoordinateVelocity

/-! # The constant-speed chart along an affine variation -/

@[expose] public noncomputable section

open Function Filter Set
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.Coordinate

open FieldChart FieldRecovery FieldMaps

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {L : ℝ} [Fact (0 < L)]
variable {r σ R K : ℝ} (S : Solver L r σ (R+1) K)
variable {b : Background} {f y : ℝ → ℝ²} {β βy δ 𝔠 a : ℝ}

/-- The tangent graph, speed and ambient curve of a perturbed state. -/
def affineInput (τ : ℝ) : Path L InputJet :=
  input L b f β δ 𝔠 + τ • perturbationJet L y βy

def affineTangentGraph (τ : ℝ) (s : ℝ) : ℝ :=
  recoveredTangentGraph S (affineInput (b := b) (f := f) (y := y) (β := β) (βy := βy) (δ := δ) (𝔠 := 𝔠) τ)
    (s : AddCircle L)

def affineSpeed (τ : ℝ) : ℝ :=
  S.speed (read L (affineInput (b := b) (f := f) (y := y) (β := β) (βy := βy) (δ := δ) (𝔠 := 𝔠) τ))

def affineCurve (τ : ℝ) : ℝ → ℝ³ :=
  b.graph (f + τ • y) (affineTangentGraph S (b := b) (f := f) (y := y) (β := β) (βy := βy) (δ := δ) (𝔠 := 𝔠) τ)

theorem affineInput_smooth (b : Background) (f y : ℝ → ℝ²) (β βy δ 𝔠 : ℝ) :
    ContDiff ℝ ∞ (affineInput (L := L) (b := b) (f := f) (y := y) (β := β) (βy := βy) (δ := δ) (𝔠 := 𝔠)) :=
  contDiff_const.add (contDiff_id.smul contDiff_const)

theorem affineInput_deriv (b : Background) (f y : ℝ → ℝ²) (β βy δ 𝔠 τ : ℝ) :
    HasDerivAt (affineInput (L := L) (b := b) (f := f) (y := y) (β := β) (βy := βy) (δ := δ) (𝔠 := 𝔠))
      (perturbationJet L y βy) τ := by
  unfold affineInput
  have h := (((hasDerivAt_id τ).smul_const (perturbationJet L y βy)).const_add (input L b f β δ 𝔠))
  rw [one_smul] at h
  exact h

theorem affineTangentGraph_smooth (hb : b.IsSmooth L a) (hf : IsSmoothPeriodic L f) (hy : IsSmoothPeriodic L y)
    {I : Set ℝ}
    (hI : ∀ τ ∈ I, affineInput (b := b) (f := f) (y := y) (β := β) (βy := βy) (δ := δ) (𝔠 := 𝔠) τ ∈ chartSet L σ (R+1)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ affineTangentGraph S (b := b) (f := f) (y := y) (β := β) (βy := βy)
      (δ := δ) (𝔠 := 𝔠) p.2 p.1) (univ ×ˢ I) := by
  let u := fun s ↦ (stateJet f β s,backgroundJet b δ 𝔠 s)
  let v := fun s ↦ (stateJet y βy s,(0 : BackgroundJet))
  have hu : IsSmoothPeriodic L u := ⟨input_smooth hb hf.smooth β δ 𝔠,input_periodic hb hf.periodic β δ 𝔠⟩
  have hv : IsSmoothPeriodic L v := perturbationJet_smooth_periodic hy βy
  exact affine_evaluation_smooth (recoveredTangentGraph_smooth S) (recoveredTangentGraph_translate S)
    hu hv hI

theorem affineCurve_smooth (hb : b.IsSmooth L a) (hf : IsSmoothPeriodic L f) (hy : IsSmoothPeriodic L y)
    {I : Set ℝ}
    (hI : ∀ τ ∈ I, affineInput (b := b) (f := f) (y := y) (β := β) (βy := βy) (δ := δ) (𝔠 := 𝔠) τ ∈ chartSet L σ (R+1)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ affineCurve S (b := b) (f := f) (y := y) (β := β) (βy := βy)
      (δ := δ) (𝔠 := 𝔠) p.2 p.1) (univ ×ˢ I) := by
  have hg := affineTangentGraph_smooth S hb hf hy hI
  have h0 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (f + p.2 • y) p.1) :=
    (hf.smooth.comp contDiff_fst).add (contDiff_snd.smul (hy.smooth.comp contDiff_fst))
  have h₁ (i : Fin 2) : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (f + p.2 • y) p.1 i) :=
    ((EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ).contDiff).comp h0
  change ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ b.c p.1 +
    affineTangentGraph S (b := b) (f := f) (y := y) (β := β) (βy := βy) (δ := δ) (𝔠 := 𝔠) p.2 p.1 • deriv b.c p.1 +
    (f + p.2 • y) p.1 0 • b.e₁ p.1 + (f + p.2 • y) p.1 1 • b.e₂ p.1) (univ ×ˢ I)
  exact (((hb.loop.framed.smooth.comp contDiff_fst).contDiffOn.add
    (hg.smul ((Field.smooth_deriv hb.loop.framed.smooth).comp contDiff_fst).contDiffOn)).add
      (((h₁ 0).smul (hb.loop.framed.smooth_fst.comp contDiff_fst))).contDiffOn).add
      (((h₁ 1).smul (hb.loop.framed.smooth_snd.comp contDiff_fst))).contDiffOn

/-- Every sufficiently small parameter yields the C7 chart with the solver's graph and speed. -/
theorem exists_affineChart {ρ ρ₁ ε : ℝ} {U : Set (Path L InputJet)}
    {𝔾 : Path L InputJet → Path L (ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾)
    (hε : ε ≤ ρ)
    (hgeom : ∀ {a δ 𝔠 β lam : ℝ} {b : Background}, b.IsSmooth L a → b.IsBounded L R δ 𝔠 →
        ∀ {f : ℝ → ℝ²} {g : ℝ → ℝ}, b.IsChart L ρ₁ f β g lam →
          (∀ s i, i ≤ 3 → ‖iteratedDeriv i f s‖ < ε) → |β| < ε → RecoveredGraph S b f g β lam δ 𝔠)
    (hb : b.IsSmooth L a) (hB : b.IsBounded L R δ 𝔠) (hf : IsSmoothPeriodic L f) (hy : IsSmoothPeriodic L y)
    (hs : ∀ s i, i ≤ 3 → ‖iteratedDeriv i f s‖ < ε) (hβ : |β| < ε) :
    ∃ d > 0, ∀ τ, |τ| < d →
      let p := affineInput (b := b) (f := f) (y := y) (β := β) (βy := βy) (δ := δ) (𝔠 := 𝔠) τ
      let g := affineTangentGraph S (b := b) (f := f) (y := y) (β := β) (βy := βy) (δ := δ) (𝔠 := 𝔠) τ
      let lam := affineSpeed S (b := b) (f := f) (y := y) (β := β) (βy := βy) (δ := δ) (𝔠 := 𝔠) τ
      p ∈ U ∧ p ∈ ready S ∧ b.IsChart L ρ₁ (f + τ • y) (β + τ*βy) g lam ∧
      (∀ s i, i ≤ 3 → ‖iteratedDeriv i (f + τ • y) s‖ < ε) ∧ |β + τ*βy| < ε ∧
      RecoveredGraph S b (f + τ • y) g (β + τ*βy) lam δ 𝔠 := by
  obtain ⟨d,hd,hsmall⟩ := input_perturbation_small (βy := βy) hf hy hs hβ
  refine ⟨d,hd,fun τ hτ ↦ ?_⟩
  intro p g lam
  have h := hf.add (hy.const_smul τ)
  obtain ⟨h₀,h₁⟩ := hsmall τ hτ
  have hp : input L b (f + τ • y) (β + τ*βy) δ 𝔠 = p := input_perturbation hb hf hy τ
  obtain ⟨hu,⟨⟨g',lam'⟩,hc,_⟩⟩ := h𝔾.chart hb hB h.smooth h.periodic
    (fun s i hi ↦ (h₀ s i hi).trans_le hε) (h₁.trans_le hε)
  dsimp only at hc
  have hgeom' := hgeom hb hB hc h₀ h₁
  have hg : g = g' := funext fun s ↦ by
    change S.graph (read L p) (s : AddCircle L) = _
    rw [← hp]
    exact hgeom'.graph s
  have hl : lam = lam' := by
    change S.speed (read L p) = _
    rw [← hp]
    exact hgeom'.speed
  rw [hg,hl]
  exact ⟨hp ▸ hu,hp ▸ hgeom'.ready,hc,h₀,h₁,hgeom'⟩

end GPFilament.Coordinate
