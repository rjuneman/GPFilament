/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.RelativePhaseAxisBounds

/-! # A single phase construction with bounds at every order -/

@[expose] public noncomputable section

open Set Function Filter MeasureTheory
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.RelativePhase

open PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

def tubeAxis (L ρ : ℝ) (lam : P → ℝ) (γ e₁ e₂ : ℝ → P → ℝ³) : ℝ × P → ℂ :=
  axisValue (familyCorrected L lam γ e₁ e₂) (familyError L lam γ e₁ e₂) ρ

def tubeRemainder (L : ℝ) (lam : P → ℝ) (γ e₁ e₂ : ℝ → P → ℝ³) : (ℝ × P) → ℝ² → ℝ :=
  radialRemainder (familyError L lam γ e₁ e₂)

structure TubePhaseData (L ρ : ℝ) (K : Set P) (lam : P → ℝ) (γ e₁ e₂ : ℝ → P → ℝ³) : Prop where
  smooth : ContDiffOn ℝ ∞ (tubeAxis L ρ lam γ e₁ e₂) (univ ×ˢ K)
  unit : ∀ p : ℝ × P, p ∈ univ ×ˢ K → ‖tubeAxis L ρ lam γ e₁ e₂ p‖ = 1
  representation : ∀ p : ℝ × P, p ∈ univ ×ˢ K → ∀ z ∈ puncturedDisc ρ,
    familyCorrected L lam γ e₁ e₂ (p,z) =
      tubeAxis L ρ lam γ e₁ e₂ p * unitExp (tubeRemainder L lam γ e₁ e₂ p z)
  limit : ∀ p : ℝ × P, p ∈ univ ×ˢ K → ∀ z ∈ puncturedDisc ρ,
    Tendsto (fun t : ℝ ↦ familyCorrected L lam γ e₁ e₂ (p,t • z)) (𝓝[>] 0)
      (𝓝 (tubeAxis L ρ lam γ e₁ e₂ p))
  smooth_remainder : ContDiffOn ℝ ∞ (fun q : (ℝ × P) × ℝ² ↦
    tubeRemainder L lam γ e₁ e₂ q.1 q.2) ((univ ×ˢ K) ×ˢ puncturedDisc ρ)
  derivative : ∀ p : ℝ × P, p ∈ univ ×ˢ K → ∀ z ∈ puncturedDisc ρ,
    fderiv ℝ (tubeRemainder L lam γ e₁ e₂ p) z = innerSL ℝ (familyError L lam γ e₁ e₂ (p,z))

set_option maxHeartbeats 650000 in
theorem prepare_data {L m ρ C : ℝ} (hL : 0 < L) (hm : 0 < m) (hρ : 0 < ρ) (hC : 0 ≤ C)
    {K : Set P} (hK : Convex ℝ K) (hu : UniqueDiffOn ℝ K)
    {N : ℕ} {M : ℕ → ℝ} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³}
    (hf : IsTubeFamily L N M m K lam γ e₁ e₂)
    (hsep : ∀ s, ∀ v ∈ K, ∀ z ∈ puncturedDisc ρ, ∀ t,
      tubePoint (γ · v) (e₁ · v) (e₂ · v) s z ≠ γ t v)
    (hg : IsTubeSymbol 0 C ρ 1 1 K (fun s v z ↦ familyError L lam γ e₁ e₂ ((s,v),z))) :
    TubePhaseData L ρ K lam γ e₁ e₂ := by
  let S : Set (ℝ × P) := univ ×ˢ K
  let V := puncturedDisc ρ
  let U := familyCorrected L lam γ e₁ e₂
  let g := familyError L lam γ e₁ e₂
  let b := tubeAxis L ρ lam γ e₁ e₂
  let R := tubeRemainder L lam γ e₁ e₂
  have H (p : ℝ × P) (hp : p ∈ S) :
      ‖b p‖ = 1 ∧ ∀ z ∈ V, U (p,z) = b p * unitExp (R p z) ∧
        Tendsto (fun t : ℝ ↦ U (p,t • z)) (𝓝[>] 0) (𝓝 (b p)) :=
    axisValue_representation hL hu hf hρ hC hsep hg p hp
  have hu₀ (p : ℝ × P) (hp : p ∈ S) : ‖b p‖ = 1 := (H p hp).1
  have hr₀ (p : ℝ × P) (hp : p ∈ S) (z : ℝ²) (hz : z ∈ V) :
      U (p,z) = b p * unitExp (R p z) := ((H p hp).2 z hz).1
  have hb : ContDiffOn ℝ ∞ b S := axisValue_smooth hL hm hK hu hf hρ hr₀
  have hU : ContDiffOn ℝ ∞ U (S ×ˢ V) := correctedPhase_family_smooth hL hm hK hu hf hsep
  have hg₀ (p : ℝ × P) (hp : p ∈ S) (z : ℝ²) (hz : z ∈ V) :
      ‖g (p,z)‖ ≤ C*‖z‖*logWeight ‖z‖ := by
    simpa only [norm_iteratedFDerivWithin_zero] using normal_base_bound hu hg 0 le_rfl p hp z hz
  have hR : ContDiffOn ℝ ∞ (fun p ↦ R p.1 p.2) (S ×ˢ V) :=
    radialRemainder_smooth (g := g) (U := U) (b := b) (convex_univ.prod hK)
      (uniqueDiffOn_univ.prod hu) hg.smooth hg₀ hU hb hu₀ hr₀
  have hDeriv (p : ℝ × P) (hp : p ∈ S) (z : ℝ²) (hz : z ∈ V) :
      fderiv ℝ (R p) z = innerSL ℝ (g (p,z)) := by
    have hmap : MapsTo (fun z ↦ (p,z)) V (S ×ˢ V) := fun z hz ↦ ⟨hp,hz⟩
    have hi : ContDiffOn ℝ ∞ (fun z : ℝ² ↦ (p,z)) V :=
      (contDiff_const.prodMk contDiff_id).contDiffOn
    have hs' := hR.comp hi hmap
    change ContDiffOn ℝ ∞ (R p) V at hs'
    have hBD : b p ≠ 0 := norm_ne_zero_iff.mp (by rw [hu₀ p hp]; norm_num)
    have hzD : DifferentiableAt ℝ (R p) z :=
      ((hs' z hz).contDiffAt ((puncturedDisc_open ρ).mem_nhds hz)).differentiableAt (by simp)
    have hUD : ∃ D : ℝ² →L[ℝ] ℂ, HasFDerivAt (fun y ↦ U (p,y)) D z ∧
        ∀ w, D w = Complex.I * (⟪g (p,z),w⟫_ℝ : ℂ) * U (p,z) :=
      correctedPhase_deriv hL (hf.framed p.2 hp.2) (hf.periodic p.2 hp.2).1 p.1 hz.1
        (hsep p.1 p.2 hp.2 z hz)
    exact radialRemainder_deriv (g := fun y ↦ g (p,y)) (U := fun y ↦ U (p,y))
      hBD hz hzD (hr₀ p hp) hUD
  have hlim (p : ℝ × P) (hp : p ∈ S) (z : ℝ²) (hz : z ∈ V) :
      Tendsto (fun t : ℝ ↦ U (p,t • z)) (𝓝[>] 0) (𝓝 (b p)) := ((H p hp).2 z hz).2
  exact @TubePhaseData.mk P _ _ L ρ K lam γ e₁ e₂ hb hu₀ hr₀ hlim hR hDeriv

set_option maxHeartbeats 850000 in
theorem prepare_relative_phase {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M : ℕ → ℝ) :
    ∃ ρ > 0, (∀ {K : Set P} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³},
      Convex ℝ K → UniqueDiffOn ℝ K → IsTubeFamily L 7 M m K lam γ e₁ e₂ →
      TubePhaseData L ρ K lam γ e₁ e₂) ∧
    ∀ N, ∃ C ≥ 0, ∀ {K : Set P} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³},
      Convex ℝ K → UniqueDiffOn ℝ K → IsTubeFamily L (N+7) M m K lam γ e₁ e₂ →
      TubePhaseData L ρ K lam γ e₁ e₂ →
      IsTubeSymbol N C ρ 2 1 K (fun s v z ↦ tubeRemainder L lam γ e₁ e₂ (s,v) z) ∧
      ∀ {β : ℝ × P → ℝ}, ContDiffOn ℝ ∞ β (univ ×ˢ K) →
        EqOn (unitExp ∘ β) (tubeAxis L ρ lam γ e₁ e₂) (univ ×ˢ K) →
        JetBound N (univ ×ˢ K) (fderivWithin ℝ β (univ ×ˢ K)) C := by
  obtain ⟨ρ₁,hρ₁,hE⟩ := normal_expansion (P := P) hL hm M
  obtain ⟨ρ₂,hρ₂,hB⟩ := biot_savart_expansion (P := P) hL hm M
  obtain ⟨ρ₃,hρ₃,hsep₀⟩ := tube_distance (P := P) hL hm M
  let ρ := min ρ₁ (min ρ₂ ρ₃)
  have hρ : 0 < ρ := lt_min hρ₁ (lt_min hρ₂ hρ₃)
  have h₁ : ρ ≤ ρ₁ := min_le_left _ _
  have h₂ : ρ ≤ ρ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : ρ ≤ ρ₃ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ρ,hρ,?_,?_⟩
  · intro K lam γ e₁ e₂ hK hu ht
    obtain ⟨C,hC,H⟩ := hE 0
    obtain ⟨hsep,hg⟩ := H hK hu (IsTubeFamily.of_le ht (by omega))
    exact prepare_data hL hm hρ hC hK hu ht
      (fun s v hv z hz ↦ hsep s v hv z ⟨hz.1,hz.2.trans_le h₁⟩) (hg.shrink h₁)
  intro N
  let z := radialAnchor ρ
  have hz : z ∈ puncturedDisc ρ := radialAnchor_mem hρ
  obtain ⟨C,hC,hCB⟩ := boundedFamily_jetBound (H := P) (E := ℝ³) (N+7) M
  have hδ : 0 < ‖z‖/4 := div_pos hz.1 (by norm_num)
  obtain ⟨B,hB₀,hAnchor⟩ := anchor_bounds (P := P) hL N (z := z) hδ hC
  obtain ⟨B',hB₀',hAnchor'⟩ := anchor_bounds (P := P) hL (N+1) (z := z) hδ hC
  obtain ⟨E,hExp⟩ := hB (N+1)
  obtain ⟨D,hD,hJet⟩ := phaseJet_anchor_bound (P := P) hL hm hC hB₀'
    (le_max_right E 0) (N+1) hz
  obtain ⟨A,hA,hErr⟩ := hE (N+1)
  let R := 2*A*‖z‖^2*logWeight ‖z‖
  let Q := max (2*A) (B+D+R)
  have hR : 0 ≤ R := by dsimp [R]; positivity [logWeight_nonneg ‖z‖]
  refine ⟨Q,by dsimp [Q]; positivity,?_⟩
  intro K lam γ e₁ e₂ hK hu ht hData
  let S : Set (ℝ × P) := univ ×ˢ K
  let J (p : ℝ × P) := phaseJet L (lam p.2) (γ · p.2) (e₁ · p.2) (e₂ · p.2) p.1 z
  let r (p : ℝ × P) := tubeRemainder L lam γ e₁ e₂ p z
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hu
  obtain ⟨_,hg₁⟩ := hErr hK hu (IsTubeFamily.of_le ht (by omega))
  have hg := hg₁.shrink h₁
  have hsep (p : ℝ × P) (hp : p.2 ∈ K) (t : ℝ) :
      ‖z‖/4 ≤ ‖tubeAnchor γ e₁ e₂ z p - γ t p.2‖ :=
    anchor_clearance hL hm hu ht (hsep₀ (by omega) hu ht) ⟨hz.1,hz.2.trans_le h₃⟩ p hp t
  have hsep' (p : ℝ × P) (hp : p.2 ∈ K) (t : ℝ) :
      tubeAnchor γ e₁ e₂ z p ≠ γ t p.2 :=
    sub_ne_zero.mp (norm_ne_zero_iff.mp (hδ.trans_le (hsep p hp t)).ne')
  have hγ := hCB ht.curve
  have he₁ := hCB ht.fst
  have he₂ := hCB ht.snd
  obtain ⟨_,hSlope⟩ := hAnchor hK hu (hγ.of_le_order (by omega)) (he₁.of_le_order (by omega))
    (he₂.of_le_order (by omega)) (fun p hp t _ ↦ hsep p hp t)
  obtain ⟨hSpatial,_⟩ := hAnchor' hK hu (hγ.of_le_order (by omega)) (he₁.of_le_order (by omega))
    (he₂.of_le_order (by omega)) (fun p hp t _ ↦ hsep p hp t)
  obtain ⟨_,hAmbient⟩ := hExp hK hu (IsTubeFamily.of_le ht (by omega))
  have heBound : IsTubeSymbol (N+1) (max E 0) ρ 1 1 K (fun s v z ↦
      loopBiotSavart L (γ · v) (tubeAnchor γ e₁ e₂ z (s,v)) -
      biotSavartMain L (lam v) (γ · v) (e₁ · v) (e₂ · v) s z) := by
    have H := hAmbient.shrink h₂
    exact ⟨H.smooth,fun n k hnk s v hv z hz hzρ ↦ (H.bound n k hnk s v hv z hz hzρ).trans (by
      gcongr; exact le_max_left _ _)⟩
  have hJ := hJet (K := K) (N₀ := N+7) (M := M) (lam := lam)
    (γ := γ) (e₁ := e₁) (e₂ := e₂) hu ht (hγ.of_le_order (by omega))
    (he₁.of_le_order (by omega)) (he₂.of_le_order (by omega)) hSpatial heBound
  change JetBound (N+1) S J D at hJ
  have hi : ContDiffOn ℝ ∞ (fun p : ℝ × P ↦ (p,z)) S :=
    (contDiff_id.prodMk contDiff_const).contDiffOn
  have hmz : MapsTo (fun p : ℝ × P ↦ (p,z)) S (S ×ˢ puncturedDisc ρ) := fun p hp ↦ ⟨hp,hz⟩
  have hrs := hData.smooth_remainder.comp hi hmz
  change ContDiffOn ℝ ∞ r S at hrs
  have hrb := (radialRemainder_family_base (g := familyError L lam γ e₁ e₂) hK hu hA hg hz).2
  have hRest : JetBound (N+1) S r R := ⟨hR,hrs,hrb⟩
  have hgN : IsTubeSymbol N A ρ 1 1 K (fun s v z ↦ familyError L lam γ e₁ e₂ ((s,v),z)) :=
    ⟨hg.smooth,fun n k hn ↦ hg.bound n k (by omega)⟩
  have hRestSymbol := radialRemainder_symbol hK hu hA hgN hData.smooth_remainder hData.derivative
  refine ⟨⟨hRestSymbol.smooth,fun n k hn s v hv z hz hzρ ↦
    (hRestSymbol.bound n k hn s v hv z hz hzρ).trans (by gcongr; exact le_max_left _ _)⟩,?_⟩
  intro β hβ hβe
  have hRepr (p : ℝ × P) (hp : p ∈ S) :
      familyCorrected L lam γ e₁ e₂ (p,z) = unitExp (β p) * unitExp (r p) := by
    have ha : unitExp (β p) = tubeAxis L ρ lam γ e₁ e₂ p := hβe hp
    rw [ha]
    exact hData.representation p hp z hz
  have H := axisLift_fderiv hL hρ hK hu ht hβ hsep' hRepr hJ.smooth hrs
  exact (((hSlope.add (jet_neg hS (jet_fderiv hS hJ)) hS).add
    (jet_neg hS (jet_fderiv hS hRest)) hS).mono (le_max_right _ _)).congr H

end GPFilament.RelativePhase

end
