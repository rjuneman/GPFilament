/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CycleFamilyWave
public import GPFilament.Approximation.CycleFamilyErrors
public import GPFilament.Approximation.CurveStepFamilyUpdate

/-! # The stage record and its restrictions to individual parameters -/

@[expose] public noncomputable section

open Set Metric Function Filter ContinuousLinearMap
open scoped ContDiff Topology

namespace GPFilament.CycleFamily

open PhaseKernel GPFilament.Cycle CycleWave
open FarSource (Field)
open ProfileUpdate (uSet)

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem paramJet_add_on {V : Set P} {T : ℝ} {a b : P → Field}
    {j : ℕ} {p : P} {v : Fin j → P} (hV : IsOpen V)
    (ha : IsSmoothSlabFamily V T a) (hb : IsSmoothSlabFamily V T b) (hp : p ∈ V) :
    EqOn (uncurry (paramJet V (a+b) j v p))
      (uncurry (paramJet V a j v p + paramJet V b j v p)) (univ ×ˢ Icc 0 T) := by
  intro z hz
  have smooth {f : P → Field} (hf : IsSmoothSlabFamily V T f) :
      ContDiffOn ℝ ∞ (fun q ↦ f q z.1 z.2) V :=
    hf.comp (show ContDiffOn ℝ ∞ (fun q : P ↦ (q,z.1,z.2)) V by fun_prop)
      (fun _ hq ↦ ⟨hq,hz⟩)
  change iteratedFDerivWithin ℝ j ((fun q ↦ a q z.1 z.2) + (fun q ↦ b q z.1 z.2)) V p v =
    paramJet V a j v p z.1 z.2 + paramJet V b j v p z.1 z.2
  rw [iteratedFDerivWithin_add_apply (((smooth ha) p hp).of_le (by simp))
    (((smooth hb) p hp).of_le (by simp)) hV.uniqueDiffOn hp]
  rfl

theorem family_stage_mono {w : ℝ → ℝ} {hw : IsVortexProfile w} {L r₀ ρ₀ ρ₁ G A : ℝ} [Fact (0 < L)]
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)}
    {b : ℝ → Background} {C₀ : ℕ → ℝ} {V : Set P} {S : SettingFamily P} {m n : ℕ} {X : StageFamily P}
    (h : IsStageFamily hw V L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m G A X) (hn : n ≤ m) :
    IsStageFamily hw V L r₀ ρ₀ ρ₁ 𝔾 b C₀ S n G A X := by
  refine ⟨CurveStep.family_base_mono h.toIsFamilyBase hn,fun p hp ↦ TubeStep.stage_mono (h.member p hp) hn,h.field,?_,?_⟩
  · rcases h.wave with ⟨B,β,hB,hBe,hBA,hβ,hβe,hprod,hs,hsm,hw⟩
    exact ⟨B,β,hB,hBe,hBA,hβ,hβe,hprod,fun j hj p hp v hv ↦ TubeStep.slab_mono (hs j (hj.trans hn) p hp v hv) hn,
      hsm,fun j hj p hp v hv ↦ TubeStep.wave_order (hw j (hj.trans hn) p hp v hv) hn⟩
  · rcases h.tube with ⟨Φ,β,hph,hf,hr,B,hB,hB₁,hBA,hi⟩
    exact ⟨Φ,β,⟨hph.1,fun k hk ↦ hph.2 k (hk.trans hn)⟩,hf,TubeComparison.field_mono hr hn le_rfl,
      B,hB,hB₁,hBA,hi.mono hn le_rfl⟩

private def axSlice (p : P) : (ℝ × ℝ) →ᴬ[ℝ] (ℝ × (ℝ × P)) where
  toFun := fun v ↦ (v.1,v.2,p)
  linear := ((fst ℝ ℝ ℝ).prod ((snd ℝ ℝ ℝ).prod (0 : (ℝ × ℝ) →L[ℝ] P))).toLinearMap
  map_vadd' := fun x y ↦ by simp [Prod.add_def]
  cont := continuous_fst.prodMk (continuous_snd.prodMk continuous_const)

private theorem norm_axSlice (p : P) : ‖(axSlice p).contLinear‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
  change ‖(x.1,x.2,(0 : P))‖ ≤ 1*‖x‖
  simp [Prod.norm_def]

private theorem family_symbol_slice {V : Set P} {T B a : ℝ} {R : Set ℝ²} {m : ℕ}
    {f : (ℝ × ℝ × P) → ℝ² → ℝ} (hT : 0 < T) (hu : UniqueDiffOn ℝ V)
    {p : P} (hp : p ∈ V) (hR : IsOpen R)
    (hf : IsSymbol m B a (uSet (Icc 0 T ×ˢ V)) R f) :
    IsSymbol m B a (uSet (Icc 0 T)) R (fun v y ↦ f (v.1,v.2,p) y) := by
  have hm : MapsTo (axSlice p) (uSet (Icc 0 T)) (uSet (Icc 0 T ×ˢ V)) :=
    fun _ hx ↦ ⟨hx.1,hx.2,hp⟩
  exact TubeComparison.pull_symbol (axSlice p) (norm_axSlice p) hm
    (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT))
    (uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc hT).prod hu)) hR hf

private theorem phase_slice {V : Set P} {L ρ₀ : ℝ} {b : ℝ → Background} {C₀ : ℕ → ℝ}
    {S : SettingFamily P} {Y : StageFamily P} {m : ℕ}
    {Φ : ℝ → ℝ × P → ℝ² → ℝ} {β : ℝ → ℝ × P → ℝ}
    (hT : 0 < S.T) (hu : UniqueDiffOn ℝ V) {p : P} (hp : p ∈ V)
    (h : IsFamilyPhase V L ρ₀ b C₀ S m Y Φ β) :
    IsStagePhase L ρ₀ b C₀ (S.member p) m (Y.member p) (fun s t ↦ Φ s (t,p)) (fun s t ↦ β s (t,p)) := by
  let B := axSlice p
  let K := (univ : Set ℝ) ×ˢ (Icc 0 S.T ×ˢ V)
  let Kslice := (univ : Set ℝ) ×ˢ Icc 0 S.T
  have hK : UniqueDiffOn ℝ K := uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc hT).prod hu)
  have hI : UniqueDiffOn ℝ Kslice := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have hB : MapsTo B Kslice K := fun _ hz ↦ ⟨hz.1,hz.2,hp⟩
  refine ⟨⟨fun t ht ↦ h.1.phase (t,p) ⟨ht,hp⟩,fun t ht ↦ h.1.periodic (t,p) ⟨ht,hp⟩,
    h.1.smooth_axis.comp B.contDiff.contDiffOn hB⟩,?_⟩
  intro k hk
  let Q := h.2 k hk
  refine ⟨?_,⟨?_,?_⟩⟩
  · intro j hj hj' z hz
    have H := affine_iterated_bound (n := j) B hK hI hB hz (h.1.smooth_axis.of_le (by simp))
    exact H.trans ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (norm_axSlice p))).trans
      (Q.axis j hj hj' (B z) (hB hz)))
  · exact Q.rest.smooth.comp
      ((B.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun z hz ↦ ⟨hB hz.1,hz.2⟩)
  · intro j l hj s t ht y hy hy'
    let D : Set ℝ² := {y | 0 < ‖y‖ ∧ ‖y‖ < ρ₀}
    have hd : IsOpen D := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have H := partial_iterated_smooth hK hd (show y ∈ D from ⟨hy,hy'⟩) Q.rest.smooth l
    have H' := affine_iterated_bound (n := j) B hK hI hB
      (show (s,t) ∈ Kslice from ⟨mem_univ _,ht⟩) (H.of_le (by simp))
    exact H'.trans ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (norm_axSlice p))).trans
      (Q.rest.bound j l hj s (t,p) ⟨ht,hp⟩ y hy hy'))

def installFamilyWave (Y : StageFamily P) (U : P → ℝ³ → ℝ → ℂ) (χ a b : P → Field) : StageFamily P :=
  {Y with U, χ, a, b}

set_option maxHeartbeats 1300000 in
theorem install_family_wave {w : ℝ → ℝ} {hw : IsVortexProfile w} {L r₀ ρ₀ ρ₁ G A : ℝ} [Fact (0 < L)]
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)}
    {b : ℝ → Background} {C₀ : ℕ → ℝ} {V : Set P} {S : SettingFamily P} {m : ℕ} {Y : StageFamily P}
    {U : P → ℝ³ → ℝ → ℂ} {χ a b' : P → Field}
    {Φ : ℝ → ℝ × P → ℝ² → ℝ} {βₐ : ℝ → ℝ × P → ℝ}
    (hV : IsOpen V) (hT : 0 < S.T)
    (hBase : IsFamilyBase w V L r₀ ρ₁ 𝔾 b S m G A Y)
    (hPhase : IsFamilyPhase V L ρ₀ b C₀ S m Y Φ βₐ)
    (hU : SmoothFamily V (S.c*S.T) U) (hχ : IsSmoothSlabFamily V (S.c*S.T) χ)
    (hZero : ∀ p ∈ V, ∀ x, ∀ t ∈ Icc 0 (S.c*S.T), U p x t = 0 →
      ∀ᶠ z in 𝓝[V ×ˢ univ ×ˢ Icc 0 (S.c*S.T)] (p,x,t), χ z.1 z.2.1 z.2.2 = 1)
    (hIn : ∀ p ∈ V, IsStageField hw L b (S.member p) (Y.member p)
      (fun s t ↦ Φ s (t,p)) (fun s t ↦ βₐ s (t,p)) (U p))
    (hCut : ∀ v ∈ uSet (Icc 0 S.T ×ˢ V), ∀ y ∈ ball 0 S.R,
      χ v.2.2 (point L b S Y v y) (S.c*v.2.1) = matchingCutoff 8 y)
    (hCore : IsFieldSymbol w m (S.ε^2*A*G) (-1) 0 (uSet (Icc 0 S.T ×ˢ V)) S.R
      (fun v y ↦ matchingCutoff 8 y * residual hw L b S Y Φ βₐ U v y))
    {A₀ : ℝ} (hA₀ : 0 ≤ A₀) (hA₁ : A₀ ≤ 1) (hAA : S.ε^2*A₀ ≤ A)
    (hImag : IsSymbol m (S.ε^4*A₀*G) 2 (uSet (Icc 0 S.T ×ˢ V)) (ball 0 S.R)
      (fun v y ↦ (cutResidual S.ε (S.c*S.T) (χ v.2.2) (U v.2.2) (point L b S Y v y) (S.c*v.2.1)).im)) :
    let Γ (p : P) (s t : ℝ) := (chartGeometry L (fun v : ℝ × P ↦ b v.1) S.u S.gᵤ S.lamᵤ s (t,p)).1
    let γ (p : P) (s t : ℝ) := (familyGeometry L b S Y s (t,p)).1
    let H₁ : P → Field := fun p ↦ realResidual S.ε S.T S.c (χ p) (U p)
    let H₂ : P → Field := fun p ↦ imagResidual S.ε S.T S.c (χ p) (U p)
    let F : P → Field := fun p ↦ source S.ε S.T S.c (χ p) (U p)
    (∀ p ∈ V, IsExteriorField L S.T S.c (2/3*S.ϱ) (Γ p) (γ p) (Y.α p) (Y.β p) (χ p) (U p)) →
    (∀ p ∈ V, IsExteriorWave L S.T S.ε (3/4*S.ϱ) (Γ p) (γ p) (Y.α p) (Y.β p) (H₁ p) (H₂ p) (a p)) →
    (∀ f ∈ ({F,H₂,a,b'} : Set (P → Field)), IsSmoothSlabFamily V S.T f) →
    ∀ B β, 0 ≤ B → B ≤ S.ε^2*G → B ≤ A*G → 0 ≤ β → β ≤ S.ε^2*G → β*B ≤ S.ε^3*A*G →
    OnJets V m Y.β (HasSlabBound S.T m β) →
    IsOuterWaveFamily V m S.ε S.T m A B (S.ε*A*G) F H₂ a b' →
    IsStageFamily hw V L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m G A (installFamilyWave Y U χ a b') := by
  intro Γ γ H₁ H₂ F hExt hWave hSm B β hB hBe hBA hβ hβe hprod hβj hW
  let Z := installFamilyWave Y U χ a b'
  have hZ : IsFamilyBase w V L r₀ ρ₁ 𝔾 b S m G A Z :=
    ⟨fun p hp ↦ let H := hBase.base p hp; ⟨H.chart,H.start,H.near,H.rest,H.outer,H.correction⟩,
      hBase.near,hBase.rest,hBase.outer,hBase.correction⟩
  refine ⟨hZ,?_,⟨⟨hU,hχ⟩,hZero⟩,⟨B,β,hB,hBe,hBA,hβ,hβe,hprod,hβj,hSm,hW⟩,
    ⟨Φ,βₐ,hPhase,hIn,hCore,A₀,hA₀,hA₁,hAA,hImag⟩⟩
  intro p hp
  refine ⟨hZ.base p hp,⟨⟨slice_smooth_family hU hp,hχ.slice hp⟩,slice_field_zero hZero hp⟩,?_,?_⟩
  · exact ⟨hExt p hp,hWave p hp,B,β,hB,hBe,hBA,hβ,hβe,hprod,
      FarSourceFamily.onJets_value hβj hp,TubeStep.family_wave_zero hW p hp⟩
  · exact ⟨fun s t ↦ Φ s (t,p),fun s t ↦ βₐ s (t,p),phase_slice hT hV.uniqueDiffOn hp hPhase,hIn p hp,
      fun v hv y hy ↦ hCut (v.1,v.2,p) ⟨hv.1,hv.2,hp⟩ y hy,
      TubeStep.familyField_slice hT hV.uniqueDiffOn hp hCore,
      A₀,hA₀,hA₁,hAA,family_symbol_slice hT hV.uniqueDiffOn hp isOpen_ball hImag⟩

end GPFilament.CycleFamily

end
