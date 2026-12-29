/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.TubeStepStage
public import GPFilament.Approximation.EllipticSplit

/-! # The stage data and residual after inserting the radiative batch -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.TubeStep

open SymbolCalculus PhaseKernel ProfileUpdate TubeComparison WaveResidual InnerField

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × (ℝ × Unit)

def batchCorrection (S : StageSetting) (ψ : Family (ℝ × Unit)) : Family ℝ :=
  fun v y ↦ if v.2 ∈ Icc 0 S.T then cutProfile S.R ψ (enter v) y else 0

def insertBatch (S : StageSetting) (Y : StageData) (ψ : Family (ℝ × Unit)) : StageData :=
  {Y with Θ := Y.Θ+batchCorrection S ψ}

set_option maxHeartbeats 2600000 in
theorem finish_stage {w : ℝ → ℝ} (hw : IsVortexProfile w) {L r₀ ρ₀ ρ₁ m₀ : ℝ} [Fact (0 < L)]
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)}
    {b : ℝ → Background} {C₀ : ℕ → ℝ} {S : StageSetting} {m J n : ℕ}
    {A H H₂ H₅ U R₀ : ℝ} {Y : StageData} {Φ : ℝ → ℝ → ℝ² → ℝ} {β : ℝ → ℝ → ℝ}
    {M : ℕ → ℝ} {lam : ℝ × Unit → ℝ} {γ e₁ e₂ : ℝ → ℝ × Unit → ℝ³}
    {κ Ξ ψ : Family (ℝ × Unit)} {op : TubeCoefficients (ℝ × Unit)}
    (hm₀ : 0 < m₀) (hT : 0 < S.T) (hc : 0 < S.c) (hε : 0 < S.ε) (hR : 5 ≤ S.R)
    (hR₀ : S.ε*S.R ≤ m₀^2/(4*(m₀^2+|M 2|))) (hA : 0 ≤ A) (hA' : A ≤ 1) (hAε : A ≤ S.ε)
    (hH₅ : 0 ≤ H₅) (hH : H+H₅ ≤ U) (hH₂ : H₂+H₅ ≤ U) (hRate : R₀ ≤ U)
    (hY : IsStageBase w L r₀ ρ₁ 𝔾 b S m H (S.ε^(1/4:ℝ)*A) Y)
    (hPhase : IsStagePhase L ρ₀ b C₀ S m Y Φ β)
    (hTube : IsTubeFamily L (n+3) M m₀ (tubeTimes S.T) lam γ e₁ e₂)
    (hOp : IsCurveOperator S.ε S.c S.R S.T univ γ e₁ e₂ op)
    (hBg : IsSmallBackground w m H₂ S.ε (tubeTimes S.T) S.R κ Ξ)
    (heκ : ∀ v ∈ uSet (Icc 0 S.T), ∀ y, stageExponent w L b S Y Φ β v y = κ (enter v) y)
    (heΞ : ∀ v ∈ uSet (Icc 0 S.T), ∀ y, stageCorrection hw L b S Y v y = Ξ (enter v) y)
    (hPoint : ∀ v ∈ uSet (tubeTimes S.T), ∀ y,
      WaveResidual.pulled S.ε γ e₁ e₂ (fun x _ ↦ x) v y = stagePoint L b S Y (leave v) y)
    (hψ₀ : ∀ v, ψ v 0 = 0)
    (hψP : ∀ s, ∀ q ∈ tubeTimes S.T, ∀ y, ψ (s+L,q) y = ψ (s,q) y)
    (hSplit : IsSplitSymbol w m (R₀*S.ε*A) S.ε (uSet (tubeTimes S.T)) S.R (cutProfile S.R ψ))
    (hSum : IsFieldSymbol w m (H₅*S.ε*A) 0 (-1) (uSet (tubeTimes S.T)) S.R (cutProfile S.R ψ))
    (hErr : IsFieldSymbol w m (U*S.ε^(J+1)*A) (J-2) (J-1) (uSet (tubeTimes S.T)) S.R
      (stageResidual w op (tubeTimes S.T) κ (Ξ+cutProfile S.R ψ))) :
    let Z := insertBatch S Y ψ
    IsStageBase w L r₀ ρ₁ 𝔾 b S m U (S.ε^(1/4:ℝ)*A) Z ∧
    IsSplitSymbol w m (U*S.ε*A) S.ε (uSet (Icc 0 S.T)) S.R (fun v y ↦ Z.Θ v y-Y.Θ v y) ∧
    IsStagePhase L ρ₀ b C₀ S m Z Φ β ∧
    IsSmallBackground w m U S.ε (Icc 0 S.T) S.R (stageExponent w L b S Z Φ β) (stageCorrection hw L b S Z) ∧
    ∀ V : ℝ³ → ℝ → ℂ, ContDiffOn ℝ ∞ (uncurry V) (univ ×ˢ Icc 0 (S.c*S.T)) →
      IsStageField hw L b S Z Φ β V →
      IsFieldSymbol w m (U*S.ε^(J+1)*A) (J-2) (J-1) (uSet (Icc 0 S.T)) S.R (fieldResidual hw L b S Z Φ β V) := by
  intro Z
  let Δ := cutProfile S.R ψ
  let δΘ := batchCorrection S ψ
  let ε := S.ε
  let T := S.T
  let R := S.R
  have hδEq (v : ℝ × ℝ) (hv : v ∈ uSet (Icc 0 T)) (y : ℝ²) :
      δΘ v y = Δ (enter v) y := ite_eq_left hv.2
  have hSplitZ : IsSplitSymbol w m (U*ε*A) ε (uSet (Icc 0 T)) R (fun v y ↦ Z.Θ v y-Y.Θ v y) := by
    obtain ⟨F,H,he,hF,hH⟩ := hSplit
    have Hrate := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hRate hε.le) hA
    refine ⟨fun v y ↦ F (enter v) y,fun v y ↦ H (enter v) y,?_,
      enter_field hT (field_mono hF le_rfl Hrate),
      enter_field hT (field_mono hH le_rfl (mul_le_mul_of_nonneg_left Hrate hε.le))⟩
    intro v hv y
    change Y.Θ v y+δΘ v y-Y.Θ v y = _
    rw [add_sub_cancel_left,hδEq v hv]
    exact he _ (enter_maps T hv) y
  have hδF : IsFieldSymbol w m (ε^2*H₅) 0 0 (uSet (Icc 0 T)) R δΘ := by
    have hRate' : H₅*ε*A ≤ ε^2*H₅ := by
      calc
        _ ≤ H₅*ε*ε := mul_le_mul_of_nonneg_left hAε (by positivity)
        _ = _ := by ring
    have H := enter_field hT (field_mono hSum le_rfl hRate')
    have hAmp := H.amplitude.weaken (p' := 0) (by positivity) (show 0 ≤ R by linarith)
      (fun y hy ↦ mem_ball_zero_iff.mpr hy.2)
    have H' : IsFieldSymbol w m (ε^2*H₅) 0 0 (uSet (Icc 0 T)) R (fun v y ↦ Δ (enter v) y) :=
      ⟨H.core,H.phase,hAmp.mono le_rfl (by norm_num)⟩
    exact field_congr H' hR (fun v hv y _ ↦ (hδEq v hv y).symm)
  have hHU : H ≤ U := (le_add_of_nonneg_right hH₅).trans hH
  have hBaseZ : IsStageBase w L r₀ ρ₁ 𝔾 b S m U (ε^(1/4:ℝ)*A) Z := by
    refine ⟨hY.chart,hY.start,⟨CurveStep.finite_family_mono hY.near.1 le_rfl (fun _ _ ↦ ?_),
      CurveStep.finite_family_mono hY.near.2 le_rfl (fun _ _ ↦ ?_)⟩,
      ⟨CurveStep.finite_family_mono hY.rest.1 le_rfl (fun _ _ ↦ ?_),hY.rest.2⟩,
      ⟨hY.outer.1,fun k h₁ h₂ z hz ↦ ?_⟩,?_⟩
    · exact mul_le_mul_of_nonneg_left hHU (by positivity)
    · exact mul_le_mul_of_nonneg_left hHU (by positivity)
    · exact mul_le_mul_of_nonneg_left hHU (by positivity)
    · exact (hY.outer.2 k h₁ h₂ z hz).trans (mul_le_mul_of_nonneg_left hHU (by positivity))
    · refine ⟨?_,?_,?_,?_⟩
      · intro v
        change Y.Θ v 0+δΘ v 0 = 0
        simp [δΘ,batchCorrection,cutProfile,hψ₀,hY.correction.1]
      · intro s t y
        change Y.Θ (s+L,t) y+δΘ (s+L,t) y = Y.Θ (s,t) y+δΘ (s,t) y
        rw [hY.correction.2.1]
        by_cases ht : t ∈ Icc 0 T
        · rw [hδEq (s+L,t) ⟨mem_univ _,ht⟩,hδEq (s,t) ⟨mem_univ _,ht⟩]
          simp only [Δ,cutProfile,enter_apply,hψP s (t,()) ⟨ht,mem_univ _⟩ y]
        · change Y.Θ (s,t) y + (if t ∈ Icc 0 T then Δ (enter (s+L,t)) y else 0) =
            Y.Θ (s,t) y + (if t ∈ Icc 0 T then Δ (enter (s,t)) y else 0)
          simp only [ite_eq_right ht]
      · intro v y hy
        have hy' : 15/16*(R/2) ≤ ‖y‖ := by linarith
        have hCut (p : Q) : Δ p y = 0 := by
          unfold Δ cutProfile
          rw [Matching.cutoff_zero (by linarith : 0 < R/2) hy',Complex.ofReal_zero,zero_mul]
        change Y.Θ v y + (if v.2 ∈ Icc 0 T then Δ (enter v) y else 0) = 0
        rw [hY.correction.2.2.1 v y hy,hCut,ite_self,add_zero]
      · exact field_mono (field_add (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT))
          hY.correction.2.2.2 hδF) le_rfl (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left hH (sq_nonneg _))
  have heΞ' (v : ℝ × ℝ) (hv : v ∈ uSet (Icc 0 T)) (y : ℝ²) :
      stageCorrection hw L b S Z v y = (Ξ+Δ) (enter v) y := by
    calc
      _ = stageCorrection hw L b S Y v y + δΘ v y := by
        let Γ := stageGeometry L b S Y
        let F := cutProfile S.R (innerCorrection hw L S.ε (S.δ/S.ε) Y.lam
          (fun s t ↦ (Γ s t).1) (fun s t ↦ (Γ s t).2.1) (fun s t ↦ (Γ s t).2.2))
        change F v y + (Y.Θ v y + δΘ v y) = (F v y + Y.Θ v y) + δΘ v y
        exact (add_assoc _ _ _).symm
      _ = _ := by rw [heΞ v hv y,hδEq v hv]; rfl
  have hBgUnit : IsSmallBackground w m (H₂+H₅) ε (tubeTimes T) R κ (Ξ+Δ) := by
    have hΔ' := field_mono hSum le_rfl (show H₅*ε*A ≤ ε*H₅ by
      rw [mul_comm ε H₅]
      exact mul_le_of_le_one_right (by positivity) hA')
    refine ⟨hBg.smooth,hBg.modulus.mono le_rfl ?_,fun j ↦ (hBg.normal j).mono le_rfl ?_,
      hBg.along.mono le_rfl (le_add_of_nonneg_right hH₅),
      fun u hu ↦ (hBg.param u hu).mono le_rfl (le_add_of_nonneg_right hH₅),?_⟩
    · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hH₅) hε.le
    · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hH₅) hε.le
    · exact field_mono (field_add (uniqueDiffOn_univ.prod (time_unique hT)) hBg.correction hΔ') le_rfl
        (by rw [mul_add])
  have hNewBg := background_affine addUnit.toContinuousAffineMap
    (by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t ↦ ?_
      change ‖(t,())‖ ≤ 1*‖t‖
      simp [Prod.norm_def])
    (fun t ht ↦ show (addUnit t) ∈ tubeTimes T from ⟨ht,mem_univ _⟩)
    (time_unique hT) (uniqueDiffOn_Icc hT) hBgUnit
  have heκ' (v : ℝ × ℝ) (hv : v ∈ uSet (Icc 0 T)) (y : ℝ²) :
      stageExponent w L b S Z Φ β v y = κ (enter v) y := heκ v hv y
  have eqK : EqOn (uncurry fun v y ↦ κ (enter v) y) (uncurry (stageExponent w L b S Z Φ β))
      (uSet (Icc 0 T) ×ˢ ball 0 R) := fun z hz ↦ (heκ' z.1 hz.1 z.2).symm
  have eqX : EqOn (uncurry fun v y ↦ (Ξ+Δ) (enter v) y) (uncurry (stageCorrection hw L b S Z))
      (uSet (Icc 0 T) ×ˢ ball 0 R) := fun z hz ↦ (heΞ' z.1 hz.1 z.2).symm
  have hNewBgFinal : IsSmallBackground w m U ε (Icc 0 T) R
      (stageExponent w L b S Z Φ β) (stageCorrection hw L b S Z) :=
    small_background_mono le_rfl hH₂ hε.le (background_congr hR eqK eqX hNewBg)
  refine ⟨hBaseZ,hSplitZ,hPhase,hNewBgFinal,?_⟩
  intro V hV hForm
  have H := enter_field hT hErr
  refine field_congr H hR (fun v hv y hy ↦ ?_)
  have hPhys := normalized_residual hw (Fact.out : 0 < L) hm₀ hc hT hε hTube hR₀ hV
    hBgUnit.smooth (background_smooth hw hBgUnit) hOp (U := V)
    (fun u hu z hz ↦ by
      rw [hPoint u hu z]
      have HH := hForm (leave u) (leave_maps T hu) z hz
      have E : enter (leave u) = u := by rcases u with ⟨s,t,i⟩; cases i; rfl
      have HΞ : stageCorrection hw L b S Z (leave u) = (Ξ+Δ) (enter (leave u)) :=
        funext (heΞ' _ (leave_maps T hu))
      rw [heκ' _ (leave_maps T hu) z,HΞ,E] at HH
      exact HH) (enter_maps T hv) hy
  rw [hPoint _ (enter_maps T hv)] at hPhys
  have hΞeq : (Ξ+Δ) (enter v) = stageCorrection hw L b S Z v := funext (fun z ↦ (heΞ' v hv z).symm)
  rw [hΞeq,← heκ' v hv y,show leave (enter v) = v from rfl,enter_apply] at hPhys
  exact hPhys.symm

end GPFilament.TubeStep
