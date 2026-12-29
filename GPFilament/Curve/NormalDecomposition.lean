/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.RemainderFourier

/-! # The pointwise decomposition of the normal field before taking Fourier coefficients -/

@[expose] public section

open Set MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace Matrix Interval

set_option autoImplicit false

noncomputable section

namespace GPFilament.NormalKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "ℂ²" => EuclideanSpace ℂ (Fin 2)
local notation "EndR" => (ℝ² →L[ℝ] ℝ²)
local notation "EndC" => (ℂ² →L[ℂ] ℂ²)

local instance : CompleteSpace EndR := FiniteDimensional.completeSpace ℝ EndR

open KernelFamily

variable {L : ℝ} [Fact (0 < L)]
variable {lam a : ℝ} {Γ e₁ e₂ : ℝ → ℝ³}

def signedAction (P : KernelFamily L EndC) (u : C(AddCircle L, SymbolJet)) (w : ℝ → ℂ²) (s : ℝ) : ℂ² :=
  ∫ h in -(L/2)..L/2, h.sign • P.value u ((s : AddCircle L),halfProject L h) (w (s+h))

def localAction (P : KernelFamily L EndC) (h : Field.HalfPeriod L) (u : C(AddCircle L, SymbolJet))
    (w : ℝ → ℂ²) (s : ℝ) : ℂ² := P.value u ((s : AddCircle L),h) (w s)

private theorem signed_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hf : ContinuousOn f (Field.HalfPeriod L)) :
    IntervalIntegrable (fun h => h.sign • f h) volume (-(L/2)) (L/2) := by
  have hH : 0 ≤ L/2 := by linarith [Fact.out (p := 0 < L)]
  exact (sign_intervalIntegrable hH).smul_continuousOn (by simpa only [uIcc_of_le (by linarith : -(L/2) ≤ L/2)] using hf)

set_option maxHeartbeats 800000 in
theorem normalField_decomposition (T : IsFramedLoop L lam a Γ e₁ e₂)
    (hne : ∀ s h, h ∈ Field.HalfPeriod L → dividedDiff Γ s h ≠ 0) {y : ℝ → ℝ²} (hy : IsSmoothPeriodic L y) (s : ℝ) :
    let u := toCircle L (symbolJet a Γ e₁)
    let Y := frameField e₁ e₂ y
    let w := complexComponents ∘ y
    let φ := liftWave L lam Γ Y
    let log := (1/2 : ℂ) • complexComponents (logNormalOperator L a y s)
    frameComponents e₁ e₂ (normalFieldVariation L lam Γ (constantSpeedLift L lam Γ Y)) s =
      (lam⁻¹^2 : ℝ) • rotC (complexComponents (flatNormalOperator L a y s)) +
      curvatureLog (normalCurvature lam Γ e₁ e₂ s) log +
      (-(tangentialField L lam Γ s / lam) : ℝ) • complexComponents (deriv y s) +
      signedAction shiftedNormal u w s + localAction localNormal offsetZero u w s +
      localAction endpoint.complexEndFamily offsetPos u (fun t => w (t + L/2)) s +
      localAction endpoint.complexEndFamily offsetNeg u (fun t => w (t + -(L/2))) s +
      signedAction shiftedLift u φ s + localAction localLift offsetZero u φ s := by
  dsimp only
  let u := toCircle L (symbolJet a Γ e₁)
  let H := L/2
  let d := framedData lam a s Γ e₁ e₂
  let k := normalCurvature lam Γ e₁ e₂ s
  let v := parallelComponents a s y
  let nΓ := tangentialField L lam Γ s
  let Y := frameField e₁ e₂ y
  let φ := liftComponent L lam Γ Y
  let η := circleMean L (fun t => ⟪deriv (deriv Γ) t, Y t⟫_ℝ / lam)
  let A := thirdRemainder (fun r => coeffALinear (d r))
  let B := thirdRemainder (fun r => coeffBLinear (d r))
  let C := thirdRemainder (fun r => coeffCLinear (d r))
  let D := thirdRemainder (fun r => coeffD (d r))
  let E := thirdRemainder (fun r => coeffE (d r))
  let F := thirdRemainder (fun r => coeffF (d r))
  let dk := offsetDifference (parallelCurvature lam a s Γ e₁ e₂)
  let f₁ (h : ℝ) := h.sign • complexComponents
    (lam⁻¹^2 • B h (v h) - lam⁻¹^3 • deriv A h (v h) - (⟪dk h,v h⟫_ℝ / 2) • rotR k)
  let f₂ (h : ℝ) := h.sign • complexComponents (lam⁻¹^2 • C h (y s))
  let f₃ (h : ℝ) := h.sign • complexComponents (φ (s+h) • (lam⁻¹^2 • D h))
  let f₄ (h : ℝ) := h.sign • complexComponents (φ s • (lam⁻¹^2 • E h))
  let f₅ (h : ℝ) := h.sign • complexComponents (η • (lam⁻¹^3 • F h))
  have hH : 0 ≤ H := by unfold H; linarith [Fact.out (p := 0 < L)]
  have hle : -H ≤ H := by linarith
  have hsub {r : ℝ} (hr : r ∈ uIoc (-H) H) : r ∈ Field.HalfPeriod L := by
    rw [uIoc_of_le hle] at hr
    exact Ioc_subset_Icc_self hr
  have hp : Continuous (fun h => ((s : AddCircle L), halfProject L h)) :=
    continuous_const.prodMk continuous_projIcc
  have h₁ (h : ℝ) (hh : h ∈ Field.HalfPeriod L) : f₁ h = h.sign •
      shiftedNormal.value u ((s : AddCircle L),halfProject L h) (complexComponents (y (s+h))) := by
    rw [halfProject_of_mem hh, shiftedNormal_actual T hne]
    rfl
  have h₃ (h : ℝ) (hh : h ∈ Field.HalfPeriod L) : f₃ h = h.sign •
      shiftedLift.value u ((s : AddCircle L),halfProject L h) (liftWave L lam Γ Y (s+h)) := by
    rw [halfProject_of_mem hh, show liftWave L lam Γ Y (s+h) = complexComponents !₂[φ (s+h),η] by
      ext j; fin_cases j <;> rfl, shiftedLift_actual T hne]
  have hC (h : ℝ) (hh : h ∈ Field.HalfPeriod L) : C h =
      cTaylor.value u ((s : AddCircle L),halfProject L h) := by
    rw [halfProject_of_mem hh, cTaylor_actual T hne]
  have hE (h : ℝ) (hh : h ∈ Field.HalfPeriod L) : E h =
      eTaylor.value u ((s : AddCircle L),halfProject L h) := by
    rw [halfProject_of_mem hh, eTaylor_actual T hne]
  have hF (h : ℝ) (hh : h ∈ Field.HalfPeriod L) : F h =
      fTaylor.value u ((s : AddCircle L),halfProject L h) := by
    rw [halfProject_of_mem hh, fTaylor_actual T hne]
  have hc : ContinuousOn C (Field.HalfPeriod L) :=
    ((cTaylor.val u).continuous.comp hp).fst.continuousOn.congr hC
  have he : ContinuousOn E (Field.HalfPeriod L) :=
    ((eTaylor.val u).continuous.comp hp).fst.continuousOn.congr hE
  have hf : ContinuousOn F (Field.HalfPeriod L) :=
    ((fTaylor.val u).continuous.comp hp).fst.continuousOn.congr hF
  have hsgn (P : KernelFamily L EndC) {w : ℝ → ℂ²} (hw : Continuous w) :
      IntervalIntegrable (fun h => h.sign • P.value u ((s : AddCircle L),halfProject L h) (w (s+h))) volume (-H) H :=
    signed_integrable ((((P.val u).continuous.comp hp).fst.clm_apply
      (hw.comp (continuous_const.add continuous_id))).continuousOn)
  have hi₁ : IntervalIntegrable f₁ volume (-H) H := (hsgn shiftedNormal
    (complexComponents.continuous.comp hy.smooth.continuous)).congr (by
      intro h hh
      exact (h₁ h (hsub hh)).symm)
  have hi₂ : IntervalIntegrable f₂ volume (-H) H := by
    have hc' : ContinuousOn (fun r => C r (y s)) (Field.HalfPeriod L) := hc.clm_apply continuousOn_const
    exact signed_integrable (complexComponents.continuous.comp_continuousOn (hc'.const_smul (lam⁻¹^2)))
  have hi₃ : IntervalIntegrable f₃ volume (-H) H := (hsgn shiftedLift (liftWave_smooth_periodic T hy).smooth.continuous).congr (by
      intro h hh
      exact (h₃ h (hsub hh)).symm)
  have hi₄ : IntervalIntegrable f₄ volume (-H) H := signed_integrable
    (complexComponents.continuous.comp_continuousOn ((he.const_smul (lam⁻¹^2)).const_smul (φ s)))
  have hi₅ : IntervalIntegrable f₅ volume (-H) H := signed_integrable
    (complexComponents.continuous.comp_continuousOn ((hf.const_smul (lam⁻¹^3)).const_smul η))
  have hS₁ : signedAction shiftedNormal u (complexComponents ∘ y) s = ∫ h in -H..H, f₁ h := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hle] at hr
    exact (h₁ r hr).symm
  have hS₃ : signedAction shiftedLift u (liftWave L lam Γ Y) s = ∫ h in -H..H, f₃ h := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hle] at hr
    exact (h₃ r hr).symm
  have hm₂ : complexComponents (∫ h in -H..H, h.sign • lam⁻¹^2 • C h (y s)) = ∫ h in -H..H, f₂ h := by
    rw [complexComponents_intervalIntegral]
    simp only [f₂, map_smul]
  have hm₄ : complexComponents (φ s • (∫ h in -H..H, h.sign • lam⁻¹^2 • E h)) = ∫ h in -H..H, f₄ h := by
    rw [← intervalIntegral.integral_smul, complexComponents_intervalIntegral]
    simp only [f₄, map_smul, smul_comm (φ s)]
  have hm₅ : complexComponents (η • (∫ h in -H..H, h.sign • lam⁻¹^3 • F h)) = ∫ h in -H..H, f₅ h := by
    rw [← intervalIntegral.integral_smul, complexComponents_intervalIntegral]
    simp only [f₅, map_smul, smul_comm η]
  have hlog (z : ℝ²) : complexComponents (logCoefficient k z) =
      curvatureLog k ((1/2 : ℂ) • complexComponents z) := by
    have hreal : (1/2 : ℂ) • complexComponents z = (1/2 : ℝ) • complexComponents z := by
      change (1/2 : ℂ) • complexComponents z = ((1/2 : ℝ) : ℂ) • complexComponents z
      norm_num
    rw [hreal, ← complexComponents.map_smul, ← complexLogCoefficient, complexEnd_complexComponents,
      smul_apply, map_smul (logCoefficientCLM k), smul_smul, show (2 : ℝ) * (1/2) = 1 by norm_num, one_smul,
      logCoefficientCLM_apply]
  have hc' (h : ℝ) (hh : h ∈ Field.HalfPeriod L) :
      thirdRemainder (fun r => coeffC (d r) (y s)) h = C h (y s) := by
    let U := {r | (d r).chord ≠ 0}
    have hU : IsOpen U := (framedData_chord_smooth T.framed a s).continuous.isOpen_preimage _ isOpen_ne
    have hz (r : ℝ) (hr : r ∈ Field.HalfPeriod L) : r ∈ U :=
      smul_ne_zero (inv_ne_zero T.framed.pos.ne') (hne s r hr)
    have hC' : ContDiffOn ℝ ∞ (fun r => coeffCLinear (d r)) U := by
      apply contDiffOn_clm_apply.mpr
      intro z
      simp_rw [coeffCLinear_apply]
      exact (framedData_middleCoeffs_smooth T s z (fun _ hr => hr)).2.1
    simp_rw [← coeffCLinear_apply]
    exact thirdRemainder_map hU hC' (ContinuousLinearMap.apply ℝ ℝ² (y s))
      (fun r hr => hz _ (Field.scaleOffset ⟨h,hh⟩ ⟨r,hr⟩).property)
  have hφ : deriv (fun h => φ (s+h)) 0 = lam * ⟪k, y s⟫_ℝ - η := by
    rw [deriv_comp_const_add, add_zero]
    exact (liftComponent_hasDerivAt T hy s).deriv
  have had (h : ℝ) : deriv (lam⁻¹^3 • A) h = lam⁻¹^3 • deriv A h :=
    deriv_const_smul_field (𝕜 := ℝ) (𝕝 := ℝ) (x := h) (lam⁻¹^3) A
  have hproj := normalFieldVariation_lift_projection T hy.smooth s
  dsimp only at hproj
  have hl := loopVariation_projection_split T hy s (fun h hh => hne s h hh)
  have hr := normalRemainder_integral_eq T hy s (fun h hh => hne s h hh)
  dsimp only at hl hr
  rw [hr] at hl
  change readComponents (e₁ s) (e₂ s) (loopFieldVariation L Γ (constantSpeedLift L lam Γ Y) s) = _ at hl
  rw [hl] at hproj
  rw [frameComponents_eq_complexComponents, hproj]
  simp only [map_add, map_sub, map_smul, ← rotC_complexComponents]
  have hlog' := hlog (logNormalOperator L a y s)
  change complexComponents (logCoefficient (normalCurvature lam Γ e₁ e₂ s) (logNormalOperator L a y s)) =
    curvatureLog (normalCurvature lam Γ e₁ e₂ s) ((1/2 : ℂ) • complexComponents (logNormalOperator L a y s)) at hlog'
  rw [hlog']
  rw [hS₁, hS₃]
  simp only [localAction, Function.comp_apply]
  rw [localNormal_actual T hne,
    endpoint_actual T hne, endpoint_actual T hne,
    show liftWave L lam Γ Y s = complexComponents !₂[φ s,η] by ext j; fin_cases j <;> rfl, localLift_actual T hne]
  simp only [offsetPos, offsetNeg]
  have hSum :
      complexComponents (∫ h in -H..H, h.sign •
        (lam⁻¹^2 • (B h (v h) + thirdRemainder (fun r => coeffC (d r) (y s)) h +
          φ (s+h) • D h + φ (s+0) • E h + (η / lam) • F h) -
        (⟪dk h, v h⟫_ℝ / 2) • rotR k - deriv (lam⁻¹^3 • A) h (v h))) =
        (∫ h in -H..H, f₁ h) + (∫ h in -H..H, f₂ h) + (∫ h in -H..H, f₃ h) +
          (∫ h in -H..H, f₄ h) + (∫ h in -H..H, f₅ h) := by
    rw [complexComponents_intervalIntegral, ← intervalIntegral.integral_add hi₁ hi₂,
      ← intervalIntegral.integral_add (hi₁.add hi₂) hi₃, ← intervalIntegral.integral_add ((hi₁.add hi₂).add hi₃) hi₄,
      ← intervalIntegral.integral_add (((hi₁.add hi₂).add hi₃).add hi₄) hi₅]
    apply intervalIntegral.integral_congr
    intro h hh
    rw [uIcc_of_le hle] at hh
    dsimp only
    rw [hc' h hh, had]
    simp only [f₁, f₂, f₃, f₄, f₅, add_zero, map_add, map_sub, map_smul, smul_smul, smul_apply, div_eq_mul_inv]
    module
  rw [hSum, hφ]
  simp only [add_zero, mul_zero, rotate_zero, parallelComponents, map_add, map_sub, map_smul,
    ← rotC_complexComponents]
  rw [← hm₂, ← hm₄, ← hm₅]
  simp only [Pi.smul_apply, smul_apply, map_smul]
  match_scalars <;> field_simp [T.framed.pos.ne'] <;> ring

end GPFilament.NormalKernel
