/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.ProjectionsPlanar
import GPFilament.Linear.DiscPhaseBase
public import GPFilament.Linear.ExteriorPullback
import GPFilament.Phase.ResidualRadial
import GPFilament.Planar.InverseNormal

/-! # Cancellation of the radial phase in the differentiated measurements -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.Projections

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem planarTranslation_even {w : ℝ → ℝ} (hw : IsVortexProfile w) (i : Fin 2) (y : ℝ²) :
    planarTranslation w i (-y) = planarTranslation w i y := by
  let W := GLSolvability.vortex w
  have hW (x : ℝ²) := (hw.toGL.contDiff_vortex.differentiable (by simp) x).hasFDerivAt
  have hneg : HasFDerivAt (fun z : ℝ² ↦ -z) (-(ContinuousLinearMap.id ℝ ℝ²)) y :=
    (ContinuousLinearMap.id ℝ ℝ²).hasFDerivAt.neg
  have h₁ := (hW (-y)).comp y hneg
  have h₂ := (hW y).neg
  rw [← show W ∘ Neg.neg = -GLSolvability.vortex w from funext (vortex_odd w)] at h₂
  have h := h₁.unique h₂
  have h' := congrArg (fun L : ℝ² →L[ℝ] ℂ ↦ L (EuclideanSpace.single i 1)) h
  simpa [W,planarTranslation] using h'

theorem integral_radial_translation_zero {w : ℝ → ℝ} (hw : IsVortexProfile w)
    (i : Fin 2) (ρ : ℝ) (g : ℝ → ℂ) :
    (∫ y in ball 0 ρ, ⟪planarTranslation w i y,g ‖y‖ * GLSolvability.vortex w y⟫_ℝ) = 0 := by
  let f (y : ℝ²) := ⟪planarTranslation w i y,g ‖y‖ * GLSolvability.vortex w y⟫_ℝ
  let F := (ball (0 : ℝ²) ρ).indicator f
  have hf (y : ℝ²) : f (-y) = -f y := by
    simp only [f,planarTranslation_even hw i,vortex_odd,norm_neg,mul_neg,inner_neg_right]
  have hF (y : ℝ²) : F (-y) = -F y := by
    have he : -y ∈ ball (0 : ℝ²) ρ ↔ y ∈ ball (0 : ℝ²) ρ := by simp
    dsimp only [F]
    by_cases h : y ∈ ball (0 : ℝ²) ρ
    · rw [indicator_of_mem (he.mpr h),indicator_of_mem h,hf]
    · rw [indicator_of_notMem (fun hn ↦ h (he.mp hn)),indicator_of_notMem h,neg_zero]
  have hi := (Measure.measurePreserving_neg (volume : Measure ℝ²)).integral_comp'
    (f := MeasurableEquiv.neg ℝ²) F
  change (∫ y, F (-y)) = ∫ y, F y at hi
  simp_rw [hF] at hi
  rw [integral_neg] at hi
  have hz : (∫ y, F y) = 0 := by linarith
  simpa only [F,f,integral_indicator measurableSet_ball] using hz

theorem vortex_angular_deriv {w : ℝ → ℝ} (hw : IsVortexProfile w) {y : ℝ²} (hy : y ≠ 0) :
    fderiv ℝ (GLSolvability.vortex w) y (Exterior.quarterTurn y) = Complex.I * GLSolvability.vortex w y := by
  have h := norm_pos_iff.mpr hy
  rw [← vortex_eq]
  change fderiv ℝ (vortex w) y (rotPlane y) = _
  rw [residual_vortex_fderiv hw hy,residualAmplitude_fderiv hw hy,residual_inner_rot,real_inner_self_eq_norm_sq,residual_norm_rot,
    mul_zero,zero_div,Complex.ofReal_zero,zero_add,residual_vortex_value w hy,residualAmplitude]
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ h.ne'),mul_assoc]

theorem norm_angular_deriv {y : ℝ²} (hy : y ≠ 0) :
    fderiv ℝ (fun x : ℝ² ↦ ‖x‖) y (Exterior.quarterTurn y) = 0 := by
  have h := norm_pos_iff.mpr hy
  have hd := ((hasFDerivAt_id y).norm_sq.sqrt (pow_ne_zero 2 h.ne'))
  have he : (fun x : ℝ² ↦ Real.sqrt (‖x‖ ^ 2)) = fun x ↦ ‖x‖ :=
    funext fun x ↦ Real.sqrt_sq (norm_nonneg x)
  simp only [id_eq,he] at hd
  rw [hd.fderiv]
  simp [show Exterior.quarterTurn y = rotPlane y from rfl,residual_inner_rot]

theorem radial_phase_angular {w : ℝ → ℝ} (hw : IsVortexProfile w)
    {z : ℝ² → ℂ} (hz : ContDiff ℝ 1 z) {y : ℝ²} (hy : y ≠ 0) :
    fderiv ℝ (fun v ↦ zeroPhase w z ‖v‖ • phaseField w v) y (Exterior.quarterTurn y) =
      Complex.I * (zeroPhase w z ‖y‖ • phaseField w y) := by
  have hρ := ((DiscPhase.zeroPhase_smoothAt hw hz (norm_pos_iff.mpr hy)).differentiableAt
    (by simp)).hasDerivAt
  have hnorm := ((contDiffAt_id.norm ℝ hy).differentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)).hasFDerivAt
  have hn : DifferentiableAt ℝ (fun x : ℝ² ↦ ‖x‖) y := hnorm.differentiableAt
  have hf := (hρ.comp_hasFDerivAt y hn.hasFDerivAt)
  have hW := ((hw.toGL.contDiff_vortex.differentiable (by simp) y).hasFDerivAt.const_mul Complex.I)
  have hD := hf.smul hW
  change HasFDerivAt (fun v ↦ zeroPhase w z ‖v‖ • phaseField w v) _ y at hD
  rw [hD.fderiv]
  change _ = Complex.I * (zeroPhase w z ‖y‖ • phaseField w y)
  simp [norm_angular_deriv hy,vortex_angular_deriv hw hy,phaseField,Complex.real_smul]
  ring

end GPFilament.Projections

end
