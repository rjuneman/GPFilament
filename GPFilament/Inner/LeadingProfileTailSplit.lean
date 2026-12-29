/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.LeadingProfileTail

@[expose] public noncomputable section

open MeasureTheory Set Filter Function InnerProductSpace
open scoped Real ContDiff InnerProductSpace Laplacian Topology Matrix

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace LeadingProfile

def globalCoefficients (w : ℝ → ℝ) (H : ℝ² → ℂ) : ℝ² :=
  (dualMass w)⁻¹ • !₂[∫ y : ℝ², ⟪H y, translation w 0 y⟫_ℝ,
    ∫ y : ℝ², ⟪H y, translation w 1 y⟫_ℝ]

def dualField (w : ℝ → ℝ) (b y : ℝ²) : ℂ :=
  (dualCutoff y : ℂ) * fderiv ℝ (vortex w) y b

def globalProject (w : ℝ → ℝ) (H : ℝ² → ℂ) : ℝ² → ℂ :=
  H - dualField w (globalCoefficients w H)

theorem dualField_smooth {w : ℝ → ℝ} (hw : IsVortexProfile w) (b : ℝ²) :
    ContDiff ℝ ∞ (dualField w b) :=
  (Complex.ofRealCLM.contDiff.comp dual_smooth).mul
    ((hw.contDiff_vortex.fderiv_right (by simp)).clm_apply contDiff_const)

theorem dualField_compact (w : ℝ → ℝ) (b : ℝ²) : HasCompactSupport (dualField w b) :=
  dual_support.mono (fun y hy hz ↦ hy (by simp [dualField,hz]))

theorem pair_integrable_of_compact {w : ℝ → ℝ} (hw : IsVortexProfile w) {H : ℝ² → ℂ}
    (hH : Continuous H) (hK : HasCompactSupport H) (j : Fin 2) :
    Integrable (fun y ↦ ⟪H y, translation w j y⟫_ℝ) :=
  (hH.inner (translation_smooth hw j).continuous).integrable_of_hasCompactSupport
    (hK.mono (fun y hy hz ↦ hy (by simp [hz])))

theorem globalCoefficients_apply (w : ℝ → ℝ) (H : ℝ² → ℂ) (j : Fin 2) :
    globalCoefficients w H j = (dualMass w)⁻¹ * ∫ y, ⟪H y,translation w j y⟫_ℝ := by
  fin_cases j <;> rfl

theorem globalProject_orthogonal {w : ℝ → ℝ} (hw : IsVortexProfile w) {H : ℝ² → ℂ}
    (hH : Continuous H) (hK : HasCompactSupport H) :
    GLSolvability.SatisfiesOrthogonality w (globalProject w H) := by
  intro j
  let d := globalCoefficients w H
  have he (y : ℝ²) : ⟪globalProject w H y,translation w j y⟫_ℝ =
      ⟪H y,translation w j y⟫_ℝ - dualCutoff y * ⟪fderiv ℝ (vortex w) y d,translation w j y⟫_ℝ := by
    rw [globalProject,Pi.sub_apply,inner_sub_left,dualField,← Complex.real_smul,real_inner_smul_left]
  change Integrable (fun y ↦ ⟪globalProject w H y,translation w j y⟫_ℝ) ∧
    (∫ y, ⟪globalProject w H y,translation w j y⟫_ℝ) = 0
  simp_rw [he]
  have hi := pair_integrable_of_compact hw hH hK j
  have hj := dual_deriv_pair_integrable hw d j
  refine ⟨hi.sub hj,?_⟩
  rw [integral_sub hi hj, integral_dual_deriv hw, show d j = _ from globalCoefficients_apply w H j]
  field_simp [(gram_mass_pos hw).ne']
  ring

theorem globalProject_add {w : ℝ → ℝ} (hw : IsVortexProfile w) {f g : ℝ² → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hf' : HasCompactSupport f) (hg' : HasCompactSupport g) :
    globalProject w (f+g) = globalProject w f + globalProject w g := by
  have h (j : Fin 2) : globalCoefficients w (f+g) j =
      (globalCoefficients w f + globalCoefficients w g) j := by
    rw [globalCoefficients_apply, PiLp.add_apply,globalCoefficients_apply,globalCoefficients_apply]
    simp_rw [Pi.add_apply,inner_add_left]
    rw [integral_add (pair_integrable_of_compact hw hf hf' j) (pair_integrable_of_compact hw hg hg' j)]
    ring
  have hc : globalCoefficients w (f+g) = globalCoefficients w f + globalCoefficients w g := by
    ext j
    exact h j
  unfold globalProject
  rw [hc]
  funext y
  simp only [Pi.add_apply,Pi.sub_apply,dualField,map_add,mul_add]
  ring

theorem globalProject_op {w : ℝ → ℝ} (hw : IsVortexProfile w) {f : ℝ² → ℂ}
    (hf : ContDiff ℝ ∞ f) (hf' : HasCompactSupport f) :
    globalProject w (GLSolvability.linearizedOp w f) = GLSolvability.linearizedOp w f := by
  have H := op_compact_orthogonal hw hf hf'
  have he : globalCoefficients w (GLSolvability.linearizedOp w f) = 0 := by
    ext j
    have H' : (∫ y, ⟪GLSolvability.linearizedOp w f y,translation w j y⟫_ℝ) = 0 := (H j).2
    rw [globalCoefficients_apply, H', mul_zero,PiLp.zero_apply]
  rw [globalProject,he]
  funext y
  simp [dualField]

theorem projected_cutoff_def {w : ℝ → ℝ} {R : ℝ} (hR : 8 ≤ R) (H : ℝ² → ℂ) :
    globalProject w (fun y ↦ -(matchingCutoff R y : ℂ) * H y) =
      fun y ↦ -(matchingCutoff R y : ℂ) * solvableSource w R H y := by
  have hc : globalCoefficients w (fun y ↦ -(matchingCutoff R y : ℂ) * H y) = -dualCoefficients w R H := by
    ext j
    rw [globalCoefficients_apply,PiLp.neg_apply,coefficients_apply]
    simp_rw [neg_mul, inner_neg_left, ← Complex.real_smul, real_inner_smul_left, integral_neg, mul_neg]
    rfl
  rw [globalProject,hc]
  funext y
  simp only [Pi.sub_apply, dualField, map_neg, mul_neg, sub_neg_eq_add,solvableSource,mul_sub]
  have hmul := congrArg Complex.ofReal (cutoff_mul_dual hR y)
  rw [Complex.ofReal_mul] at hmul
  have he : (matchingCutoff R y : ℂ) * dualField w (dualCoefficients w R H) y =
      dualField w (dualCoefficients w R H) y := by
    rw [dualField, ← mul_assoc, hmul]
  simp only [dualField] at he
  linear_combination -he

theorem cutoff_tailField_split {w : ℝ → ℝ} (hw : IsVortexProfile w) {R : ℝ} (hR : 8 ≤ R)
    (k : ℝ²) :
    let τ := tailField w k
    let C (y : ℝ²) := (matchingCutoff R y : ℂ)
    let T (y : ℝ²) := C y * τ y
    let g (y : ℝ²) := -C y * tailRemainder w R k y
    let h (y : ℝ²) := -(GLSolvability.linearizedOp w T y - C y * GLSolvability.linearizedOp w τ y)
    (fun y ↦ -C y * solvableSource w R (leadingSource w R k 0) y) =
      GLSolvability.linearizedOp w T + globalProject w g + globalProject w h := by
  dsimp only
  let τ := tailField w k
  let C (y : ℝ²) := (matchingCutoff R y : ℂ)
  let T (y : ℝ²) := C y * τ y
  let g (y : ℝ²) := -C y * tailRemainder w R k y
  let h (y : ℝ²) := -(GLSolvability.linearizedOp w T y - C y * GLSolvability.linearizedOp w τ y)
  have hc : ContDiff ℝ ∞ C := Complex.ofRealCLM.contDiff.comp (Matching.cutoff_smooth R)
  have hC : HasCompactSupport C := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℝ²) (15/16*R)) ?_
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! h
    exact hy (by simp [C,Matching.cutoff_zero (by linarith : 0 < R) h.le])
  have hτ := tailField_smooth hw k
  have hT : ContDiff ℝ ∞ T := hc.mul hτ
  have hT' : HasCompactSupport T := hC.mono (fun y hy hz ↦ hy (by simp [T,hz]))
  have hG : ContDiff ℝ ∞ g := hc.neg.mul (tailRemainder_smooth hw R k)
  have hG' : HasCompactSupport g := hC.mono (fun y hy hz ↦ hy (by simp [g,hz]))
  have hO : ContDiff ℝ ∞ (GLSolvability.linearizedOp w T) := op_smooth hw hT
  have hO' := op_compact (w := w) hT'
  have hH : ContDiff ℝ ∞ h := (hO.sub (hc.mul (op_smooth hw hτ))).neg
  have hH' : HasCompactSupport h := (hO'.sub (hC.mono
    (fun y hy hz ↦ hy (by simp [hz])))).neg
  have he : (fun y ↦ -C y * leadingSource w R k 0 y) = GLSolvability.linearizedOp w T + g + h := by
    funext y
    simp [g,h,tailRemainder]
    ring
  change _ = GLSolvability.linearizedOp w T + globalProject w g + globalProject w h
  have hCpow : Continuous (GLSolvability.linearizedOp w T + g) := hO.continuous.add hG.continuous
  rw [← projected_cutoff_def hR, he, globalProject_add hw hCpow hH.continuous (hO'.add hG') hH',
    globalProject_add hw hO.continuous hG.continuous hO' hG',globalProject_op hw hT hT']

end LeadingProfile
end GPFilament
