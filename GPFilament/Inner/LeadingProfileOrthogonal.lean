/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.LeadingProfileGram

@[expose] public noncomputable section

open MeasureTheory Set Filter Function InnerProductSpace
open scoped ContDiff InnerProductSpace Laplacian Topology Matrix

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace LeadingProfile

def weightedPair (w : ℝ → ℝ) (R : ℝ) (H : ℝ² → ℂ) (j : Fin 2) (y : ℝ²) : ℝ :=
  matchingCutoff R y * ⟪H y, translation w j y⟫_ℝ

theorem weighted_integrable {w : ℝ → ℝ} (hw : IsVortexProfile w) {R : ℝ} (hR : 0 < R)
    {H : ℝ² → ℂ} (hH : ContDiffOn ℝ ∞ H (Metric.ball 0 R)) (j : Fin 2) :
    Integrable (weightedPair w R H j) := by
  obtain ⟨g, hg⟩ := exists_matchingSource hR hH
  have he : weightedPair w R H j = fun y ↦ -⟪(g : ℝ² → ℂ) y, translation w j y⟫_ℝ := by
    funext y
    rw [hg, neg_mul, inner_neg_left, neg_neg, ← Complex.real_smul, real_inner_smul_left]
    rfl
  rw [he]
  have hc : Continuous (fun y ↦ -⟪(g : ℝ² → ℂ) y, translation w j y⟫_ℝ) :=
    ((PlanarSource.smooth g).continuous.inner (translation_smooth hw j).continuous).neg
  exact hc.integrable_of_hasCompactSupport (g.property.2.mono (fun y hy hz ↦ hy (by simp [hz])))

theorem coefficients_apply (w : ℝ → ℝ) (R : ℝ) (H : ℝ² → ℂ) (j : Fin 2) :
    dualCoefficients w R H j = (dualMass w)⁻¹ * ∫ y, weightedPair w R H j y := by
  fin_cases j <;> rfl

theorem dual_deriv_pair_sum (w : ℝ → ℝ) (a : ℝ²) (j : Fin 2) (y : ℝ²) :
    dualCutoff y * ⟪fderiv ℝ (vortex w) y a,translation w j y⟫_ℝ =
      ∑ i, a i * gram w i j y := by
  have ha : a = a 0 • EuclideanSpace.single 0 1 + a 1 • EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rhs; rw [ha]
  simp only [gram, Fin.sum_univ_two, translation, map_add, map_smul, inner_add_left,real_inner_smul_left]
  ring

theorem dual_deriv_pair_integrable {w : ℝ → ℝ} (hw : IsVortexProfile w) (a : ℝ²) (j : Fin 2) :
    Integrable (fun y ↦ dualCutoff y * ⟪fderiv ℝ (vortex w) y a,translation w j y⟫_ℝ) := by
  simp_rw [dual_deriv_pair_sum]
  exact integrable_finsetSum _ (fun i _ ↦ (gram_integrable hw i j).const_mul _)

theorem integral_dual_deriv {w : ℝ → ℝ} (hw : IsVortexProfile w) (a : ℝ²) (j : Fin 2) :
    ∫ y, dualCutoff y * ⟪fderiv ℝ (vortex w) y a,translation w j y⟫_ℝ = dualMass w * a j := by
  simp_rw [dual_deriv_pair_sum]
  rw [integral_finsetSum _ (fun i _ ↦ (gram_integrable hw i j).const_mul _)]
  simp_rw [integral_const_mul, gram_integral hw, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  simp [mul_comm]

theorem cutoff_mul_dual {R : ℝ} (hR : 8 ≤ R) (y : ℝ²) :
    matchingCutoff R y * dualCutoff y = dualCutoff y := by
  by_cases h : 2 ≤ ‖y‖
  · rw [dual_zero h,mul_zero]
  · rw [Matching.cutoff_one (by linarith) (by linarith [lt_of_not_ge h]), one_mul]

end LeadingProfile

open LeadingProfile

/-- I2 (Lemma 5.2, `regularisedsourceorthogonality`): after the subtraction both translation moments of a smooth source vanish. -/
theorem solvableSource_orthogonal {w : ℝ → ℝ} (hw : IsVortexProfile w) {R : ℝ} (hR : 8 ≤ R) {H : ℝ² → ℂ} (hH : ContDiffOn ℝ ∞ H (Metric.ball 0 R)) :
    0 < dualMass w ∧ ∀ g : planarSource, (∀ y, (g : ℝ² → ℂ) y = -(matchingCutoff R y : ℂ) * solvableSource w R H y) → GLSolvability.SatisfiesOrthogonality w g := by
  have hp := gram_mass_pos hw
  refine ⟨hp, fun g hg j ↦ ?_⟩
  let d := dualCoefficients w R H
  have he (y : ℝ²) : ⟪(g : ℝ² → ℂ) y,translation w j y⟫_ℝ =
      -(weightedPair w R H j y) + dualCutoff y * ⟪fderiv ℝ (vortex w) y d,translation w j y⟫_ℝ := by
    rw [hg, solvableSource, neg_mul,inner_neg_left, ← Complex.real_smul,real_inner_smul_left,
      inner_sub_left, ← Complex.real_smul,real_inner_smul_left, mul_sub,neg_sub, ← mul_assoc,
      cutoff_mul_dual hR]
    unfold weightedPair
    abel
  change Integrable (fun y ↦ ⟪(g : ℝ² → ℂ) y,translation w j y⟫_ℝ) ∧
    (∫ y, ⟪(g : ℝ² → ℂ) y,translation w j y⟫_ℝ) = 0
  simp_rw [he]
  have hi := weighted_integrable hw (by linarith : 0 < R) hH j
  have hj := dual_deriv_pair_integrable hw d j
  have hb : Integrable (fun y ↦ -weightedPair w R H j y) := hi.neg
  refine ⟨hb.add hj,?_⟩
  rw [integral_add hb hj,integral_neg,integral_dual_deriv hw, show d j = _ from coefficients_apply w R H j]
  field_simp [hp.ne']
  ring

end GPFilament
