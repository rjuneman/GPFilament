/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftGram
import GPFilament.Phase.ResidualRadial

/-! # The inverse-radius decay of the planar translation fields -/

@[expose] public noncomputable section

open Set Metric
open scoped ContDiff InnerProductSpace

namespace GPFilament.LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The planar vortex is bounded by one, including at the origin. -/
theorem lift_vortex_norm_le {w : ℝ → ℝ} (hw : IsVortexProfile w) (y : ℝ²) :
    ‖GLSolvability.vortex w y‖ ≤ 1 := by
  rw [← vortex_eq, hw.norm_vortex]
  by_cases hy : y = 0
  · simp [hy, hw.apply_zero]
  · exact (hw.lt_one (norm_pos_iff.mpr hy)).le

/-- The derivative of the planar vortex has a uniform inverse-radius envelope. -/
theorem lift_vortex_fderiv_le {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ C ≥ 0, ∀ y : ℝ², ‖fderiv ℝ (GLSolvability.vortex w) y‖ ≤ C * (max 1 ‖y‖)⁻¹ := by
  obtain ⟨A, hA⟩ := hw.exists_iteratedDeriv_bound (n := 1) (by decide)
  have hc : Continuous (fderiv ℝ (GLSolvability.vortex w)) :=
    hw.toGL.contDiff_vortex.continuous_fderiv (by simp)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℝ²) (1 : ℝ)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M (|A| + 1), (by positivity : 0 ≤ |A| + 1).trans (le_max_right _ _), ?_⟩
  intro y
  by_cases hy : ‖y‖ ≤ 1
  · rw [max_eq_left hy, inv_one, mul_one]
    exact (hM y (mem_closedBall_zero_iff.mpr hy)).trans (le_max_left _ _)
  have hr : 1 ≤ ‖y‖ := le_of_not_ge hy
  have hr₀ := zero_lt_one.trans_le hr
  have hy₀ := norm_pos_iff.mp hr₀
  rw [max_eq_right hr]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro u
  rw [← vortex_eq, residual_vortex_fderiv hw hy₀, residualAmplitude_fderiv hw hy₀]
  have hunit := lift_residual_unit_sq hy₀
  have hu : ‖residualUnit y‖ = 1 := by nlinarith [norm_nonneg (residualUnit y)]
  have hrot := residual_norm_rot y
  have hrot' : ‖rotPlane y‖ = ‖y‖ := by nlinarith [norm_nonneg (rotPlane y)]
  have hw₁ : |w ‖y‖| ≤ 1 := by
    rw [abs_of_pos (hw.pos hr₀)]
    exact (hw.lt_one hr₀).le
  have hd : |deriv w ‖y‖| ≤ |A| * ‖y‖⁻¹ := by
    have H := hA ‖y‖ hr
    rw [iteratedDeriv_one] at H
    have hh : ‖y‖ ≤ ‖y‖ ^ (1 + 2 : ℕ) := by
      calc
        ‖y‖ = ‖y‖ * 1 := (mul_one _).symm
        _ ≤ ‖y‖ * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hr) hr₀.le
        _ = _ := by ring
    exact H.trans (by
      rw [← div_eq_mul_inv]
      exact (div_le_div_of_nonneg_right (le_abs_self _) (by positivity)).trans
        (div_le_div_of_nonneg_left (abs_nonneg _) hr₀ hh))
  rw [norm_mul, hu, mul_one]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_div, abs_div, abs_mul, abs_mul, abs_of_pos hr₀,
    abs_of_nonneg (sq_nonneg ‖y‖)]
  have h₀ : |deriv w ‖y‖| * |⟪y,u⟫_ℝ| / ‖y‖ ≤ |A| * ‖y‖⁻¹ * ‖u‖ := by
    apply (div_le_iff₀ hr₀).2
    calc
      _ ≤ (|A| * ‖y‖⁻¹) * (‖y‖ * ‖u‖) :=
        mul_le_mul hd (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have h₁ : |w ‖y‖| * |⟪rotPlane y,u⟫_ℝ| / ‖y‖ ^ 2 ≤ ‖y‖⁻¹ * ‖u‖ := by
    apply (div_le_iff₀ (sq_pos_of_pos hr₀)).2
    calc
      _ ≤ 1 * (‖y‖ * ‖u‖) := mul_le_mul hw₁ (hrot' ▸ abs_real_inner_le_norm (rotPlane y) u)
        (abs_nonneg _) zero_le_one
      _ = _ := by field_simp [hr₀.ne']
  refine (add_le_add h₀ h₁).trans ?_
  rw [← add_mul]
  have hh : |A| * ‖y‖⁻¹ + ‖y‖⁻¹ ≤ max M (|A| + 1) * ‖y‖⁻¹ := by
    calc
      _ = (|A| + 1) * ‖y‖⁻¹ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr hr₀.le)
  exact mul_le_mul_of_nonneg_right hh (norm_nonneg _)

end GPFilament.LiftSize

end
