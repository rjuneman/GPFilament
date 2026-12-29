/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.Lift
public import GPFilament.Phase.ResidualRadial

/-! # Symmetry and leading density of the translation Gram matrix -/

@[expose] public noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace GPFilament

/-- The real pairing with multiplication by the imaginary unit is alternating. -/
theorem lift_pairing_skew (z u : ℂ) : ⟪Complex.I * z, u⟫_ℝ = -⟪Complex.I * u, z⟫_ℝ := by
  simp only [Moving.real_inner_complex, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

/-- A common complex factor enters the symplectic density only through its squared norm. -/
theorem lift_pairing_mul (q z u : ℂ) :
    ⟪Complex.I * (q * z), q * u⟫_ℝ = ‖q‖ ^ 2 * ⟪Complex.I * z, u⟫_ℝ := by
  rw [Complex.sq_norm]
  simp only [Moving.real_inner_complex, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im]
  ring

/-- The translation Gram matrix is antisymmetric at every tube section. -/
theorem lift_gram_skew (B : FilamentData) (t s : ℝ) (i j : Fin 2) :
    B.liftGram t s i j = -B.liftGram t s j i := by
  unfold FilamentData.liftGram
  rw [← integral_neg]
  congr 1
  funext y
  rw [lift_pairing_skew (B.translation t i s y), mul_neg]

/-- The polar multiplier of the degree-one vortex has unit norm away from the core. -/
theorem lift_residual_unit_sq {y : EuclideanSpace ℝ (Fin 2)} (hy : y ≠ 0) : ‖residualUnit y‖ ^ 2 = 1 := by
  have hr := norm_pos_iff.mpr hy
  rw [Complex.sq_norm, residualUnit, Complex.normSq_div]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  simp only [mul_zero, sub_zero, add_zero, zero_add, mul_one, ← pow_two, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  rw [← residual_norm_plane y, div_self (pow_ne_zero _ hr.ne')]

/-- The oriented symplectic density of the two translations of the degree-one vortex. -/
theorem lift_vortex_pairing {w : ℝ → ℝ} (hw : IsVortexProfile w)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ≠ 0) :
    ⟪Complex.I * fderiv ℝ (GLSolvability.vortex w) y (EuclideanSpace.single 0 1),
      fderiv ℝ (GLSolvability.vortex w) y (EuclideanSpace.single 1 1)⟫_ℝ =
      w ‖y‖ * deriv w ‖y‖ / ‖y‖ := by
  have hr := norm_pos_iff.mpr hy
  rw [← vortex_eq, residual_vortex_fderiv hw hy, residual_vortex_fderiv hw hy,
    mul_comm _ (residualUnit y), mul_comm _ (residualUnit y), lift_pairing_mul, residualAmplitude_fderiv hw hy,
    residualAmplitude_fderiv hw hy]
  have hunit : ‖residualUnit y‖ ^ 2 = 1 := lift_residual_unit_sq hy
  rw [hunit, one_mul]
  simp only [Moving.real_inner_complex, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    residual_inner_plane]
  simp [rotPlane, EuclideanSpace.single]
  field_simp [hr.ne']
  linear_combination -(w ‖y‖ * deriv w ‖y‖) * residual_norm_plane y

end GPFilament

end
