/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftStaticPairing
import GPFilament.Linear.LiftEnergyRadial
import GPFilament.Linear.DiscGeometry
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import GPFilament.Linear.MovingCalculus
import GPFilament.Analysis.SobolevEmbedding

/-! # Phase and amplitude products in the diagonal estimate -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Real
open scoped InnerProductSpace

namespace GPFilament.LiftStatic

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- A phase and amplitude decomposition that does not require choosing an argument. -/
theorem inner_phase_amplitude (V G h : ℂ) :
    ‖V‖ ^ 2 * ⟪G,h⟫_ℝ =
      ⟪V,G⟫_ℝ * ⟪V,h⟫_ℝ + ⟪Complex.I * V,G⟫_ℝ * ⟪Complex.I * V,h⟫_ℝ := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [Moving.real_inner_complex,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]
  ring

theorem abs_inner_phase_amplitude {V G h : ℂ} {m : ℝ} (hm : 0 < m) (hV : m ≤ ‖V‖) :
    |⟪G,h⟫_ℝ| ≤ m⁻¹ ^ 2 *
      (|⟪V,G⟫_ℝ| * |⟪V,h⟫_ℝ| + |⟪Complex.I * V,G⟫_ℝ| * |⟪Complex.I * V,h⟫_ℝ|) := by
  have hp := hm.trans_le hV
  have hab := abs_add_le (⟪V,G⟫_ℝ * ⟪V,h⟫_ℝ) (⟪Complex.I * V,G⟫_ℝ * ⟪Complex.I * V,h⟫_ℝ)
  rw [← inner_phase_amplitude,abs_mul,abs_of_nonneg (sq_nonneg ‖V‖),abs_mul,abs_mul] at hab
  have hh := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm.le hV 2) (abs_nonneg ⟪G,h⟫_ℝ)).trans hab
  rw [mul_comm (m ^ 2) |⟪G,h⟫_ℝ|] at hh
  have he := (le_div_iff₀ (by positivity : 0 < m ^ 2)).2 hh
  simpa only [inv_pow,inv_mul_eq_div] using he

theorem inverse_radius_cube_mass {R : ℝ} (hR : 1 ≤ R) :
    (∫ y in ball (0 : ℝ²) R, (max 1 ‖y‖)⁻¹ ^ 3) ≤ 3 * Real.pi := by
  let f (y : ℝ²) := (max 1 ‖y‖)⁻¹ ^ 3
  have hf : Continuous f :=
    (continuous_const.max continuous_norm).inv₀ (fun y ↦
      (zero_lt_one.trans_le (le_max_left 1 ‖y‖)).ne') |>.pow 3
  have hi : IntegrableOn f (ball 0 R) :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  change (∫ y in ball (0 : ℝ²) R, f y) ≤ _
  rw [DiscCoercivity.integral_ball (zero_le_one.trans hR) hi]
  have hcut : (∫ r in (0 : ℝ)..R, r * ∫ t in (0 : ℝ)..2 * Real.pi, f (EuclideanSpace.polar r t)) =
      ∫ r in (0 : ℝ)..R, (2 * Real.pi) * (r * (max 1 r)⁻¹ ^ 3) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le (zero_le_one.trans hR)] at hr
    simp [f,EuclideanSpace.norm_polar,abs_of_nonneg hr.1]
    ring
  rw [hcut,intervalIntegral.integral_const_mul]
  have hc : Continuous (fun r : ℝ ↦ r * (max 1 r)⁻¹ ^ 3) :=
    continuous_id.mul (((continuous_const.max continuous_id).inv₀ (fun r ↦
      (zero_lt_one.trans_le (le_max_left 1 r)).ne')).pow 3)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 1)
    (hc.intervalIntegrable 1 R)]
  have h₀ : (∫ r in (0 : ℝ)..1, r * (max 1 r)⁻¹ ^ 3) = 1 / 2 := by
    calc
      _ = ∫ r in (0 : ℝ)..1, r := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le zero_le_one] at hr
        simp [max_eq_left hr.2]
      _ = _ := by simp
  have h₁ : (∫ r in (1 : ℝ)..R, r * (max 1 r)⁻¹ ^ 3) = 1 - R⁻¹ := by
    calc
      _ = ∫ r in (1 : ℝ)..R, r ^ (-2 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le hR] at hr
        dsimp only
        rw [max_eq_right hr.1,Real.rpow_neg (zero_le_one.trans hr.1),Real.rpow_two]
        field_simp [(zero_lt_one.trans_le hr.1).ne']
      _ = _ := by
        have hh : (0 : ℝ) ∉ uIcc 1 R := by rw [uIcc_of_le hR]; norm_num
        rw [integral_rpow (Or.inr ⟨by norm_num,hh⟩),
          show (-2 : ℝ) + 1 = -1 by norm_num,Real.rpow_neg_one,Real.one_rpow]
        ring
  rw [h₀,h₁]
  nlinarith only [mul_nonneg (le_of_lt Real.pi_pos) (inv_nonneg.mpr (zero_le_one.trans hR))]

end GPFilament.LiftStatic

end
