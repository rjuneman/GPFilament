/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.Kernel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Integrals of the weights for the near-diagonal phase kernel -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Interval

namespace GPFilament.PhaseKernel

private theorem absWeight_continuous {r : ℝ} (hr : 0 < r) (k : ℕ) :
    Continuous (fun h : ℝ ↦ (r + |h|)⁻¹ ^ k) :=
  ((continuous_const.add continuous_abs).inv₀ fun h ↦
    (add_pos_of_pos_of_nonneg hr (abs_nonneg h)).ne').pow k

theorem integral_absWeight_one {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) :
    (∫ h in -a..a, (r + |h|)⁻¹) = 2 * Real.log ((r+a)/r) := by
  have hc : Continuous (fun h : ℝ ↦ (r + |h|)⁻¹) := by
    simpa only [pow_one] using absWeight_continuous hr 1
  have he : (∫ h in -a..(0 : ℝ), (r + |h|)⁻¹) =
      ∫ h in (0 : ℝ)..a, (r + |h|)⁻¹ := by
    simpa using (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := a)
      (f := fun h : ℝ ↦ (r + |h|)⁻¹)).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),he,← two_mul]
  congr 1
  calc
    (∫ h in (0 : ℝ)..a, (r + |h|)⁻¹) = ∫ h in (0 : ℝ)..a, (h+r)⁻¹ := by
      apply intervalIntegral.integral_congr
      intro h hh
      rw [uIcc_of_le ha] at hh
      dsimp only
      rw [abs_of_nonneg hh.1,add_comm]
    _ = _ := by
      rw [intervalIntegral.integral_comp_add_right (f := fun h : ℝ ↦ h⁻¹)]
      simp only [zero_add, ← one_div]
      rw [integral_one_div_of_pos hr (add_pos_of_nonneg_of_pos ha hr),add_comm a r]

theorem integral_absWeight_higher {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) {k : ℕ} (hk : 2 ≤ k) :
    (∫ h in -a..a, (r + |h|)⁻¹ ^ k) ≤ 2 * r ^ (1-(k:ℤ)) := by
  have hc := absWeight_continuous hr k
  have he : (∫ h in -a..(0 : ℝ), (r + |h|)⁻¹ ^ k) =
      ∫ h in (0 : ℝ)..a, (r + |h|)⁻¹ ^ k := by
    simpa using (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := a)
      (f := fun h : ℝ ↦ (r + |h|)⁻¹ ^ k)).symm
  have hv : (∫ h in (0 : ℝ)..a, (r + |h|)⁻¹ ^ k) =
      ((a+r) ^ (1-(k:ℤ)) - r ^ (1-(k:ℤ))) / (1-(k:ℝ)) := by
    calc
      (∫ h in (0 : ℝ)..a, (r + |h|)⁻¹ ^ k) =
          ∫ h in (0 : ℝ)..a, (h+r) ^ (-(k:ℤ)) := by
        apply intervalIntegral.integral_congr
        intro h hh
        rw [uIcc_of_le ha] at hh
        dsimp only
        rw [abs_of_nonneg hh.1,add_comm r,zpow_neg,zpow_natCast,inv_pow]
      _ = _ := by
        rw [intervalIntegral.integral_comp_add_right (f := fun h : ℝ ↦ h ^ (-(k:ℤ))),zero_add]
        have hmem : (0 : ℝ) ∉ [[r, a+r]] := by
          rw [uIcc_of_le (by linarith : r ≤ a+r)]
          exact fun H ↦ hr.not_ge H.1
        rw [integral_zpow (Or.inr ⟨by omega,hmem⟩)]
        push_cast
        rw [add_comm (-(k:ℤ))]
        ring_nf
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),he,hv,← two_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  apply (div_le_iff_of_neg (by linarith : 1 - (k:ℝ) < 0)).2
  have h₀ : 0 ≤ r ^ (1-(k:ℤ)) := zpow_nonneg hr.le _
  have h₁ : 0 ≤ (a+r) ^ (1-(k:ℤ)) := zpow_nonneg (by positivity) _
  nlinarith [mul_nonneg h₀ (sub_nonneg.mpr hk')]

theorem log_ratio_le {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (hr₁ : r ≤ 1) :
    Real.log ((r+a)/r) ≤ (1 + Real.log (1+a)) * (1 + |Real.log r|) := by
  rw [Real.log_div (by positivity : r+a ≠ 0) hr.ne']
  have hb : Real.log (r+a) ≤ Real.log (1+a) :=
    Real.log_le_log (by positivity) (by linarith)
  have hc : 0 ≤ Real.log (1+a) := Real.log_nonneg (by linarith)
  nlinarith [abs_nonneg (Real.log r), neg_le_abs (Real.log r),
    mul_nonneg hc (abs_nonneg (Real.log r))]

/-- Two pointwise bounds for the difference between the kernel and its axial value
combine into the integrable logarithmic weight. -/
theorem subtracted_weight {r h C x : ℝ} (hr : 0 < r) (hh : 0 < h) (hC : 0 ≤ C)
    (h₁ : x ≤ 2*C) (h₂ : x ≤ C*r/h) :
    x ≤ 4*C*r*(r+h)⁻¹ := by
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (add_pos hr hh)).mpr
  by_cases hx : h ≤ r
  · have H := mul_le_mul_of_nonneg_right h₁ (add_pos hr hh).le
    nlinarith [mul_nonneg hC (sub_nonneg.mpr hx)]
  · have H := (le_div_iff₀ hh).mp h₂
    have H' := mul_le_mul_of_nonneg_right h₁ hr.le
    linarith only [H,H',mul_nonneg hC hr.le]

/-- Integrating an order-zero remainder with its axial value subtracted gives the
`r (1 + |log r|)` bound. -/
theorem integral_subtracted_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a r C : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (hr₁ : r ≤ 1) (hC : 0 ≤ C)
    {g : ℝ → E} (hg : IntervalIntegrable g volume (-a) a)
    (hb : ∀ h ∈ Icc (-a) a, h ≠ 0 → ‖g h‖ ≤ 4*C*r*(r+|h|)⁻¹) :
    ‖∫ h in -a..a, g h‖ ≤ (8*C*(1+Real.log (1+a)))*r*(1+|Real.log r|) := by
  have ha' : -a ≤ a := by linarith
  have hc : Continuous (fun h : ℝ ↦ 4*C*r*(r+|h|)⁻¹) := by
    have hh := absWeight_continuous hr 1
    simp only [pow_one] at hh
    exact continuous_const.mul hh
  have hab : ∫ h in -a..a, ‖g h‖ ≤ ∫ h in -a..a, 4*C*r*(r+|h|)⁻¹ := by
    apply intervalIntegral.integral_mono_ae_restrict ha' hg.norm (hc.intervalIntegrable _ _)
    have hne : ∀ᵐ h : ℝ ∂volume, h ≠ 0 := by
      exact ae_iff.mpr (by simp)
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      hne.filter_mono MeasureTheory.ae_restrict_le] with h hh h0
    exact hb h hh h0
  calc
    _ ≤ _ := (intervalIntegral.norm_integral_le_integral_norm ha').trans hab
    _ = 4*C*r*(2*Real.log ((r+a)/r)) := by
      rw [intervalIntegral.integral_const_mul,integral_absWeight_one ha hr]
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left (log_ratio_le ha hr hr₁) (show 0 ≤ 8*C*r by positivity)
      calc
        _ = 8*C*r*Real.log ((r+a)/r) := by ring
        _ ≤ _ := hh
        _ = _ := by ring

/-- Normal derivatives of positive order have an integrable weight with one
power of the normal radius recovered, up to the logarithm at first order. -/
theorem integral_derivative_weight_bound {a r C : ℝ} (ha : 0 ≤ a) (hr : 0 < r)
    (hr₁ : r ≤ 1) (hC : 0 ≤ C) {k : ℕ} (hk : 1 ≤ k)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : IntervalIntegrable g volume (-a) a)
    (hb : ∀ h ∈ Icc (-a) a, ‖g h‖ ≤ C*(r+|h|)⁻¹ ^ k) :
    ‖∫ h in -a..a, g h‖ ≤ (2*C*(1+Real.log (1+a)))*r^(1-(k:ℤ))*(1+|Real.log r|) := by
  have ha' : -a ≤ a := by linarith
  have hc : Continuous (fun h : ℝ ↦ C*(r+|h|)⁻¹ ^ k) :=
    continuous_const.mul (absWeight_continuous hr k)
  have he : ∫ h in -a..a, ‖g h‖ ≤ ∫ h in -a..a, C*(r+|h|)⁻¹ ^ k :=
    intervalIntegral.integral_mono_on ha' hg.norm (hc.intervalIntegrable _ _) hb
  apply ((intervalIntegral.norm_integral_le_integral_norm ha').trans he).trans
  rw [intervalIntegral.integral_const_mul]
  have hlog : 0 ≤ Real.log (1+a) := Real.log_nonneg (by linarith)
  rcases Nat.eq_or_lt_of_le hk with rfl | hk'
  · simp only [pow_one,Int.natCast_one,sub_self,zpow_zero,mul_one]
    rw [integral_absWeight_one ha hr]
    calc
      _ = 2*C*Real.log ((r+a)/r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (log_ratio_le ha hr hr₁) (by positivity)
      _ = _ := by ring
  · apply (mul_le_mul_of_nonneg_left (integral_absWeight_higher ha hr (by omega)) hC).trans
    have H : 0 ≤ r^(1-(k:ℤ)) := zpow_nonneg hr.le _
    nlinarith [abs_nonneg (Real.log r),
      mul_nonneg (show 0 ≤ 2*C*r^(1-(k:ℤ)) by positivity) hlog,
      mul_nonneg (show 0 ≤ 2*C*(1+Real.log (1+a))*r^(1-(k:ℤ)) by positivity)
        (abs_nonneg (Real.log r))]

end GPFilament.PhaseKernel

end
