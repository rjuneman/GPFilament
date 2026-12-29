/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.Sequences
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # Bounds for the singular convolution symbols -/

@[expose] public section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff Interval

noncomputable section

namespace GPFilament

/-- The symbol of `log(1 - ∂²)^{1/2} ∂⁻¹ (1 - P₀)` is bounded. -/
theorem log_symbol_bounded (n : ℤ) (hn : n ≠ 0) : |Real.log (freqWeight n) / (2 * Real.pi * n)| ≤ 1 := by
  let x : ℝ := 2 * Real.pi * n
  have hx : 0 < |x| := abs_pos.mpr (mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr hn))
  have hb : freqWeight n ≤ 1 + |x| := by
    apply (sq_le_sq₀ (freqWeight_pos n).le (by positivity)).mp
    rw [freqWeight_sq, add_sq, sq_abs]
    change 1 + x ^ 2 ≤ 1 ^ 2 + 2 * 1 * |x| + x ^ 2
    linarith [abs_nonneg x]
  change |Real.log (freqWeight n) / x| ≤ 1
  rw [abs_div, abs_of_nonneg (freqWeight_log_nonneg n), div_le_one hx]
  linarith [Real.log_le_sub_one_of_pos (freqWeight_pos n)]

private theorem cutoff_tail {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    {r s a A B : ℝ} (hs : 0 < s) (hsr : s ≤ r) (ha : a ≠ 0) (has : |a|⁻¹ ≤ s)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hχA : ∀ x ∈ Icc s r, |χ x| ≤ A) (hχB : ∀ x ∈ Icc s r, |deriv χ x| ≤ B) :
    |∫ x in s..r, χ x * (Real.sin (a * x) / x)| ≤ 3 * A + B * (r - s) := by
  let u (x : ℝ) := χ x / x
  let u' (x : ℝ) := deriv χ x / x - χ x / x ^ 2
  let v (x : ℝ) := -Real.cos (a * x) / a
  have hp (x : ℝ) (hx : x ∈ Icc s r) : 0 < x := hs.trans_le hx.1
  have hi (x : ℝ) (hx : x ∈ Icc s r) : x⁻¹ ≤ |a| := by
    have := inv_anti₀ (inv_pos.mpr (abs_pos.mpr ha)) (has.trans hx.1)
    simpa only [inv_inv] using this
  have hdiv : ContinuousOn (fun x : ℝ ↦ x) (Icc s r) := continuous_id.continuousOn
  have huc : ContinuousOn u (Icc s r) :=
    hχ.continuous.continuousOn.div hdiv fun x hx ↦ (hp x hx).ne'
  have hu'c : ContinuousOn u' (Icc s r) :=
    ((hχ.continuous_deriv le_rfl).continuousOn.div hdiv fun x hx ↦ (hp x hx).ne').sub
      (hχ.continuous.continuousOn.div (hdiv.pow 2) fun x hx ↦ pow_ne_zero _ (hp x hx).ne')
  have hvc : Continuous v := ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).neg.div_const a)
  have hu (x : ℝ) (hx : x ∈ Icc s r) : HasDerivAt u (u' x) x := by
    simpa only [u, u', id_eq, mul_one, sub_div, sq, mul_div_mul_right _ _ (hp x hx).ne', Pi.div_def] using
      ((hχ.differentiable_one x).hasDerivAt.div (hasDerivAt_id x) (hp x hx).ne')
  have hv (x : ℝ) : HasDerivAt v (Real.sin (a * x)) x := by
    convert (((Real.hasDerivAt_cos (a * x)).comp x ((hasDerivAt_id x).const_mul a)).neg.div_const a) using 1
    · rfl
    · field_simp [ha]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (by simpa only [uIcc_of_le hsr] using huc) hvc.continuousOn
    (fun x hx ↦ hu x ⟨(by simpa only [min_eq_left hsr] using hx.1.le), (by simpa only [max_eq_right hsr] using hx.2.le)⟩)
    (fun x _ ↦ hv x)
    (hu'c.intervalIntegrable_of_Icc hsr)
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable s r)
  have hbd (x : ℝ) (hx : x ∈ Icc s r) : |u x * v x| ≤ A := by
    simp only [u, v, abs_mul, abs_div, abs_neg, abs_of_pos (hp x hx)]
    have hbv : |Real.cos (a * x)| / |a| ≤ |a|⁻¹ := by
      simpa only [one_div] using div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg a)
    calc
      _ ≤ (A / x) * |a|⁻¹ := mul_le_mul
        (div_le_div_of_nonneg_right (hχA x hx) (hp x hx).le) hbv (by positivity) (div_nonneg hA (hp x hx).le)
      _ = A * (x⁻¹ * |a|⁻¹) := by ring
      _ ≤ A := by
        have h := mul_le_mul_of_nonneg_right (hi x hx) (inv_nonneg.mpr (abs_nonneg a))
        rw [mul_inv_cancel₀ (abs_pos.mpr ha).ne'] at h
        simpa using mul_le_mul_of_nonneg_left h hA
  let g (x : ℝ) := B + A / |a| * (x ^ 2)⁻¹
  have hg (x : ℝ) (hx : x ∈ Icc s r) : |u' x * v x| ≤ g x := by
    have hc : |v x| ≤ |a|⁻¹ := by
      simpa only [v, abs_div, abs_neg, one_div] using
        div_le_div_of_nonneg_right (Real.abs_cos_le_one (a*x)) (abs_nonneg a)
    have huB : |u' x| ≤ B * |a| + A / x ^ 2 := by
      refine (abs_sub _ _).trans ?_
      simp only [abs_div, abs_of_pos (hp x hx), abs_of_pos (pow_pos (hp x hx) _)]
      refine add_le_add ?_ (div_le_div_of_nonneg_right (hχA x hx) (by positivity))
      rw [div_eq_mul_inv]
      exact mul_le_mul (hχB x hx) (hi x hx) (inv_nonneg.mpr (hp x hx).le) hB
    rw [abs_mul]
    refine (mul_le_mul huB hc (abs_nonneg _) (by positivity)).trans_eq ?_
    dsimp [g]
    field_simp
  have hrec : ContinuousOn (fun x : ℝ ↦ (x ^ 2)⁻¹) (Icc s r) :=
    (hdiv.pow 2).inv₀ fun x hx ↦ pow_ne_zero _ (hp x hx).ne'
  have hrecint : (∫ x in s..r, (x ^ 2)⁻¹) = s⁻¹ - r⁻¹ := by
    have hneg (x : ℝ) (hx : x ∈ uIcc s r) : HasDerivAt (fun x : ℝ ↦ -x⁻¹) ((x ^ 2)⁻¹) x := by
      rw [uIcc_of_le hsr] at hx
      convert ((hasDerivAt_id x).inv (hp x hx).ne').neg using 1
      · rfl
      · simp only [id_eq, neg_div, neg_neg, one_div]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hneg (hrec.intervalIntegrable_of_Icc hsr)]
    ring
  have hgi : (∫ x in s..r, g x) ≤ B * (r - s) + A := by
    dsimp [g]
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((hrec.intervalIntegrable_of_Icc hsr).const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hrecint, smul_eq_mul]
    have h := hi s ⟨le_rfl, hsr⟩
    have hr : 0 ≤ r⁻¹ := inv_nonneg.mpr (hs.le.trans hsr)
    have h' := mul_le_mul_of_nonneg_left (show s⁻¹ - r⁻¹ ≤ |a| by linarith) (show 0 ≤ A / |a| by positivity)
    rw [div_mul_cancel₀ _ (abs_pos.mpr ha).ne'] at h'
    linarith
  have hbint : |∫ x in s..r, u' x * v x| ≤ B * (r-s) + A := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm hsr).trans ?_
    refine (intervalIntegral.integral_mono_on hsr
      ((hu'c.mul hvc.continuousOn).intervalIntegrable_of_Icc hsr).norm
      ((continuousOn_const.add (continuousOn_const.mul hrec)).intervalIntegrable_of_Icc hsr)
      (fun x hx ↦ by simpa only [Real.norm_eq_abs, Pi.mul_apply, Pi.add_apply] using hg x hx)).trans hgi
  calc
    _ = |∫ x in s..r, u x * Real.sin (a * x)| := by
      congr 1
      apply intervalIntegral.integral_congr
      intro x _
      dsimp [u]
      ring
    _ ≤ _ := by
      rw [hibp]
      refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
      linarith [hbd r ⟨hsr, le_rfl⟩, hbd s ⟨le_rfl, hsr⟩, hbint]

/-- The symbol of the principal value convolution with `χ(h)/h` is bounded. -/
theorem cutoff_symbol_bounded {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (_hs : ∀ h, 1 / 4 ≤ |h| → χ h = 0) :
    ∃ C : ℝ, ∀ n : ℤ, |∫ h in (0 : ℝ)..(1 / 4), χ h * (Real.sin (2 * Real.pi * n * h) / h)| ≤ C := by
  let r : ℝ := 1 / 4
  have hr : 0 < r := by norm_num [r]
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := 0) (b := r)).exists_bound_of_continuousOn hχ.continuous.continuousOn
  have hc : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := 0) (b := r)).exists_bound_of_continuousOn (hc.continuous_deriv le_rfl).continuousOn
  have hA₀ : 0 ≤ A := (norm_nonneg (χ 0)).trans (hA 0 ⟨le_rfl, hr.le⟩)
  have hB₀ : 0 ≤ B := (norm_nonneg (deriv χ 0)).trans (hB 0 ⟨le_rfl, hr.le⟩)
  refine ⟨4 * A + B * r, fun n ↦ ?_⟩
  let a : ℝ := 2 * Real.pi * n
  let f (x : ℝ) := χ x * (Real.sin (a*x) / x)
  change |∫ x in (0 : ℝ)..r, f x| ≤ _
  by_cases ha : a = 0
  · simp [f, ha, show 0 ≤ 4 * A + B * r by positivity]
  let s := min r |a|⁻¹
  have hs : 0 < s := lt_min hr (inv_pos.mpr (abs_pos.mpr ha))
  have hsr : s ≤ r := min_le_left _ _
  have hfi (b c : ℝ) : IntervalIntegrable f volume b c := by
    have hcont : Continuous fun x : ℝ ↦ χ x * (a * Real.sinc (a*x)) :=
      hχ.continuous.mul (continuous_const.mul (Real.continuous_sinc.comp (continuous_const.mul continuous_id)))
    refine (hcont.intervalIntegrable b c).congr_ae ?_
    filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : ℝ))] with x hx
    dsimp [f]
    rw [Real.sinc_of_ne_zero (mul_ne_zero ha hx)]
    field_simp
  have hsmall : |∫ x in (0 : ℝ)..s, f x| ≤ A := by
    have hb (x : ℝ) (hx : x ∈ uIoc (0 : ℝ) s) : ‖f x‖ ≤ A * |a| := by
      rw [uIoc_of_le hs.le] at hx
      have hh : |Real.sin (a*x)| ≤ |a*x| := Real.abs_sin_le_abs
      rw [abs_mul, abs_of_pos hx.1] at hh
      simp only [f, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hx.1]
      exact mul_le_mul (by simpa only [Real.norm_eq_abs] using hA x ⟨hx.1.le, hx.2.trans hsr⟩)
        ((div_le_iff₀ hx.1).mpr hh) (div_nonneg (abs_nonneg _) hx.1.le) hA₀
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [sub_zero, abs_of_pos hs] at h
    change ‖∫ x in (0 : ℝ)..s, f x‖ ≤ A * |a| * s at h
    rw [Real.norm_eq_abs] at h
    have hmul := mul_le_mul_of_nonneg_left (min_le_right r (|a|⁻¹)) (show 0 ≤ A * |a| by positivity)
    rw [mul_assoc (A : ℝ) |a| (|a|⁻¹), mul_inv_cancel₀ (abs_pos.mpr ha).ne', mul_one] at hmul
    exact h.trans hmul
  by_cases hshort : r ≤ |a|⁻¹
  · have hs' : s = r := min_eq_left hshort
    rw [hs'] at hsmall
    exact hsmall.trans (by linarith [mul_nonneg hB₀ hr.le])
  have hsplit : |a|⁻¹ ≤ s := (min_eq_right (not_le.mp hshort).le).ge
  have htail := cutoff_tail hc hs hsr ha hsplit hA₀ hB₀
    (fun x hx ↦ by simpa only [Real.norm_eq_abs] using hA x ⟨hs.le.trans hx.1, hx.2⟩)
    (fun x hx ↦ by simpa only [Real.norm_eq_abs] using hB x ⟨hs.le.trans hx.1, hx.2⟩)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hfi 0 s) (hfi s r)]
  change |∫ x in s..r, f x| ≤ _ at htail
  refine (abs_add_le _ _).trans ((add_le_add hsmall htail).trans ?_)
  nlinarith [mul_nonneg hB₀ hs.le]

end GPFilament
