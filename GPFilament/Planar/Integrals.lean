/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.Source
public import GLSolvability.Preliminaries.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Integrals of powers and exponentials -/

@[expose] public section

open MeasureTheory Set Asymptotics Filter
open scoped Interval Topology

noncomputable section

namespace GPFilament.PlanarIntegral

theorem norm_integral_le_of_bound {f g : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hg : IntervalIntegrable g volume a b)
    (h : ∀ s ∈ Ioc a b, |f s| ≤ C * g s) :
    |∫ s in a..b, f s| ≤ C * ∫ s in a..b, g s := by
  rw [← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le hab
    (.of_forall fun s hs => by simpa only [Real.norm_eq_abs] using h s hs) (hg.const_mul C)

theorem norm_tail_le_of_bound {f g : ℝ → ℝ} {r C : ℝ} (hf : IntegrableOn f (Ioi r))
    (hg : IntegrableOn g (Ioi r)) (h : ∀ s ∈ Ioi r, |f s| ≤ C * g s) :
    |∫ s in Ioi r, f s| ≤ C * ∫ s in Ioi r, g s := by
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm f).trans
    (setIntegral_mono_on hf.norm (hg.const_mul C) measurableSet_Ioi
      (fun s hs => by simpa only [Real.norm_eq_abs] using h s hs))

theorem intervalIntegrable_of_pos {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : IntervalIntegrable f volume a b :=
  ((uIcc_of_le hab).symm ▸ hf.mono (fun _ hx => ha.trans_le hx.1) :
    ContinuousOn f (uIcc a b)).intervalIntegrable

theorem intervalIntegrable_from_zero {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) {C a r : ℝ}
    (hC : 0 ≤ C) (ha : 0 ≤ a) (hr : 0 < r)
    (h : ∀ s ∈ Ioc (0 : ℝ) 1, |f s| ≤ C * s ^ a) : IntervalIntegrable f volume 0 r :=
  hf.intervalIntegrable_zero_of_bounded
    (fun s hs => (h s hs).trans (mul_le_of_le_one_right hC (Real.rpow_le_one hs.1.le hs.2 ha))) hr

theorem abs_integral_from_zero {f : ℝ → ℝ} {C a r : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hr : r ∈ Ioc (0 : ℝ) 1) (h : ∀ s ∈ Ioc (0 : ℝ) 1, |f s| ≤ C * s ^ a) :
    |∫ s in (0 : ℝ)..r, f s| ≤ C * r ^ (a + 1) := by
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := r)
    (C := C * r ^ a) (f := f) fun s hs => by
      rw [uIoc_of_le hr.1.le] at hs
      rw [Real.norm_eq_abs]
      exact (h s ⟨hs.1, hs.2.trans hr.2⟩).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.1.le hs.2 ha) hC)
  simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos hr.1, Real.rpow_add_one hr.1.ne', mul_assoc] using hb

theorem integrableOn_tail_of_support {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0))
    (hs : ∃ R, ∀ s, R ≤ s → f s = 0) {r : ℝ} (hr : 0 < r) : IntegrableOn f (Ioi r) := by
  obtain ⟨R, hR⟩ := hs
  let b := max r R
  have hrb : r ≤ b := le_max_left _ _
  rw [← Ioc_union_Ioi_eq_Ioi hrb]
  refine (intervalIntegrable_of_pos hf hr hrb).1.union ?_
  exact integrableOn_zero.congr_fun
    (fun _ hx => (hR _ ((le_max_right r R).trans hx.le)).symm) measurableSet_Ioi

theorem integral_power_from_one (a : ℝ) {r : ℝ} (hr : 1 ≤ r) :
    (∫ s in (1 : ℝ)..r, s ^ (a - 1)) ≤ r ^ max a 0 * Real.log r := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hp : IntervalIntegrable (fun s : ℝ => s ^ (a - 1)) volume 1 r :=
    intervalIntegrable_of_pos (continuousOn_id.rpow_const fun _ hx => Or.inl hx.ne') one_pos hr
  have hi : IntervalIntegrable (fun s : ℝ => s⁻¹) volume 1 r :=
    intervalIntegrable_of_pos (continuousOn_id.inv₀ fun _ hx => hx.ne') one_pos hr
  have he : (∫ s in (1 : ℝ)..r, s⁻¹) = Real.log r := by
    rw [integral_inv (by rw [uIcc_of_le hr]; simp), div_one]
  rw [← he, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hr hp (hi.const_mul _) fun s hs => ?_
  have hs0 : 0 < s := zero_lt_one.trans_le hs.1
  rw [Real.rpow_sub_one hs0.ne', div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow_of_exponent_le hs.1 (le_max_left _ _)).trans
      (Real.rpow_le_rpow (zero_le_one.trans hs.1) hs.2 (le_max_right _ _))) (inv_nonneg.mpr hs0.le)

theorem abs_from_one_power {f : ℝ → ℝ} {C a r : ℝ}
    (hC : 0 ≤ C) (hr : 1 ≤ r) (h : ∀ s, 1 ≤ s → |f s| ≤ C * s ^ (a - 1)) :
    |∫ s in (1 : ℝ)..r, f s| ≤ C * (r ^ max a 0 * Real.log r) := by
  have hc : ContinuousOn (fun s : ℝ => s ^ (a - 1)) (Ioi 0) :=
    continuousOn_id.rpow_const fun _ hx => Or.inl hx.ne'
  have hg := intervalIntegrable_of_pos hc one_pos hr
  exact (norm_integral_le_of_bound hr hg (fun s hs => h s hs.1.le)).trans
    (mul_le_mul_of_nonneg_left (integral_power_from_one a hr) hC)

theorem integral_power_to_infinity {a r : ℝ} (ha : a < 0) (hr : 0 < r) :
    (∫ s in Ioi r, s ^ (a - 1)) = r ^ a / (-a) := by
  rw [integral_Ioi_rpow_of_lt (by linarith : a - 1 < -1) hr]
  ring_nf

theorem integral_power_to_one (a : ℝ) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    (∫ s in r..1, s ^ (a - 1)) ≤
      if a = 0 then -Real.log r else |a|⁻¹ * r ^ min a 0 := by
  have hnot : (0 : ℝ) ∉ uIcc r 1 := by rw [uIcc_of_le hr.2]; exact fun h => hr.1.not_ge h.1
  by_cases ha : a = 0
  · subst a
    simp only [zero_sub, Real.rpow_neg_one, integral_inv hnot, one_div, Real.log_inv, le_refl, ite_true]
  rw [ite_eq_right ha, integral_rpow (Or.inr ⟨fun h => ha (by linarith), hnot⟩),
    show a - 1 + 1 = a by ring, Real.one_rpow]
  rcases lt_or_gt_of_ne ha with h | h
  · rw [min_eq_left h.le, abs_of_neg h, div_eq_mul_inv]
    have hn : (-a)⁻¹ = -(a⁻¹) := inv_neg
    rw [hn]
    have hia : a⁻¹ < 0 := inv_lt_zero.mpr h
    linarith
  · rw [min_eq_right h.le, abs_of_pos h, Real.rpow_zero, mul_one, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr h.le) (sub_le_self _ (Real.rpow_nonneg hr.1.le _))

/-- The factor left when comparing two powers at radii at least one is bounded by an
exponential in their separation, with any positive exponential rate. -/
theorem exists_power_ratio_bound (a : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r s : ℝ, 1 ≤ r → 1 ≤ s →
      s ^ a ≤ B * r ^ a * Real.exp (d * |s - r|) := by
  obtain ⟨M, hM⟩ := (isLittleO_rpow_exp_pos_mul_atTop |a| hd).isBigO.bound
  obtain ⟨R, hR⟩ := eventually_atTop.mp hM
  let f := fun x : ℝ => x ^ |a| / Real.exp (d * x)
  have hc : Continuous f := (Real.continuous_rpow_const (abs_nonneg _)).div
    (by fun_prop) (fun _ => (Real.exp_pos _).ne')
  obtain ⟨N, hN⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (1 : ℝ) (max 1 R))
    hc.continuousOn
  let C := max 0 (max M N)
  have hC : 0 ≤ C := le_max_left _ _
  have hB (x : ℝ) (hx : 1 ≤ x) : x ^ |a| ≤ C * Real.exp (d * x) := by
    by_cases h : R ≤ x
    · have h' := hR x h
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) _),
        Real.norm_of_nonneg (Real.exp_pos _).le] at h'
      exact h'.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
        (Real.exp_pos _).le)
    · have h' := hN x ⟨hx, (lt_of_not_ge h).le.trans (le_max_right _ _)⟩
      change ‖x ^ |a| / Real.exp (d * x)‖ ≤ N at h'
      rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (Real.exp_pos _)] at h'
      exact h'.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
        (Real.exp_pos _).le)
  refine ⟨C * Real.exp d, by positivity, fun r s hr hs => ?_⟩
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hle (x y : ℝ) (hy : 1 ≤ y) : x / y ≤ 1 + |x - y| := by
    rw [div_le_iff₀ (zero_lt_one.trans_le hy), add_mul, one_mul]
    nlinarith [le_abs_self (x - y), mul_nonneg (abs_nonneg (x - y)) (sub_nonneg.mpr hy)]
  have he : s ^ a / r ^ a ≤ (1 + |s - r|) ^ |a| := by
    rcases le_total 0 a with ha | ha
    · rw [← Real.div_rpow hs0.le hr0.le, abs_of_nonneg ha]
      exact Real.rpow_le_rpow (by positivity) (hle s r hr) ha
    · rw [← neg_neg a, Real.rpow_neg hs0.le, Real.rpow_neg hr0.le, inv_div_inv,
        ← Real.div_rpow hr0.le hs0.le, neg_neg, abs_of_nonpos ha, abs_sub_comm]
      exact Real.rpow_le_rpow (by positivity) (hle r s hs) (neg_nonneg.mpr ha)
  have h := hB (1 + |s - r|) (by linarith [abs_nonneg (s - r)])
  rw [mul_add, mul_one, Real.exp_add] at h
  have := (div_le_iff₀ (Real.rpow_pos_of_pos hr0 a)).mp (he.trans h)
  convert this using 1; ring

/-- A polynomial weight times an exponential can be integrated towards either end
without changing the polynomial order. -/
theorem exists_power_exp_integral_bound (a : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r →
      (∫ s in (1 : ℝ)..r, s ^ a * Real.exp (d * s)) ≤ C * r ^ a * Real.exp (d * r) ∧
      (∫ s in Ioi r, s ^ a * Real.exp (-(d * s))) ≤ C * r ^ a * Real.exp (-(d * r)) := by
  obtain ⟨B, hB, hratio⟩ := exists_power_ratio_bound a (half_pos hd)
  refine ⟨B / (d / 2), by positivity, fun r hr => ?_⟩
  have hr0 := zero_lt_one.trans_le hr
  have hc : ContinuousOn (fun s : ℝ => s ^ a) (Ioi 0) :=
    continuousOn_id.rpow_const fun _ hx => Or.inl hx.ne'
  constructor
  · have hnorm (s : ℝ) (hs : s ∈ Icc 1 r) :
        s ^ a * Real.exp (d * s) ≤ B * r ^ a * Real.exp (d * r / 2) * Real.exp (d / 2 * s) := by
      calc
        _ ≤ (B * r ^ a * Real.exp (d / 2 * |s - r|)) * Real.exp (d * s) :=
          mul_le_mul_of_nonneg_right (hratio r s hr hs.1) (Real.exp_pos _).le
        _ = _ := by
          rw [abs_of_nonpos (sub_nonpos.mpr hs.2),
            show d / 2 * -(s - r) = d * r / 2 - d / 2 * s by ring, Real.exp_sub]
          have he : Real.exp (d * s) = Real.exp (d / 2 * s) ^ 2 := by rw [pow_two, ← Real.exp_add]; congr 1; ring
          rw [he]
          field_simp
    let D := B * r ^ a * Real.exp (d * r / 2)
    have hD : 0 ≤ D := by positivity
    have hg : IntervalIntegrable (fun s : ℝ => Real.exp (d / 2 * s)) volume 1 r := (by fun_prop : Continuous _).intervalIntegrable _ _
    calc
      _ ≤ ∫ s in (1 : ℝ)..r, D * Real.exp (d / 2 * s) :=
        intervalIntegral.integral_mono_on hr
          (intervalIntegrable_of_pos (hc.mul (by fun_prop)) one_pos hr) (hg.const_mul _) hnorm
      _ ≤ D * ∫ s in Iic r, Real.exp (d / 2 * s) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hr]
        exact mul_le_mul_of_nonneg_left
          (setIntegral_mono_set (integrableOn_exp_mul_Iic (half_pos hd) r)
            (.of_forall fun _ => (Real.exp_pos _).le)
            (Filter.Eventually.of_forall fun _ hs => hs.2)) hD
      _ = _ := by
        rw [integral_exp_mul_Iic (half_pos hd)]
        dsimp [D]
        have he : Real.exp (d * r / 2) * Real.exp (d / 2 * r) = Real.exp (d * r) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [← he]
        ring
  · let D := B * r ^ a * Real.exp (-(d * r / 2))
    have hg : IntegrableOn (fun s : ℝ => D * Real.exp (-(d / 2) * s)) (Ioi r) :=
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos (half_pos hd)) r).const_mul D
    have hnorm (s : ℝ) (hs : s ∈ Ioi r) :
        s ^ a * Real.exp (-(d * s)) ≤ D * Real.exp (-(d / 2) * s) := by
      calc
        _ ≤ (B * r ^ a * Real.exp (d / 2 * |s - r|)) * Real.exp (-(d * s)) :=
          mul_le_mul_of_nonneg_right (hratio r s hr (hr.trans hs.le)) (Real.exp_pos _).le
        _ = _ := by
          dsimp [D]
          rw [abs_of_nonneg (sub_nonneg.mpr hs.le)]
          have he : Real.exp (d / 2 * (s - r)) * Real.exp (-(d * s)) =
              Real.exp (-(d * r / 2)) * Real.exp (-(d / 2) * s) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1
            ring
          rw [mul_assoc, he]
          ring
    have hf : IntegrableOn (fun s : ℝ => s ^ a * Real.exp (-(d * s))) (Ioi r) :=
      hg.mono' (((hc.mul (by fun_prop)).mono (Ioi_subset_Ioi hr0.le)).aestronglyMeasurable measurableSet_Ioi)
        ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun s hs => by
          rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hr0.trans hs).le _) (Real.exp_pos _).le)]
          exact hnorm s hs))
    calc
      _ ≤ ∫ s in Ioi r, D * Real.exp (-(d / 2) * s) := setIntegral_mono_on hf hg measurableSet_Ioi hnorm
      _ = _ := by
        rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos (half_pos hd))]
        dsimp [D]
        have he : Real.exp (-(d * r / 2)) * Real.exp (-(d / 2) * r) = Real.exp (-(d * r)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [← he]
        simp only [neg_div_neg_eq]
        ring

end GPFilament.PlanarIntegral
