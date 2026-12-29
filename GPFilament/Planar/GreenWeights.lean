/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.GreenRepresentation

/-! # Weighted bounds for the integrals in Green’s formulas -/

@[expose] public section

open MeasureTheory Set Asymptotics Filter
open scoped InnerProductSpace Interval Topology

noncomputable section

namespace GPFilament

open PlanarIntegral
open GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The weighted integrands used in the radial Green formulas. -/
def modeIntegrand (w : ℝ → ℝ) (f z : ℝ → ℝ²) (s : ℝ) : ℝ :=
  w s ^ 2 * s * ⟪f s, z s⟫_ℝ

theorem modeIntegrand_continuousOn {w : ℝ → ℝ} (hw : IsVortexProfile w)
    {f z : ℝ → ℝ²} (hf : ContinuousOn f (Ioi 0)) (hz : ContinuousOn z (Ioi 0)) :
    ContinuousOn (modeIntegrand w f z) (Ioi 0) :=
  (((hw.continuousOn.mono Ioi_subset_Ici_self).pow 2).mul continuousOn_id).mul (hf.inner hz)

theorem modeIntegrand_support {p q A : ℝ} {w : ℝ → ℝ} {f z : ℝ → ℝ²} (hf : IsModeSource p q A f) :
    ∃ R, ∀ s, R ≤ s → modeIntegrand w f z s = 0 := by
  obtain ⟨R, hR⟩ := hf.support
  exact ⟨R, fun s hs => by simp [modeIntegrand, hR s hs]⟩

theorem modeIntegrand_inner_bound {p q A K B e s : ℝ} {w : ℝ → ℝ} {f z : ℝ → ℝ²}
    (hf : IsModeSource p q A f) (hs : s ∈ Ioc (0 : ℝ) 1) (hK : 0 ≤ K) (_hB : 0 ≤ B)
    (hw : w s ^ 2 ≤ K * s ^ 2) (hz : ‖z s‖ ≤ B * s ^ e) :
    |modeIntegrand w f z s| ≤ (K * A * B) * s ^ (e + 2) := by
  have ha : 0 ≤ A := by simpa using (norm_nonneg (f 1)).trans (hf.inner 1 ⟨one_pos, le_rfl⟩)
  have hs0 := hs.1
  unfold modeIntegrand
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos hs0]
  calc
    _ ≤ (K * s ^ 2) * s * ((A / s) * (B * s ^ e)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right hw hs0.le)
        ((abs_real_inner_le_norm _ _).trans (mul_le_mul (hf.inner s hs) hz (norm_nonneg _) (by positivity)))
        (abs_nonneg _) (by positivity)
    _ = _ := by
      rw [Real.rpow_add hs0, Real.rpow_two]
      field_simp [hs0.ne']

/-- Multiply the two component envelopes and discard the smaller exponent. -/
theorem modeIntegrand_outer_bound {p q A B a b d s : ℝ} {w : ℝ → ℝ} {f z : ℝ → ℝ²}
    (hw : IsVortexProfile w) (hf : IsModeSource p q A f) (hs : 1 ≤ s) (hB : 0 ≤ B)
    (hz₀ : |z s 0| ≤ B * s ^ a * Real.exp (d * s))
    (hz₁ : |z s 1| ≤ B * s ^ b * Real.exp (d * s)) :
    |modeIntegrand w f z s| ≤ (2 * A * B) * s ^ max (p + a - 1) (q + b + 1) * Real.exp (d * s) := by
  have hs0 := zero_lt_one.trans_le hs
  have ha : 0 ≤ A := by simpa using (norm_nonneg (f 1)).trans (hf.inner 1 ⟨one_pos, le_rfl⟩)
  let e := max (p + a - 1) (q + b + 1)
  have he₀ := Real.rpow_le_rpow_of_exponent_le hs (le_max_left (p + a - 1) (q + b + 1))
  have he₁ := Real.rpow_le_rpow_of_exponent_le hs (le_max_right (p + a - 1) (q + b + 1))
  refine (ModeOneEstimates.abs_integrand_le_infty hs0
    (pow_le_one₀ (hw.pos hs0).le (hw.lt_one hs0).le) (hf.outer s hs).1 (hf.outer s hs).2 hz₀ hz₁).trans ?_
  calc
    _ = (A * B) * (s ^ (p + a - 1) + s ^ (q + b + 1)) * Real.exp (d * s) := by
      rw [show p + a - 1 = (p - 2) + a + 1 by ring, show q + b + 1 = q + b + 1 from rfl]
      simp only [Real.rpow_add hs0, Real.rpow_one]
      ring
    _ ≤ (2 * A * B) * s ^ e * Real.exp (d * s) := by
      rw [show 2 * A * B * s ^ e = (A * B) * (s ^ e + s ^ e) by ring]
      gcongr

theorem abs_integral_from_zero_power_large {g : ℝ → ℝ} (hg : ContinuousOn g (Ioi 0))
    {A e r : ℝ} (hA : 0 ≤ A) (he : 0 ≤ e) (hr : 1 ≤ r) (hI : IntervalIntegrable g volume 0 1)
    (hbase : |∫ s in (0 : ℝ)..1, g s| ≤ A) (h : ∀ s, 1 ≤ s → |g s| ≤ A * s ^ (e - 1)) :
    |∫ s in (0 : ℝ)..r, g s| ≤ A * (r ^ e * (1 + Real.log r)) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals hI (intervalIntegrable_of_pos hg one_pos hr)]
  have he' := abs_from_one_power hA hr h
  rw [max_eq_left he] at he'
  have h₀ : A ≤ A * r ^ e := le_mul_of_one_le_right hA (Real.one_le_rpow hr he)
  exact (abs_add_le _ _).trans ((add_le_add (hbase.trans h₀) he').trans_eq (by ring))

theorem abs_integral_tail_power {g : ℝ → ℝ} {A e r : ℝ} (_hA : 0 ≤ A) (he : e < 0)
    (hr : 1 ≤ r) (hg : IntegrableOn g (Ioi r)) (h : ∀ s, 1 ≤ s → |g s| ≤ A * s ^ (e - 1)) :
    |∫ s in Ioi r, g s| ≤ (A / (-e)) * r ^ e := by
  have hr0 := zero_lt_one.trans_le hr
  have hI := integrableOn_Ioi_rpow_of_lt (by linarith : e - 1 < -1) hr0
  exact (norm_tail_le_of_bound hg hI (fun s hs => h s (hr.trans hs.le))).trans_eq (by
    rw [integral_power_to_infinity he hr0]
    ring)

theorem abs_integral_from_zero_exp {d : ℝ} (hd : 0 < d) (e : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {g : ℝ → ℝ} {A r : ℝ}, ContinuousOn g (Ioi 0) →
      0 ≤ A → 1 ≤ r → IntervalIntegrable g volume 0 1 → |∫ s in (0 : ℝ)..1, g s| ≤ A →
      (∀ s, 1 ≤ s → |g s| ≤ A * s ^ e * Real.exp (d * s)) →
        |∫ s in (0 : ℝ)..r, g s| ≤ C * A * r ^ e * Real.exp (d * r) := by
  obtain ⟨C, hC, hpow⟩ := exists_power_exp_integral_bound e hd
  obtain ⟨B, hB, hratio⟩ := exists_power_ratio_bound e hd
  refine ⟨B + C, by positivity, fun {g A r} hg hA hr hI hbase h => ?_⟩
  have h₀ := hratio r 1 hr le_rfl
  rw [Real.one_rpow, abs_of_nonpos (sub_nonpos.mpr hr), neg_sub] at h₀
  have h₀' : 1 ≤ B * r ^ e * Real.exp (d * r) :=
    h₀.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity))
  have h₁ : |∫ s in (1 : ℝ)..r, g s| ≤ A * (C * r ^ e * Real.exp (d * r)) := by
    have hc : ContinuousOn (fun s : ℝ => s ^ e * Real.exp (d * s)) (Ioi 0) :=
      (continuousOn_id.rpow_const fun _ (hx : _ ∈ Ioi (0 : ℝ)) => Or.inl hx.ne').mul (by fun_prop)
    have hI := intervalIntegrable_of_pos hc one_pos hr
    exact (norm_integral_le_of_bound hr hI (fun s hs => by simpa only [mul_assoc] using h s hs.1.le)).trans
      (mul_le_mul_of_nonneg_left (hpow r hr).1 hA)
  rw [← intervalIntegral.integral_add_adjacent_intervals hI (intervalIntegrable_of_pos hg one_pos hr)]
  exact (abs_add_le _ _).trans ((add_le_add (hbase.trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h₀' hA)) h₁).trans_eq (by ring))

theorem abs_integral_tail_exp {d : ℝ} (hd : 0 < d) (e : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {g : ℝ → ℝ} {A r : ℝ}, IntegrableOn g (Ioi r) →
      0 ≤ A → 1 ≤ r → (∀ s, 1 ≤ s → |g s| ≤ A * s ^ e * Real.exp (-(d * s))) →
        |∫ s in Ioi r, g s| ≤ C * A * r ^ e * Real.exp (-(d * r)) := by
  obtain ⟨C, hC, hpow⟩ := exists_power_exp_integral_bound e hd
  refine ⟨C, hC, fun {g A r} hg hA hr h => ?_⟩
  let E := fun s : ℝ => s ^ e * Real.exp (-(d * s))
  have hc : ContinuousOn E (Ioi r) :=
    ((continuousOn_id.rpow_const fun _ (hs : _ ∈ Ioi r) => Or.inl (zero_lt_one.trans_le (hr.trans hs.le)).ne').mul
      (by fun_prop))
  obtain ⟨B, hB, hratio⟩ := exists_power_ratio_bound e (half_pos hd)
  have hmodel : IntegrableOn (fun s : ℝ => (B * r ^ e) * Real.exp (-(d / 2) * s)) (Ioi r) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos (half_pos hd)) r).const_mul _
  have hI : IntegrableOn E (Ioi r) := by
    refine hmodel.mono' (hc.aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun s hs => ?_)
    have hs0 : 0 < s := zero_lt_one.trans_le (hr.trans hs.le)
    rw [Real.norm_of_nonneg (by dsimp [E]; positivity)]
    calc
      E s ≤ (B * r ^ e * Real.exp (d / 2 * |s - r|)) * Real.exp (-(d * s)) :=
        mul_le_mul_of_nonneg_right (hratio r s hr (hr.trans hs.le)) (Real.exp_pos _).le
      _ = (B * r ^ e) * Real.exp (-(d / 2 * r)) * Real.exp (-(d / 2) * s) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hs.le)]
        have he : Real.exp (d / 2 * (s - r)) * Real.exp (-(d * s)) =
            Real.exp (-(d / 2 * r)) * Real.exp (-(d / 2) * s) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        rw [mul_assoc, he]
        ring
      _ ≤ _ := by
        have h₀ : Real.exp (-(d / 2 * r)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) h₀) (Real.exp_pos _).le
  exact (norm_tail_le_of_bound hg hI (fun s hs => by simpa only [E, mul_assoc] using h s (hr.trans hs.le))).trans
    ((mul_le_mul_of_nonneg_left (hpow r hr).2 hA).trans_eq (by ring))


theorem abs_integral_to_one_bound {g : ℝ → ℝ} (_hg : ContinuousOn g (Ioi 0))
    {A e r : ℝ} (he : e ≤ 0) (hA : 0 ≤ A) (hr : r ∈ Ioc (0 : ℝ) 1)
    (h : ∀ s ∈ Ioc (0 : ℝ) 1, |g s| ≤ A * s ^ e) :
    |∫ s in r..1, g s| ≤ A * r ^ e := by
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (C := A * r ^ e) (f := g) (a := r) (b := 1) fun s hs => by
      rw [uIoc_of_le hr.2] at hs
      rw [Real.norm_eq_abs]
      exact (h s ⟨hr.1.trans hs.1, hs.2⟩).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr.1 hs.1.le he) hA)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr.2)] at hh
  exact hh.trans (mul_le_of_le_one_right (by positivity [hr.1.le]) (by linarith [hr.1]))

theorem abs_integral_tail_small_bound {g : ℝ → ℝ} (hg : ContinuousOn g (Ioi 0))
    {A e r : ℝ} (he : e ≤ 0) (hA : 0 ≤ A) (hr : r ∈ Ioc (0 : ℝ) 1)
    (hI : IntegrableOn g (Ioi r)) (hbase : |∫ s in Ioi (1 : ℝ), g s| ≤ A)
    (h : ∀ s ∈ Ioc (0 : ℝ) 1, |g s| ≤ A * s ^ e) :
    |∫ s in Ioi r, g s| ≤ 2 * A * r ^ e := by
  have hEq : (∫ s in Ioi r, g s) = (∫ s in r..1, g s) + ∫ s in Ioi (1 : ℝ), g s := by
    rw [← intervalIntegral.integral_Ioi_sub_Ioi hI hr.2]
    ring
  rw [hEq]
  exact (abs_add_le _ _).trans ((add_le_add (abs_integral_to_one_bound hg he hA hr h)
    (hbase.trans (le_mul_of_one_le_right hA (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr.1 hr.2 he)))).trans_eq (by ring))

theorem small_power_product {r a b C D x y : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) (hab : 0 ≤ a + b)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hx : |x| ≤ C * r ^ a) (hy : |y| ≤ D * r ^ b) :
    |x * y| ≤ C * D := by
  rw [abs_mul]
  calc
    _ ≤ (C * r ^ a) * (D * r ^ b) := mul_le_mul hx hy (abs_nonneg _) (by positivity [hr.1.le])
    _ = C * D * r ^ (a + b) := by rw [Real.rpow_add hr.1]; ring
    _ ≤ _ := mul_le_of_le_one_right (mul_nonneg hC hD) (Real.rpow_le_one hr.1.le hr.2 hab)

theorem large_power_product {r a b m C D β x y : ℝ} (hr : 1 ≤ r) (hab : a + b ≤ m)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hβ : 0 ≤ β) (hx : |x| ≤ C * (r ^ a * β))
    (hy : |y| ≤ D * r ^ b) :
    |x * y| ≤ C * D * (r ^ m * β) := by
  rw [abs_mul]
  calc
    _ ≤ (C * (r ^ a * β)) * (D * r ^ b) := mul_le_mul hx hy (abs_nonneg _) (by positivity)
    _ = C * D * (r ^ (a + b) * β) := by rw [Real.rpow_add (zero_lt_one.trans_le hr)]; ring
    _ ≤ _ := by gcongr

theorem large_exp_product {r a b m C D d x y : ℝ} (hr : 1 ≤ r) (hab : a + b ≤ m)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hx : |x| ≤ C * (r ^ a * Real.exp (d * r)))
    (hy : |y| ≤ D * (r ^ b * Real.exp (-(d * r)))) :
    |x * y| ≤ C * D * r ^ m := by
  rw [abs_mul]
  calc
    _ ≤ (C * (r ^ a * Real.exp (d * r))) * (D * (r ^ b * Real.exp (-(d * r)))) :=
      mul_le_mul hx hy (abs_nonneg _) (by positivity)
    _ = C * D * r ^ (a + b) := by
      have he : Real.exp (d * r) * Real.exp (-(d * r)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [Real.rpow_add (zero_lt_one.trans_le hr)]
      calc
        _ = C * D * (r ^ a * r ^ b) * (Real.exp (d * r) * Real.exp (-(d * r))) := by ring
        _ = _ := by rw [he, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr hab) (by positivity)

theorem rpow_max_one_le_add_one (a : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (max r 1) ^ a ≤ (2 : ℝ) ^ |a| * (1 + r) ^ a := by
  have hm : 1 ≤ max r 1 := le_max_right _ _
  have hp := zero_lt_one.trans_le hm
  have h₁ : max r 1 ≤ 1 + r := max_le (by linarith) (by linarith)
  have h₂ : 1 + r ≤ 2 * max r 1 := by linarith [le_max_left r 1]
  rcases le_total 0 a with ha | ha
  · exact (Real.rpow_le_rpow hp.le h₁ ha).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg (by positivity) _)
        (Real.one_le_rpow (by norm_num) (abs_nonneg _)))
  · have h := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + r) h₂ ha
    rw [Real.mul_rpow (by norm_num) hp.le] at h
    have h₀ : 0 < (2 : ℝ) ^ a := by positivity
    have h := (le_div_iff₀ h₀).mpr (show (max r 1) ^ a * (2 : ℝ) ^ a ≤ (1 + r) ^ a by linarith)
    rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)), ← abs_of_nonpos ha, mul_comm] at h
    exact h

end GPFilament
