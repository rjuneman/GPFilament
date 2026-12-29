/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.RadialComparison
public import GPFilament.Planar.RadialDerivatives

/-! # Exterior radial estimates with a logarithmic loss -/

@[expose] public section

open Set Filter Asymptotics
open scoped Topology ContDiff

set_option autoImplicit false

noncomputable section

namespace GPFilament

open HighMode

/-- Power weight with the squared logarithm from the zero phase mode. -/
def radialLogWeight (s r : ℝ) : ℝ := r ^ s * (1 + Real.log (1 + r)) ^ 2

theorem radialLogWeight_nonneg (s : ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ radialLogWeight s r := by
  unfold radialLogWeight
  positivity

theorem radialLogWeight_add_one (s : ℝ) {r : ℝ} (hr : 0 < r) :
    radialLogWeight (s + 1) r = radialLogWeight s r * r := by
  rw [radialLogWeight, Real.rpow_add_one hr.ne', radialLogWeight]
  ring

theorem radialLogWeight_mono {s t r : ℝ} (hr : 1 ≤ r) (hst : s ≤ t) : radialLogWeight s r ≤ radialLogWeight t r :=
  mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hr hst) (sq_nonneg _)

theorem abs_radialComm_log_le {b u : ℝ → ℝ} {n : ℕ} {B U s t : ℝ} (hB : 0 ≤ B)
    {r : ℝ} (hr : 1 ≤ r)
    (hb : ∀ i ≤ n, |iteratedDeriv i b r| ≤ B * r ^ (s - i))
    (hu : ∀ i < n, |iteratedDeriv i u r| ≤ U * radialLogWeight (t - i) r) (hU : 0 ≤ U) :
    |radialComm n b u r| ≤ 2 ^ n * B * U * radialLogWeight (s + t - n) r := by
  let l := (1 + Real.log (1 + r)) ^ 2
  have hl : 0 ≤ l := sq_nonneg _
  have h := abs_radialComm_le hB hr hb
    (U := U * l) (t := t) (fun i hi => (hu i hi).trans_eq (by unfold radialLogWeight l; ring)) (mul_nonneg hU hl)
  exact h.trans_eq (by unfold radialLogWeight l; ring)

theorem abs_radial_log_product_le {f g : ℝ → ℝ} {n : ℕ} {A B s t : ℝ} {r : ℝ}
    (hr : 1 ≤ r) (hA : 0 ≤ A) (hB : 0 ≤ B) (hf : ContDiffAt ℝ n f r) (hg : ContDiffAt ℝ n g r)
    (hf' : ∀ i ≤ n, |iteratedDeriv i f r| ≤ B * r ^ (s - i))
    (hg' : ∀ i ≤ n, |iteratedDeriv i g r| ≤ A * radialLogWeight (t - i) r) :
    |iteratedDeriv n (f * g) r| ≤ (1 + 2 ^ n) * B * A * radialLogWeight (s + t - n) r := by
  rw [iteratedDeriv_mul hf hg, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero]
  change |radialComm n f g r + f r * iteratedDeriv n g r| ≤ _
  rw [add_comm]
  have hr₀ := zero_lt_one.trans_le hr
  have h₀ := hf' 0 (Nat.zero_le n)
  simp only [iteratedDeriv_zero, Nat.cast_zero, sub_zero] at h₀
  have hl : |f r * iteratedDeriv n g r| ≤ B * A * radialLogWeight (s + t - n) r := by
    rw [abs_mul]
    refine (mul_le_mul h₀ (hg' n le_rfl) (abs_nonneg _) (mul_nonneg hB (Real.rpow_nonneg hr₀.le s))).trans_eq ?_
    unfold radialLogWeight
    rw [show B * r ^ s * (A * (r ^ (t - n) * (1 + Real.log (1 + r)) ^ 2)) =
      B * A * ((r ^ s * r ^ (t - n)) * (1 + Real.log (1 + r)) ^ 2) by ring, ← Real.rpow_add hr₀,
      show s + (t - n) = s + t - n by ring]
  exact (abs_add_le ..).trans ((add_le_add hl (abs_radialComm_log_le hB hr hf' (fun i hi => hg' i hi.le) hA)).trans_eq (by ring))

theorem radialLogWeight_le_doubled (s : ℝ) {r t : ℝ} (hr : 1 ≤ r) (ht : t ∈ Icc r (2 * r)) :
    radialLogWeight s t ≤ (max 1 ((2 : ℝ) ^ s) * (1 + Real.log 2) ^ 2) * radialLogWeight s r := by
  have hr₀ := zero_lt_one.trans_le hr
  have ht₀ := hr₀.trans_le ht.1
  have hpow : t ^ s ≤ max 1 ((2 : ℝ) ^ s) * r ^ s := by
    by_cases hs : 0 ≤ s
    · have h := Real.rpow_le_rpow ht₀.le ht.2 hs
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr₀.le] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg hr₀.le _))
    · exact (Real.rpow_le_rpow_of_nonpos hr₀ ht.1 (le_of_not_ge hs)).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg hr₀.le _) (le_max_left ..))
  have hlr := Real.log_nonneg (show 1 ≤ 1 + r by linarith)
  have hlt := Real.log_nonneg (show 1 ≤ 1 + t by linarith)
  have hl₂ := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  have hlog : 1 + Real.log (1 + t) ≤ (1 + Real.log 2) * (1 + Real.log (1 + r)) := by
    have h := Real.log_le_log (by positivity : 0 < 1 + t) (show 1 + t ≤ 2 * (1 + r) by linarith [ht.2])
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : 1 + r ≠ 0)] at h
    nlinarith
  unfold radialLogWeight
  exact (mul_le_mul hpow (pow_le_pow_left₀ (by linarith) hlog 2) (sq_nonneg _) (by positivity)).trans_eq (by ring)

/-- On each doubled interval, the phase estimate gains one derivative from the scaled forcing. -/
theorem exists_radial_phase_log_deriv_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : ℝ → ℝ} {A : ℝ}, 0 ≤ A → Smooth u →
      (∀ r, 1 ≤ r → |u r| ≤ A * radialLogWeight s r) →
      (∀ r, 1 ≤ r → |deriv (deriv u) r + radialDrift w r * deriv u r| ≤ A * radialLogWeight (s - 2) r) →
      ∀ r, 1 ≤ r → |deriv u r| ≤ C * A * radialLogWeight (s - 1) r := by
  let D (t : ℝ) : ℝ := max 1 ((2 : ℝ) ^ t) * (1 + Real.log 2) ^ 2
  have hD (t : ℝ) : 0 ≤ D t := by unfold D; positivity
  refine ⟨(4 * D s + 2 * D (s - 2)) / w 1 ^ 2, by positivity, fun {u A} hA hu hU hG r hr => ?_⟩
  have hr₀ := zero_lt_one.trans_le hr
  have hU' t (ht : t ∈ Icc r (r + r)) : |u t| ≤ A * (D s * radialLogWeight s r) :=
    (hU t (hr.trans ht.1)).trans (mul_le_mul_of_nonneg_left
      (radialLogWeight_le_doubled s hr (by simpa only [two_mul] using ht)) hA)
  have hG' t (ht : t ∈ Icc r (r + r)) :
      |deriv (deriv u) t + radialDrift w t * deriv u t| ≤ A * (D (s - 2) * radialLogWeight (s - 2) r) :=
    (hG t (hr.trans ht.1)).trans (mul_le_mul_of_nonneg_left
      (radialLogWeight_le_doubled (s - 2) hr (by simpa only [two_mul] using ht)) hA)
  refine (radial_phase_deriv_le hw hu hr hr₀ le_rfl hU' hG').trans_eq ?_
  have h₁ : radialLogWeight s r = radialLogWeight (s - 1) r * r := by
    simpa only [sub_add_cancel] using radialLogWeight_add_one (s - 1) hr₀
  have h₂ : radialLogWeight (s - 1) r = radialLogWeight (s - 2) r * r := by
    convert radialLogWeight_add_one (s - 2) hr₀ using 2; ring
  rw [h₁, h₂]
  field_simp [hr₀.ne']

/-- The massive comparison improves a bound that is one power too large once the forcing has the target order. -/
theorem exists_radial_massive_log_improvement {w : ℝ → ℝ} (hw : IsVortexProfile w) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : ℝ → ℝ} {A : ℝ}, 0 ≤ A → Smooth u →
      (∀ r, 1 ≤ r → |u r| ≤ A * radialLogWeight (s + 1) r) →
      (∀ r, 1 ≤ r → |radialMassive w u r| ≤ A * radialLogWeight s r) →
      ∀ r, 1 ≤ r → |u r| ≤ C * A * radialLogWeight s r := by
  obtain ⟨R, C, hR, hC, hc⟩ := exists_radial_massive_log_bound hw s (s + 3)
  let B := max 1 (radialLogWeight (s + 1) R)
  have hB : 0 ≤ B := zero_le_one.trans (le_max_left ..)
  refine ⟨max R (C * B), (zero_le_one.trans hR).trans (le_max_left ..), fun {u A} hA hu hU hG r hr => ?_⟩
  have hg : u =O[atTop] fun t => t ^ (s + 3) := by
    refine IsBigO.of_bound (4 * A) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht₀ := zero_lt_one.trans_le ht
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg ht₀.le _)]
    change |u t| ≤ 4 * A * t ^ (s + 3)
    refine (hU t ht).trans ?_
    have hlog : (1 + Real.log (1 + t)) ^ 2 ≤ (2 * t) ^ 2 := by
      have h := Real.log_le_sub_one_of_pos (show 0 < 1 + t by positivity)
      exact pow_le_pow_left₀ (by have := Real.log_nonneg (show 1 ≤ 1 + t by linarith); linarith) (by linarith) 2
    unfold radialLogWeight
    have ht' : t ^ (s + 3) = t ^ (s + 1) * t ^ 2 := by
      rw [show s + 3 = (s + 1) + 2 by ring, Real.rpow_add ht₀, Real.rpow_two]
    rw [ht']
    calc
      _ = (A * t ^ (s + 1)) * (1 + Real.log (1 + t)) ^ 2 := by ring
      _ ≤ (A * t ^ (s + 1)) * (2 * t) ^ 2 := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = _ := by ring
  have hBA : 0 ≤ B * A := by positivity
  have hb : |u R| ≤ B * A := (hU R hR).trans ((mul_le_mul_of_nonneg_left (le_max_right ..) hA).trans_eq (by ring))
  have hG' t (ht : R ≤ t) : |radialMassive w u t| ≤ B * A * radialLogWeight s t :=
    (hG t (hR.trans ht)).trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hA (le_max_left ..))
      (radialLogWeight_nonneg s (zero_le_one.trans (hR.trans ht))))
  rcases le_total R r with h | h
  · exact (hc hu hBA hg hb hG' r h).trans ((show _ = (C * B) * A * radialLogWeight s r by unfold radialLogWeight; ring).trans_le
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) hA)
        (radialLogWeight_nonneg s (zero_le_one.trans hr))))
  · refine (hU r hr).trans ?_
    rw [radialLogWeight_add_one s (zero_lt_one.trans_le hr)]
    calc
      _ = (A * radialLogWeight s r) * r := by ring
      _ ≤ (A * radialLogWeight s r) * max R (C * B) := mul_le_mul_of_nonneg_left (h.trans (le_max_left ..))
        (mul_nonneg hA (radialLogWeight_nonneg s (zero_le_one.trans hr)))
      _ = _ := by ring

end GPFilament
