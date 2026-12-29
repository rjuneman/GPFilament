/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.RadialComparison
import GPFilament.Basic.ProfileInfinity
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Weighted radial derivatives -/

@[expose] public section

open Set Filter Asymptotics
open scoped ContDiff Topology

set_option autoImplicit false

noncomputable section

namespace GPFilament

/-- A radial function and its derivatives have a given power bound on `[1, ∞)`. -/
def HasRadialOrder (n : ℕ) (A s : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ j ≤ n, ∀ r, 1 ≤ r → |iteratedDeriv j f r| ≤ A * r ^ (s - j)

private theorem radialOrder_const_mul {n : ℕ} {A s : ℝ} {f : ℝ → ℝ}
    (hf : HasRadialOrder n A s f) (c : ℝ) : HasRadialOrder n (|c| * A) s (fun r => c * f r) := by
  intro j hj r hr
  rw [iteratedDeriv_const_mul_field, abs_mul]
  exact (mul_le_mul_of_nonneg_left (hf j hj r hr) (abs_nonneg c)).trans_eq (by ring)

private theorem radialOrder_add {n : ℕ} {A B s : ℝ} {f g : ℝ → ℝ}
    (hf : HasRadialOrder n A s f) (hg : HasRadialOrder n B s g)
    (hfc : ContDiffOn ℝ ∞ f (Ioi 0)) (hgc : ContDiffOn ℝ ∞ g (Ioi 0)) :
    HasRadialOrder n (A + B) s (f + g) := by
  intro j hj r hr
  have hn := Ioi_mem_nhds (zero_lt_one.trans_le hr)
  rw [iteratedDeriv_add ((hfc.contDiffAt hn).of_le (by simp)) ((hgc.contDiffAt hn).of_le (by simp))]
  exact ((abs_add_le ..).trans (add_le_add (hf j hj r hr) (hg j hj r hr))).trans_eq (by ring)

private theorem radialOrder_mono_exponent {n : ℕ} {A s t : ℝ} {f : ℝ → ℝ}
    (hf : HasRadialOrder n A s f) (hA : 0 ≤ A) (hst : s ≤ t) : HasRadialOrder n A t f :=
  fun j hj r hr => (hf j hj r hr).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr (sub_le_sub_right hst _)) hA)

private theorem radialOrder_mul {n : ℕ} {A B s t : ℝ} {f g : ℝ → ℝ}
    (hf : HasRadialOrder n A s f) (hg : HasRadialOrder n B t g)
    (hfc : ContDiffOn ℝ ∞ f (Ioi 0)) (hgc : ContDiffOn ℝ ∞ g (Ioi 0))
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    HasRadialOrder n (2 ^ n * A * B) (s + t) (f * g) := by
  intro j hj r hr
  have hr₀ := zero_lt_one.trans_le hr
  have hn := Ioi_mem_nhds hr₀
  rw [iteratedDeriv_mul ((hfc.contDiffAt hn).of_le (by simp)) ((hgc.contDiffAt hn).of_le (by simp))]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  have hterm (i : ℕ) (hi : i ∈ Finset.range (j + 1)) :
      |(j.choose i : ℝ) * iteratedDeriv i f r * iteratedDeriv (j - i) g r| ≤
        (j.choose i : ℝ) * (A * B * r ^ (s + t - j)) := by
    have hij := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hcast : ((j - i : ℕ) : ℝ) = (j : ℝ) - i := Nat.cast_sub hij
    have he : r ^ (s - i) * r ^ (t - (j - i : ℕ)) = r ^ (s + t - j) := by
      rw [← Real.rpow_add hr₀, hcast]
      congr 1
      ring
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (j.choose i : ℝ)), mul_assoc]
    refine mul_le_mul_of_nonneg_left
      ((mul_le_mul (hf i (hij.trans hj) r hr) (hg _ ((Nat.sub_le ..).trans hj) r hr)
        (abs_nonneg _) (mul_nonneg hA (Real.rpow_nonneg hr₀.le _))).trans_eq ?_) (by positivity)
    rw [← he]
    ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj)
    (by positivity : 0 ≤ A * B * r ^ (s + t - j))
  exact h.trans_eq (by ring)

private theorem iteratedDeriv_rpow_const (s : ℝ) (j : ℕ) :
    ∃ B : ℝ, ∀ r > 0, iteratedDeriv j (fun t : ℝ => t ^ s) r = B * r ^ (s - j) := by
  induction j with
  | zero => exact ⟨1, fun _ _ => by simp⟩
  | succ j ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨B * (s - j), fun r hr => ?_⟩
    have he : iteratedDeriv j (fun t : ℝ => t ^ s) =ᶠ[𝓝 r] fun t => B * t ^ (s - j) := by
      filter_upwards [Ioi_mem_nhds hr] with t ht using hB t ht
    rw [iteratedDeriv_succ, he.deriv_eq]
    have h := (((hasDerivAt_id' r).rpow_const (p := s - j) (Or.inl hr.ne')).const_mul B).deriv
    rw [h, show s - (j : ℝ) - 1 = s - (j + 1 : ℕ) by push_cast; ring]
    ring

theorem exists_rpow_radialOrder (n : ℕ) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ HasRadialOrder n C s (fun r => r ^ s) := by
  choose B hB using fun j : Fin (n + 1) => iteratedDeriv_rpow_const s (j : ℕ)
  let C := ∑ i, |B i|
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨C, hC, fun j hj r hr => ?_⟩
  let i : Fin (n + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  have hr₀ := zero_lt_one.trans_le hr
  rw [hB i r hr₀, abs_mul, abs_of_nonneg (Real.rpow_nonneg hr₀.le _)]
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ => abs_nonneg (B j)) (Finset.mem_univ i)) (Real.rpow_nonneg hr₀.le _)

private theorem exists_profile_radialOrder {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ HasRadialOrder n C 0 w := by
  have h (j : Fin (n + 1)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r, 1 ≤ r →
      |iteratedDeriv (j : ℕ) w r| ≤ C * r ^ (-(j : ℝ)) := by
    by_cases hj : (j : ℕ) = 0
    · refine ⟨1, zero_le_one, fun r hr => ?_⟩
      simp only [hj, iteratedDeriv_zero, Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one,
        abs_of_pos (hw.pos (zero_lt_one.trans_le hr))]
      exact (hw.lt_one (zero_lt_one.trans_le hr)).le
    · obtain ⟨C, hC⟩ := hw.exists_iteratedDeriv_bound (Nat.one_le_iff_ne_zero.mpr hj)
      refine ⟨max C 0, le_max_right .., fun r hr => (hC r hr).trans ?_⟩
      have hr₀ := zero_lt_one.trans_le hr
      rw [div_eq_mul_inv, ← Real.rpow_natCast, ← Real.rpow_neg hr₀.le]
      exact mul_le_mul (le_max_left ..) (Real.rpow_le_rpow_of_exponent_le hr (by push_cast; linarith))
        (Real.rpow_nonneg hr₀.le _) (le_max_right ..)
  choose C hC hbound using h
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => hC i, fun j hj r hr => ?_⟩
  let i : Fin (n + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  rw [zero_sub]
  exact (hbound i r hr).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i)) (Real.rpow_nonneg (zero_lt_one.trans_le hr).le _))

private theorem exists_profile_inv_radialOrder {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ HasRadialOrder n C 0 (fun r => (w r)⁻¹) := by
  let f := fun r => (w r)⁻¹
  let c := w 1
  have hc : 0 < c := hw.pos one_pos
  have hl r (hr : 1 ≤ r) : c ≤ w r :=
    hw.toGL.strictMonoOn.monotoneOn (by norm_num : (1 : ℝ) ∈ Ici 0) (zero_le_one.trans hr) hr
  have hf : ContDiffOn ℝ ∞ f (Ioi 0) := hw.contDiffOn_infty.inv fun r hr => (hw.pos hr).ne'
  induction n with
  | zero =>
    refine ⟨c⁻¹, inv_nonneg.mpr hc.le, fun j hj r hr => ?_⟩
    rw [Nat.le_zero.mp hj, iteratedDeriv_zero]
    simp only [abs_inv, abs_of_pos (hw.pos (zero_lt_one.trans_le hr)), Nat.cast_zero, sub_zero, Real.rpow_zero, mul_one]
    exact inv_anti₀ hc (hl r hr)
  | succ n ih =>
    obtain ⟨D, hD, hD'⟩ := ih
    obtain ⟨B, hB, hB'⟩ := exists_profile_radialOrder hw (n + 1)
    let M := (2 : ℝ) ^ (n + 1) * B * D / c
    refine ⟨max D M, hD.trans (le_max_left ..), fun j hj r hr => ?_⟩
    have hr₀ := zero_lt_one.trans_le hr
    by_cases hj' : j ≤ n
    · exact (hD' j hj' r hr).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg hr₀.le _))
    have hjn : j = n + 1 := by omega
    subst j
    have hn := Ioi_mem_nhds hr₀
    have he : (w * f) =ᶠ[𝓝 r] (fun _ => (1 : ℝ)) := by
      filter_upwards [hn] with t ht using mul_inv_cancel₀ (hw.pos ht).ne'
    have hsum : ∑ i ∈ Finset.range (n + 1 + 1), ((n + 1).choose i : ℝ) *
        iteratedDeriv i w r * iteratedDeriv (n + 1 - i) f r = 0 := by
      rw [← iteratedDeriv_mul ((hw.contDiffOn_infty.contDiffAt hn).of_le (by simp))
        ((hf.contDiffAt hn).of_le (by simp)), he.iteratedDeriv_eq]
      rw [iteratedDeriv_const, ite_eq_right (Nat.succ_ne_zero n)]
    rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero] at hsum
    let T := ∑ i ∈ Finset.range (n + 1), ((n + 1).choose (i + 1) : ℝ) *
      iteratedDeriv (i + 1) w r * iteratedDeriv (n + 1 - (i + 1)) f r
    have heq : w r * iteratedDeriv (n + 1) f r = -T := by linarith
    have hT : |T| ≤ (2 : ℝ) ^ (n + 1) * (B * D * r ^ (-(n + 1 : ℝ))) := by
      unfold T
      refine (Finset.abs_sum_le_sum_abs ..).trans ?_
      calc
        _ ≤ ∑ i ∈ Finset.range (n + 1), ((n + 1).choose (i + 1) : ℝ) *
            (B * D * r ^ (-(n + 1 : ℝ))) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((n + 1).choose (i + 1) : ℝ)), mul_assoc]
          refine mul_le_mul_of_nonneg_left
            ((mul_le_mul (hB' (i + 1) (by omega) r hr) (hD' (n + 1 - (i + 1)) (by omega) r hr)
              (abs_nonneg _) (by positivity)).trans_eq ?_) (by positivity)
          rw [mul_mul_mul_comm B, ← Real.rpow_add hr₀, Nat.cast_sub (show i + 1 ≤ n + 1 by omega)]
          push_cast
          congr 2
          ring
        _ ≤ _ := by
          rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have he : ∑ i ∈ Finset.range (n + 1 + 1), ((n + 1).choose i : ℝ) = (2 : ℝ) ^ (n + 1) := by
            rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
          rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one] at he
          linarith
    have habs := congrArg abs heq
    rw [abs_mul, abs_of_pos (hw.pos hr₀), abs_neg] at habs
    have hgoal : |iteratedDeriv (n + 1) f r| ≤ M * r ^ (0 - ((n + 1 : ℕ) : ℝ)) := by
      have h := (mul_le_mul_of_nonneg_right (hl r hr) (abs_nonneg (iteratedDeriv (n + 1) f r))).trans
        (habs.trans_le hT)
      unfold M
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      push_cast
      rw [zero_sub]
      nlinarith
    exact hgoal.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg hr₀.le _))

/-- The drift and mass coefficients have radial derivative bounds of orders (-1) and (0). -/
theorem exists_radial_coefficient_bounds {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    ∃ (B M : ℝ), 0 ≤ B ∧ 0 ≤ M ∧ HasRadialOrder n B (-1) (radialDrift w) ∧
      HasRadialOrder n M 0 (fun r => 2 * w r ^ 2) := by
  obtain ⟨Bw, hBw, hwB⟩ := exists_profile_radialOrder hw (n + 1)
  obtain ⟨Bi, hBi, hwI⟩ := exists_profile_inv_radialOrder hw n
  obtain ⟨C, hC, hrpow⟩ := exists_rpow_radialOrder n (-1)
  have hi : HasRadialOrder n C (-1) (fun r : ℝ => r⁻¹) := by simpa [Real.rpow_neg_one] using hrpow
  have hwi : ContDiffOn ℝ ∞ (fun r => (w r)⁻¹) (Ioi 0) := hw.contDiffOn_infty.inv fun _ hr => (hw.pos hr).ne'
  have hri : ContDiffOn ℝ ∞ (fun r : ℝ => r⁻¹) (Ioi 0) := contDiffOn_id.inv fun _ hr => (mem_Ioi.mp hr).ne'
  have hwc : ContDiffOn ℝ ∞ (deriv w) (Ioi 0) := hw.contDiffOn_infty.deriv_of_isOpen isOpen_Ioi (by simp)
  have hwd : HasRadialOrder n Bw (-1) (deriv w) := by
    intro j hj r hr
    have h := hwB (j + 1) (Nat.succ_le_succ hj) r hr
    rw [iteratedDeriv_succ', show (0 : ℝ) - (j + 1 : ℕ) = -1 - j by push_cast; ring] at h
    exact h
  have hm := radialOrder_mul
      (fun j hj => hwB j (hj.trans (Nat.le_succ n))) (fun j hj => hwB j (hj.trans (Nat.le_succ n)))
      hw.contDiffOn_infty hw.contDiffOn_infty hBw hBw
  have hB := radialOrder_mul hwd hwI hwc hwi hBw hBi
  refine ⟨C + 2 * (2 ^ n * Bw * Bi), 2 * (2 ^ n * Bw * Bw), by positivity, by positivity, ?_, ?_⟩
  · have hh : HasRadialOrder n (2 * (2 ^ n * Bw * Bi)) (-1)
        (fun r => 2 * (deriv w r * (w r)⁻¹)) := by
      simpa only [add_zero, abs_two, Pi.mul_apply] using radialOrder_const_mul hB 2
    have h := radialOrder_add hi hh hri ((ContDiffOn.const_smul (2 : ℝ) (hwc.mul hwi)))
    have he : ((fun r : ℝ => r⁻¹) + fun r => 2 * (deriv w r * (w r)⁻¹)) = radialDrift w := by
      funext r
      simp [radialDrift, div_eq_mul_inv]
    exact he ▸ h
  · simpa [Pi.mul_def, pow_two] using radialOrder_const_mul hm 2

/-- The lower-order terms when taking radial derivatives of a product. -/
def radialComm (n : ℕ) (b u : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, (n.choose (i + 1) : ℝ) *
    iteratedDeriv (i + 1) b r * iteratedDeriv (n - (i + 1)) u r

theorem abs_radialComm_le {b u : ℝ → ℝ} {n : ℕ} {B U s t : ℝ} (hB : 0 ≤ B)
    {r : ℝ} (hr : 1 ≤ r)
    (hb : ∀ i ≤ n, |iteratedDeriv i b r| ≤ B * r ^ (s - i))
    (hu : ∀ i < n, |iteratedDeriv i u r| ≤ U * r ^ (t - i))
    (hU : 0 ≤ U) : |radialComm n b u r| ≤ 2 ^ n * B * U * r ^ (s + t - n) := by
  have hr₀ := zero_lt_one.trans_le hr
  unfold radialComm
  calc
    _ ≤ ∑ i ∈ Finset.range n, |(n.choose (i + 1) : ℝ) *
        iteratedDeriv (i + 1) b r * iteratedDeriv (n - (i + 1)) u r| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ i ∈ Finset.range n, (n.choose (i + 1) : ℝ) * (B * U * r ^ (s + t - n)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n.choose (i + 1) : ℝ)), mul_assoc]
      refine mul_le_mul_of_nonneg_left
        ((mul_le_mul (hb (i + 1) (by omega)) (hu _ (by omega)) (abs_nonneg _)
          (mul_nonneg hB (Real.rpow_nonneg hr₀.le _))).trans_eq ?_) (by positivity)
      rw [mul_mul_mul_comm B, ← Real.rpow_add hr₀, Nat.cast_sub (show i + 1 ≤ n by omega)]
      congr 2
      push_cast
      ring
    _ ≤ _ := by
      rw [← Finset.sum_mul, mul_assoc (2 ^ n) B U, mul_assoc (2 ^ n)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have he : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) = (2 : ℝ) ^ n := by
        rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one] at he
      linarith

private theorem radialScalar_iteratedDeriv {w u f mass : ℝ → ℝ} (hw : IsVortexProfile w)
    (hu : ContDiffOn ℝ ∞ u (Ioi 0)) (hmass : ContDiffOn ℝ ∞ mass (Ioi 0))
    (he : ∀ r > 0, deriv (deriv u) r + radialDrift w r * deriv u r - mass r * u r = f r)
    (n : ℕ) {r : ℝ} (hr : 0 < r) :
    deriv (deriv (iteratedDeriv n u)) r + radialDrift w r * deriv (iteratedDeriv n u) r - mass r * iteratedDeriv n u r =
      iteratedDeriv n f r - radialComm n (radialDrift w) (deriv u) r +
        radialComm n mass u r := by
  have hnb := Ioi_mem_nhds hr
  have hb : ContDiffOn ℝ ∞ (radialDrift w) (Ioi 0) := by
    unfold radialDrift
    exact (contDiffOn_id.inv (fun _ x => (mem_Ioi.mp x).ne')).add
      (ContDiffOn.const_smul (2 : ℝ) hw.toGL.contDiffOn_logDeriv)
  have hud := hu.deriv_of_isOpen (m := ∞) isOpen_Ioi (by simp)
  have hudd := hud.deriv_of_isOpen (m := ∞) isOpen_Ioi (by simp)
  let g := (deriv (deriv u) + radialDrift w * deriv u) - mass * u
  have he' : g =ᶠ[𝓝 r] f := by
    filter_upwards [hnb] with t ht using he t ht
  have hh := he'.iteratedDeriv_eq (n := n)
  change iteratedDeriv n ((deriv (deriv u) + radialDrift w * deriv u) - mass * u) r = _ at hh
  rw [iteratedDeriv_sub (f := deriv (deriv u) + radialDrift w * deriv u)
    (g := mass * u) ((ContDiffOn.add hudd (hb.mul hud)).contDiffAt hnb |>.of_le (by simp))
    ((hmass.mul hu).contDiffAt hnb |>.of_le (by simp)),
    iteratedDeriv_add (f := deriv (deriv u)) (g := radialDrift w * deriv u)
      ((hudd.contDiffAt hnb).of_le (by simp)) ((hb.mul hud).contDiffAt hnb |>.of_le (by simp)),
    iteratedDeriv_mul ((hb.contDiffAt hnb).of_le (by simp)) ((hud.contDiffAt hnb).of_le (by simp)),
    iteratedDeriv_mul ((hmass.contDiffAt hnb).of_le (by simp)) ((hu.contDiffAt hnb).of_le (by simp)),
    Finset.sum_range_succ', Finset.sum_range_succ'] at hh
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero] at hh
  have hd₁ : iteratedDeriv n (deriv u) r = deriv (iteratedDeriv n u) r := by
    rw [← iteratedDeriv_succ', iteratedDeriv_succ]
  have hd₂ : iteratedDeriv n (deriv (deriv u)) r = deriv (deriv (iteratedDeriv n u)) r := by
    rw [← iteratedDeriv_succ', ← iteratedDeriv_succ', iteratedDeriv_succ, iteratedDeriv_succ]
  rw [hd₂, hd₁] at hh
  unfold radialComm
  linarith

theorem radialMassive_iteratedDeriv {w u f : ℝ → ℝ} (hw : IsVortexProfile w)
    (hu : ContDiffOn ℝ ∞ u (Ioi 0))
    (he : ∀ r > 0, radialMassive w u r = f r) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    radialMassive w (iteratedDeriv n u) r =
      iteratedDeriv n f r - radialComm n (radialDrift w) (deriv u) r +
        radialComm n (fun t => 2 * w t ^ 2) u r :=
  radialScalar_iteratedDeriv hw hu (ContDiffOn.mul contDiffOn_const (hw.contDiffOn_infty.pow 2)) he n hr

theorem radialPhase_iteratedDeriv {w u f : ℝ → ℝ} (hw : IsVortexProfile w) (hu : ContDiffOn ℝ ∞ u (Ioi 0))
    (he : ∀ r > 0, deriv (deriv u) r + radialDrift w r * deriv u r = f r) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    deriv (deriv (iteratedDeriv n u)) r + radialDrift w r * deriv (iteratedDeriv n u) r =
      iteratedDeriv n f r - radialComm n (radialDrift w) (deriv u) r := by
  have h₀ : radialComm n (0 : ℝ → ℝ) u r = 0 := by
    unfold radialComm
    simp [show (0 : ℝ → ℝ) = fun _ => 0 by rfl]
  simpa only [Pi.zero_apply, zero_mul, sub_zero, h₀, add_zero] using radialScalar_iteratedDeriv hw hu
    (mass := 0) contDiffOn_const (fun t ht => by simpa only [Pi.zero_apply, zero_mul, sub_zero] using he t ht) n hr

private theorem rpow_le_unit_interval {r t : ℝ} (hr : 1 ≤ r) (ht : t ∈ Icc r (r + 1)) (s : ℝ) :
    t ^ s ≤ max 1 (2 ^ s) * r ^ s := by
  have hr₀ := zero_lt_one.trans_le hr
  by_cases hs : 0 ≤ s
  · have h := Real.rpow_le_rpow (hr₀.le.trans ht.1) (show t ≤ 2 * r by linarith [ht.2]) hs
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr₀.le] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg hr₀.le _))
  · exact (Real.rpow_le_rpow_of_nonpos hr₀ ht.1 (le_of_not_ge hs)).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg hr₀.le _) (le_max_left ..))

/-- Every radial derivative gains one power of radius in the massive equation. -/
theorem exists_radial_derivative_orders {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) (q : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u f : ℝ → ℝ} {A : ℝ}, 0 ≤ A →
      ContDiffOn ℝ ∞ u (Ioi 0) → ContDiffOn ℝ ∞ f (Ioi 0) →
      (∀ r > 0, radialMassive w u r = f r) → HasRadialOrder 0 A q u → HasRadialOrder n A q f →
      HasRadialOrder n (C * A) q u := by
  induction n with
  | zero =>
    exact ⟨1, zero_le_one, fun {_ _ _} _ _ _ _ hu _ => by simpa only [one_mul] using hu⟩
  | succ n ih =>
    obtain ⟨D, hD, hrec⟩ := ih
    obtain ⟨B, M, hB, hM, hb, hm⟩ := exists_radial_coefficient_bounds hw (n + 1)
    let s : ℝ := q - n
    let E := 1 + (2 : ℝ) ^ n * B * D + 2 ^ n * M * D
    let F := (8 * D + 2 * E) * max 1 (2 ^ s) / w 1 ^ 2
    let G := 1 + (2 : ℝ) ^ (n + 1) * B * max D F + 2 ^ (n + 1) * M * D
    have hE : 0 ≤ E := by unfold E; positivity
    have hF : 0 ≤ F := by unfold F; positivity
    have hG : 0 ≤ G := by unfold G; positivity
    obtain ⟨R, K, hR, hK, hcomparison⟩ := exists_radial_massive_bound hw (s - 1) s
    let J := max (F * R ^ s) G
    let C := max D (max (K * J) (F * R))
    have hJ : 0 ≤ J := hG.trans (le_max_right ..)
    have hC : 0 ≤ C := hD.trans (le_max_left ..)
    refine ⟨C, hC, fun {u f A} hA hu hf he hu₀ hforcing => ?_⟩
    have hprev := hrec hA hu hf he hu₀ (fun j hj => hforcing j (hj.trans (Nat.le_succ _)))
    have hdn (j : ℕ) : ContDiffOn ℝ ∞ (iteratedDeriv j u) (Ioi 0) := by
      induction j with
      | zero => simpa only [iteratedDeriv_zero] using hu
      | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv_of_isOpen isOpen_Ioi (by simp)
    have hdpre i (hi : i < n) r (hr : 1 ≤ r) :
        |iteratedDeriv i (deriv u) r| ≤ D * A * r ^ (q - i) := by
      rw [← iteratedDeriv_succ']
      exact (hprev (i + 1) hi r hr).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hr (by push_cast; linarith)) (mul_nonneg hD hA))
    have hBn r (hr : 1 ≤ r) : |radialMassive w (iteratedDeriv n u) r| ≤ E * A * r ^ s := by
      rw [radialMassive_iteratedDeriv hw hu he n (zero_lt_one.trans_le hr)]
      have hb' := abs_radialComm_le hB hr (fun i hi => hb i (hi.trans (Nat.le_succ _)) r hr)
        (fun i hi => hdpre i hi r hr) (mul_nonneg hD hA)
      have hm' := abs_radialComm_le hM hr (fun i hi => hm i (hi.trans (Nat.le_succ _)) r hr)
        (fun i hi => hprev i hi.le r hr) (mul_nonneg hD hA)
      have hbb : r ^ (-1 + q - n) ≤ r ^ s := Real.rpow_le_rpow_of_exponent_le hr (by unfold s; linarith)
      have hb'' := hb'.trans (mul_le_mul_of_nonneg_left hbb (by positivity))
      have h' := (abs_add_le (iteratedDeriv n f r - radialComm n (radialDrift w) (deriv u) r)
        (radialComm n (fun t => 2 * w t ^ 2) u r)).trans
        (add_le_add ((abs_sub ..).trans (add_le_add (hforcing n (Nat.le_succ _) r hr) hb'')) hm')
      rw [zero_add] at h'
      change |iteratedDeriv n f r - radialComm n (radialDrift w) (deriv u) r +
          radialComm n (fun t => 2 * w t ^ 2) u r| ≤ _ at h'
      exact h'.trans_eq (by unfold E s; ring)
    have hcrude r (hr : 1 ≤ r) : |iteratedDeriv (n + 1) u r| ≤ F * A * r ^ s := by
      let T := max 1 ((2 : ℝ) ^ s)
      have hT : 0 ≤ T := zero_le_one.trans (le_max_left ..)
      rw [iteratedDeriv_succ]
      have h := radial_deriv_le hw ((hdn n).of_le (by simp)) hr
        (U := D * A * (T * r ^ s)) (G := E * A * (T * r ^ s))
        (fun t ht => (hprev n le_rfl t (hr.trans ht.1)).trans
          (mul_le_mul_of_nonneg_left (rpow_le_unit_interval hr ht s) (mul_nonneg hD hA)))
        (fun t ht => (hBn t (hr.trans ht.1)).trans
          (mul_le_mul_of_nonneg_left (rpow_le_unit_interval hr ht s) (mul_nonneg hE hA)))
      exact h.trans_eq (by unfold F T; ring)
    have hBg r (hr : 1 ≤ r) : |radialMassive w (iteratedDeriv (n + 1) u) r| ≤ G * A * r ^ (s - 1) := by
      rw [radialMassive_iteratedDeriv hw hu he (n + 1) (zero_lt_one.trans_le hr)]
      have hdu i (hi : i < n + 1) : |iteratedDeriv i (deriv u) r| ≤ max D F * A * r ^ (q - i) := by
        by_cases hin : i < n
        · exact (hdpre i hin r hr).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..) hA)
              (Real.rpow_nonneg (zero_lt_one.trans_le hr).le _))
        · have hieq : i = n := by omega
          subst i
          rw [← iteratedDeriv_succ']
          exact (hcrude r hr).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) hA)
              (Real.rpow_nonneg (zero_lt_one.trans_le hr).le _))
      have hb' := abs_radialComm_le hB hr (fun i hi => hb i hi r hr) hdu
        (mul_nonneg (hD.trans (le_max_left ..)) hA)
      have hm' := abs_radialComm_le hM hr (fun i hi => hm i hi r hr)
        (fun i hi => hprev i (Nat.lt_succ_iff.mp hi) r hr) (mul_nonneg hD hA)
      have hbb : r ^ (-1 + q - (n + 1 : ℕ)) ≤ r ^ (s - 1) :=
        Real.rpow_le_rpow_of_exponent_le hr (by unfold s; push_cast; linarith)
      have hb'' := hb'.trans (mul_le_mul_of_nonneg_left hbb (by positivity))
      have h' := (abs_add_le (iteratedDeriv (n + 1) f r - radialComm (n + 1) (radialDrift w) (deriv u) r)
        (radialComm (n + 1) (fun t => 2 * w t ^ 2) u r)).trans
        (add_le_add ((abs_sub ..).trans (add_le_add (hforcing (n + 1) le_rfl r hr) hb'')) hm')
      rw [zero_add, show q - (n + 1 : ℕ) = s - 1 by unfold s; push_cast; ring] at h'
      exact h'.trans_eq (by unfold G; ring)
    have hgrowth : iteratedDeriv (n + 1) u =O[atTop] fun r => r ^ s := by
      refine IsBigO.of_bound (F * A) ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hr) _)]
      exact hcrude r hr
    have htail := hcomparison ((hdn (n + 1)).of_le (by simp)) (mul_nonneg hJ hA) hgrowth
      ((hcrude R hR).trans (by
        have h := mul_le_mul_of_nonneg_right (le_max_left (F * R ^ s) G) hA
        linarith)) (fun r hr => (hBg r (hR.trans hr)).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right ..) hA) (Real.rpow_nonneg (zero_le_one.trans (hR.trans hr)) _)))
    intro j hj r hr
    by_cases hjn : j ≤ n
    · exact (hprev j hjn r hr).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left ..) hA) (Real.rpow_nonneg (zero_le_one.trans hr) _))
    have heq : j = n + 1 := by omega
    subst j
    rw [show q - (n + 1 : ℕ) = s - 1 by unfold s; push_cast; ring]
    rcases le_total R r with hrR | hrR
    · exact (htail r hrR).trans (by
        have h := mul_le_mul_of_nonneg_right (le_max_left (K * J) (F * R)) hA
        have h' := mul_le_mul_of_nonneg_right (h.trans
          (mul_le_mul_of_nonneg_right (le_max_right D _) hA)) (Real.rpow_nonneg (zero_le_one.trans hr) (s - 1))
        linarith)
    · refine (hcrude r hr).trans ?_
      have hr₀ := zero_lt_one.trans_le hr
      rw [show r ^ s = r ^ (s - 1) * r by rw [← Real.rpow_add_one hr₀.ne']; congr 1; ring]
      have h := mul_le_mul_of_nonneg_left hrR (show 0 ≤ F * A * r ^ (s - 1) by positivity)
      have h' : (F * R * A) * r ^ (s - 1) ≤ C * A * r ^ (s - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          ((le_max_right (K * J) (F * R)).trans (le_max_right D _)) hA) (Real.rpow_nonneg hr₀.le _)
      linarith

end GPFilament
