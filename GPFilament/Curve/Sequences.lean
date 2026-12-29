/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Weighted Fourier coefficient sequences -/

@[expose] public section

open Set Filter
open scoped Topology ContDiff InnerProductSpace

noncomputable section

namespace GPFilament

variable {F : Type*} [NormedAddCommGroup F]

/-- The symbol of `(1 - ∂_θ²)^{1/2}` on the unit circle. -/
def freqWeight (n : ℤ) : ℝ := √(1 + (2 * Real.pi * n) ^ 2)

/-- The Sobolev norm of a sequence of Fourier coefficients. -/
def seqNorm (s : ℝ) (a : ℤ → F) : ℝ := √(∑' n, (freqWeight n ^ s * ‖a n‖) ^ 2)

/-- Sequences that decrease faster than every power. -/
def IsRapid {G : Type*} [NormedAddCommGroup G] (a : ℤ → G) : Prop := ∀ s : ℝ, Summable fun n ↦ freqWeight n ^ s * ‖a n‖

theorem one_le_freqWeight (n : ℤ) : 1 ≤ freqWeight n := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem freqWeight_pos (n : ℤ) : 0 < freqWeight n := zero_lt_one.trans_le (one_le_freqWeight n)

theorem freqWeight_sq (n : ℤ) : freqWeight n ^ 2 = 1 + (2 * Real.pi * n) ^ 2 := Real.sq_sqrt (by positivity)

@[simp] theorem freqWeight_neg (n : ℤ) : freqWeight (-n) = freqWeight n := by
  unfold freqWeight
  push_cast
  ring_nf

theorem abs_symbol_le_freqWeight (n : ℤ) : |2 * Real.pi * (n : ℝ)| ≤ freqWeight n := by
  apply (sq_le_sq₀ (abs_nonneg _) (freqWeight_pos n).le).1
  rw [sq_abs, freqWeight_sq]
  linarith

theorem abs_int_le_freqWeight (n : ℤ) : |(n : ℝ)| ≤ freqWeight n := by
  have hp := Real.pi_gt_three
  calc
    |(n : ℝ)| ≤ |2 * Real.pi| * |(n : ℝ)| := le_mul_of_one_le_left (abs_nonneg _) (by
      rw [abs_of_pos (by positivity)]; linarith)
    _ = _ := (abs_mul _ _).symm
    _ ≤ _ := abs_symbol_le_freqWeight n

private def weightVector (n : ℤ) : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 2 * Real.pi * n)

private theorem norm_weightVector (n : ℤ) : ‖weightVector n‖ = freqWeight n := by
  rw [WithLp.prod_norm_eq_of_L2]
  simp only [weightVector, freqWeight, WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, abs_one, one_pow, sq_abs]

theorem freqWeight_dist (n k : ℤ) :
    |freqWeight n - freqWeight k| ≤ |2 * Real.pi * ((n - k : ℤ) : ℝ)| := by
  rw [← norm_weightVector, ← norm_weightVector]
  refine abs_norm_sub_norm_le _ _ |>.trans_eq ?_
  rw [WithLp.prod_norm_eq_of_L2]
  change √(‖(1 : ℝ) - 1‖ ^ 2 + ‖2 * Real.pi * (n : ℝ) - 2 * Real.pi * (k : ℝ)‖ ^ 2) = _
  rw [sub_self, norm_zero, zero_pow (by decide), zero_add, Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs, ← mul_sub, Int.cast_sub]

theorem freqWeight_add_le (j k : ℤ) : freqWeight (j + k) ≤ freqWeight j + freqWeight k := by
  have h := (le_abs_self (freqWeight (j + k) - freqWeight k)).trans (freqWeight_dist (j + k) k)
  rw [add_sub_cancel_right] at h
  linarith [abs_symbol_le_freqWeight j]

theorem freqWeight_log_nonneg (n : ℤ) : 0 ≤ Real.log (freqWeight n) := Real.log_nonneg (one_le_freqWeight n)

theorem freqWeight_log_le (n : ℤ) : Real.log (freqWeight n) ≤ freqWeight n := (Real.log_le_sub_one_of_pos (freqWeight_pos n)).trans (by linarith)

theorem freqWeight_log_dist (n k : ℤ) :
    |Real.log (freqWeight n) - Real.log (freqWeight k)| ≤ freqWeight (n - k) := by
  suffices h : ∀ a b : ℝ, 1 ≤ b → b ≤ a → Real.log a - Real.log b ≤ a - b by
    refine le_trans ?_ ((freqWeight_dist n k).trans (abs_symbol_le_freqWeight (n - k)))
    rcases le_total (freqWeight n) (freqWeight k) with hn | hk
    · have hlog := Real.log_le_log (freqWeight_pos n) hn
      rw [abs_of_nonpos (sub_nonpos.mpr hn), abs_of_nonpos (sub_nonpos.mpr hlog), neg_sub, neg_sub]
      exact h _ _ (one_le_freqWeight n) hn
    · have hlog := Real.log_le_log (freqWeight_pos k) hk
      rw [abs_of_nonneg (sub_nonneg.mpr hk), abs_of_nonneg (sub_nonneg.mpr hlog)]
      exact h _ _ (one_le_freqWeight k) hk
  intro a b hb hba
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have ha : 0 < a := hb'.trans_le hba
  rw [← Real.log_div ha.ne' hb'.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos ha hb')).trans ?_
  rw [div_sub_one hb'.ne']
  exact div_le_self (sub_nonneg.mpr hba) hb

/-- A power difference estimate with one weight at the difference frequency. -/
theorem freqWeight_rpow_dist {m : ℕ} {q : ℝ} (hq : 1 ≤ q) (hq' : q ≤ (m : ℝ) + 1) (n k : ℤ) :
    |freqWeight n ^ q - freqWeight k ^ q| ≤ ((m : ℝ) + 1) * 2 ^ m * freqWeight (n - k) *
        (freqWeight k ^ (q - 1) + freqWeight (n - k) ^ (q - 1)) := by
  let a := freqWeight n
  let b := freqWeight k
  let j := freqWeight (n - k)
  have ha : 1 ≤ a := one_le_freqWeight n
  have hb : 1 ≤ b := one_le_freqWeight k
  have hj : 1 ≤ j := one_le_freqWeight (n - k)
  have hd : |a - b| ≤ j := (freqWeight_dist n k).trans (abs_symbol_le_freqWeight _)
  have hmax : max a b ≤ 2 * max b j := by
    have hh := (le_abs_self (a - b)).trans hd
    exact max_le (by linarith [le_max_left b j, le_max_right b j])
      (by linarith [le_max_left b j, le_max_right b j])
  have hbase : 0 < max b j := zero_lt_one.trans_le (hb.trans (le_max_left _ _))
  have hs : max a b ^ (q - 1) ≤ 2 ^ m * (b ^ (q - 1) + j ^ (q - 1)) := calc
    _ ≤ (2 * max b j) ^ (q - 1) := Real.rpow_le_rpow (by positivity : 0 ≤ max a b) hmax (by linarith)
    _ = (2 : ℝ) ^ (q - 1) * (max b j) ^ (q - 1) := Real.mul_rpow (by norm_num) hbase.le
    _ ≤ _ := by
      have hh : (2 : ℝ) ^ (q - 1) ≤ 2 ^ m := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      gcongr
      rcases le_total b j with h | h
      · rw [max_eq_right h]; exact le_add_of_nonneg_left (Real.rpow_nonneg (by positivity) _)
      · rw [max_eq_left h]; exact le_add_of_nonneg_right (Real.rpow_nonneg (by positivity) _)
  have hpow (x y : ℝ) (hx : 1 ≤ x) (hxy : x ≤ y) :
      y ^ q - x ^ q ≤ q * y ^ (q - 1) * (y - x) := by
    have hx' : 0 < x := zero_lt_one.trans_le hx
    by_cases h : x = y
    · simp [h]
    obtain ⟨z, hz, he⟩ := exists_deriv_eq_slope (f := fun z : ℝ ↦ z ^ q) (lt_of_le_of_ne hxy h)
      ((Real.continuous_rpow_const (by linarith : 0 ≤ q)).continuousOn)
      (fun z hz ↦ (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (hx'.trans hz.1))) (p := q)).differentiableAt.differentiableWithinAt)
    have hz' : 0 < z := hx'.trans hz.1
    rw [(Real.hasDerivAt_rpow_const (Or.inl hz'.ne') (p := q)).deriv] at he
    rw [← div_le_iff₀ (sub_pos.mpr (lt_of_le_of_ne hxy h)), ← he]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hz'.le hz.2.le (by linarith)) (by linarith)
  have hdiff : |a ^ q - b ^ q| ≤ q * max a b ^ (q - 1) * |a - b| := by
    rcases le_total a b with hab | hba
    · have h' := Real.rpow_le_rpow (show 0 ≤ a by linarith) hab (show 0 ≤ q by linarith)
      rw [abs_of_nonpos (sub_nonpos.mpr h'), abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, neg_sub, max_eq_right hab]
      exact hpow a b ha hab
    · have h' := Real.rpow_le_rpow (show 0 ≤ b by linarith) hba (show 0 ≤ q by linarith)
      rw [abs_of_nonneg (sub_nonneg.mpr h'), abs_of_nonneg (sub_nonneg.mpr hba), max_eq_left hba]
      exact hpow b a hb hba
  refine hdiff.trans ?_
  calc
    _ ≤ ((m : ℝ) + 1) * (2 ^ m * (b ^ (q - 1) + j ^ (q - 1))) * j := by gcongr
    _ = _ := by ring

/-- The ℓ² summability condition associated to a weight. -/
def SeqSquare (s : ℝ) (a : ℤ → F) : Prop := Summable fun n ↦ (freqWeight n ^ s * ‖a n‖) ^ 2

theorem IsRapid.square {a : ℤ → F} (h : IsRapid a) (s : ℝ) : SeqSquare s a := by
  have hs := h s
  have hn (n : ℤ) : 0 ≤ freqWeight n ^ s * ‖a n‖ := mul_nonneg (Real.rpow_nonneg (freqWeight_pos n).le _) (norm_nonneg _)
  exact (hs.mul_left _).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun n ↦ by
    rw [sq, mul_comm (∑' n : ℤ, freqWeight n ^ s * ‖a n‖)]
    exact mul_le_mul_of_nonneg_left (hs.le_tsum n (fun i _ ↦ hn i)) (hn n)

theorem SeqSquare.norm_sq {s : ℝ} {a : ℤ → F} (_h : SeqSquare s a) :
    seqNorm s a ^ 2 = ∑' n, (freqWeight n ^ s * ‖a n‖) ^ 2 :=
  Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)

theorem seqNorm_nonneg (s : ℝ) (a : ℤ → F) : 0 ≤ seqNorm s a := Real.sqrt_nonneg _

theorem SeqSquare.pointwise {s : ℝ} {a : ℤ → F} (h : SeqSquare s a) (n : ℤ) :
    freqWeight n ^ s * ‖a n‖ ≤ seqNorm s a := by
  apply (sq_le_sq₀ (mul_nonneg (Real.rpow_nonneg (freqWeight_pos _).le _) (norm_nonneg _))
    (seqNorm_nonneg _ _)).1
  rw [h.norm_sq]
  exact h.le_tsum n fun _ _ ↦ sq_nonneg _

theorem SeqSquare.mono {s t : ℝ} {a : ℤ → F} (h : SeqSquare t a) (hst : s ≤ t) :
    SeqSquare s a :=
  h.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ by
    exact pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg (freqWeight_pos n).le _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (one_le_freqWeight n) hst)
        (norm_nonneg _)) _)

theorem SeqSquare.norm_mono {s t : ℝ} {a : ℤ → F} (h : SeqSquare t a) (hst : s ≤ t) :
    seqNorm s a ≤ seqNorm t a :=
  Real.sqrt_le_sqrt ((h.mono hst).tsum_le_tsum (fun n ↦ by
    exact pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg (freqWeight_pos n).le _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (one_le_freqWeight n) hst)
        (norm_nonneg _)) _) h)

theorem SeqSquare.of_finite {s : ℝ} {a : ℤ → F} (S : Finset ℤ) (ha : ∀ n ∉ S, a n = 0) :
    SeqSquare s a :=
  summable_of_ne_finset_zero (s := S) fun n hn ↦ by simp [ha n hn]

theorem seqNorm_finite (s : ℝ) {a : ℤ → F} (S : Finset ℤ) (ha : ∀ n ∉ S, a n = 0) :
    seqNorm s a = √(∑ n ∈ S, (freqWeight n ^ s * ‖a n‖) ^ 2) := by
  rw [seqNorm, tsum_eq_sum (s := S) (fun n hn ↦ by simp [ha n hn])]

theorem IsRapid.of_finite {a : ℤ → F} (S : Finset ℤ) (ha : ∀ n ∉ S, a n = 0) :
    IsRapid a := fun _ ↦ summable_of_ne_finset_zero (s := S) fun n hn ↦ by simp [ha n hn]

theorem summable_freqWeight_neg_two : Summable fun n : ℤ ↦ freqWeight n ^ (-2 : ℝ) := by
  have hz : Summable (fun n : ℤ ↦ if n = 0 then (1 : ℝ) else 0) := summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ite_eq_right (by simpa using hn)
  refine ((Real.summable_abs_int_rpow (b := 2) (by norm_num)).add hz).of_nonneg_of_le
    (fun n ↦ Real.rpow_nonneg (freqWeight_pos n).le _) fun n ↦ ?_
  by_cases hn : n = 0
  · simp [hn, freqWeight]
  simpa only [ite_eq_right hn, add_zero] using
    (Real.rpow_le_rpow_of_nonpos (abs_pos.mpr (Int.cast_ne_zero.mpr hn))
      (abs_int_le_freqWeight n) (by norm_num : (-2 : ℝ) ≤ 0))

theorem isRapid_of_pointwise {a : ℤ → F} (h : ∀ s : ℝ, ∃ C : ℝ, ∀ n, freqWeight n ^ s * ‖a n‖ ≤ C) : IsRapid a := by
  intro s
  obtain ⟨C,hC⟩ := h (s + 2)
  refine (summable_freqWeight_neg_two.mul_right C).of_nonneg_of_le ?_ ?_
  · intro n
    exact mul_nonneg (Real.rpow_nonneg (freqWeight_pos n).le _) (norm_nonneg _)
  · intro n
    calc
      _ = freqWeight n ^ (-2 : ℝ) * (freqWeight n ^ (s + 2) * ‖a n‖) := by
        rw [← mul_assoc, ← Real.rpow_add (freqWeight_pos n)]
        ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_left (hC n) (Real.rpow_nonneg (freqWeight_pos n).le _)

theorem isRapid_of_square {a : ℤ → F} (h : ∀ s : ℝ, SeqSquare s a) : IsRapid a := isRapid_of_pointwise fun s ↦ ⟨seqNorm s a, (h s).pointwise⟩

theorem SeqSquare.of_finset_bound {s : ℝ} {a : ℤ → F} {C : ℝ} (h : ∀ S : Finset ℤ, ∑ n ∈ S, (freqWeight n ^ s * ‖a n‖) ^ 2 ≤ C) : SeqSquare s a :=
  summable_of_sum_le (fun _ ↦ sq_nonneg _) h

theorem seqNorm_le_of_finset_bound {s : ℝ} {a : ℤ → F} {C : ℝ} (hC : 0 ≤ C) (h : ∀ S : Finset ℤ, ∑ n ∈ S, (freqWeight n ^ s * ‖a n‖) ^ 2 ≤ C ^ 2) :
    seqNorm s a ≤ C := by
  rw [← Real.sqrt_sq hC]
  exact Real.sqrt_le_sqrt (Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) h)

/-- Truncation to an interval of integer frequencies. -/
def modes (N : ℕ) : Finset ℤ := Finset.Icc (-(N : ℤ)) N

/-- Zero out the modes outside a finite set. -/
def restrictModes (S : Finset ℤ) (a : ℤ → F) (n : ℤ) : F := if n ∈ S then a n else 0

@[simp] theorem restrictModes_of_mem {S : Finset ℤ} {n : ℤ} (h : n ∈ S) (a : ℤ → F) :
    restrictModes S a n = a n := by simp [restrictModes, h]

@[simp] theorem restrictModes_of_not_mem {S : Finset ℤ} {n : ℤ} (h : n ∉ S) (a : ℤ → F) :
    restrictModes S a n = 0 := by simp [restrictModes, h]

theorem restrictModes_norm_le {s : ℝ} {a : ℤ → F} (h : SeqSquare s a) (S : Finset ℤ) :
    seqNorm s (restrictModes S a) ≤ seqNorm s a := by
  rw [seqNorm_finite s S (fun n hn ↦ restrictModes_of_not_mem hn a)]
  apply Real.sqrt_le_sqrt
  calc
    _ = ∑ n ∈ S, (freqWeight n ^ s * ‖a n‖) ^ 2 := Finset.sum_congr rfl fun n hn ↦ by rw [restrictModes_of_mem hn]
    _ ≤ _ := h.sum_le_tsum S (fun _ _ ↦ sq_nonneg _)

def decay (s : ℝ) (u : ℤ → F) (R : ℝ) : Prop := ∀ n, freqWeight n ^ s * ‖u n‖ ≤ R

theorem decay_mono {s p R : ℝ} {u : ℤ → F} (h : decay p u R) (hsp : s ≤ p) : decay s u R := fun n ↦ (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (one_le_freqWeight n) hsp) (norm_nonneg _)).trans (h n)

def decayConst : ℝ := √(∑' n : ℤ, (freqWeight n ^ (-2 : ℝ)) ^ 2)

theorem decay_norm {s R : ℝ} {u : ℤ → F} (h : decay (s+2) u R) (hR : 0 ≤ R) :
    SeqSquare s u ∧ seqNorm s u ≤ decayConst * R := by
  have hdom (n : ℤ) : freqWeight n ^ s * ‖u n‖ ≤ freqWeight n ^ (-2 : ℝ) * R := calc
    _ = freqWeight n ^ (-2 : ℝ) * (freqWeight n ^ (s+2) * ‖u n‖) := by
      rw [← mul_assoc, ← Real.rpow_add (freqWeight_pos n)]
      ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left (h n) (Real.rpow_nonneg (freqWeight_pos n).le _)
  have hs : Summable fun n : ℤ ↦ (freqWeight n ^ (-2 : ℝ)) ^ 2 := by
    exact summable_freqWeight_neg_two.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun n ↦ by
        rw [sq]
        exact mul_le_of_le_one_right (Real.rpow_nonneg (freqWeight_pos n).le _)
          (Real.rpow_le_one_of_one_le_of_nonpos (one_le_freqWeight n) (by norm_num))
  have hsum : Summable fun n : ℤ ↦ (freqWeight n ^ (-2 : ℝ)*R)^2 := by simpa only [mul_pow] using hs.mul_right (R^2)
  have hbound (n : ℤ) := pow_le_pow_left₀
    (mul_nonneg (Real.rpow_nonneg (freqWeight_pos n).le _) (norm_nonneg _)) (hdom n) 2
  have hu : SeqSquare s u := hsum.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hbound
  refine ⟨hu, (Real.sqrt_le_sqrt (hu.tsum_le_tsum hbound hsum)).trans_eq ?_⟩
  simp only [mul_pow]
  rw [hs.tsum_mul_right, Real.sqrt_mul (tsum_nonneg fun _ ↦ sq_nonneg _), Real.sqrt_sq hR]
  rfl

theorem freqWeight_of_not_mem_modes (N : ℕ) {n : ℤ} (hn : n ∉ modes N) : (N : ℝ)+1 ≤ freqWeight n := by
  refine le_trans ?_ (abs_int_le_freqWeight n)
  have he : ¬ (-(N : ℤ) ≤ n ∧ n ≤ N) := by simpa [modes] using hn
  have hh : (N : ℤ)+1 ≤ |n| := by rcases le_total 0 n with h | h <;> simp only [abs_of_nonneg, abs_of_nonpos, h] <;> omega
  exact_mod_cast hh

theorem decay_tail {s R : ℝ} {u : ℤ → F} (h : decay (s+1) u R) (hR : 0 ≤ R) (N : ℕ) :
    decay s (u - restrictModes (modes N) u) (R / ((N : ℝ)+1)) := by
  intro n
  by_cases hn : n ∈ modes N
  · simp [hn, div_nonneg hR (by positivity : 0 ≤ (N : ℝ)+1)]
  simp only [Pi.sub_apply, restrictModes_of_not_mem hn, sub_zero]
  have hpos : 0 < (N : ℝ)+1 := by positivity
  apply (le_div_iff₀ hpos).2
  calc
    _ ≤ (freqWeight n ^ s * ‖u n‖)*freqWeight n := by
      exact mul_le_mul_of_nonneg_left (freqWeight_of_not_mem_modes N hn)
        (mul_nonneg (Real.rpow_nonneg (freqWeight_pos n).le _) (norm_nonneg _))
    _ = freqWeight n ^ (s+1) * ‖u n‖ := by rw [Real.rpow_add (freqWeight_pos n), Real.rpow_one]; ring
    _ ≤ _ := h n

/-- Real ℓ² norm on the retained indices. -/
def finiteNorm (S : Finset ℤ) (x : ℤ → ℝ) : ℝ := √(∑ k ∈ S, x k ^ 2)

/-- The finite Young pairing, obtained by Cauchy–Schwarz on each shifted diagonal. -/
theorem finite_pair {S : Finset ℤ} {c : ℤ → ℝ} (hc : Summable c) (hc₀ : ∀ j, 0 ≤ c j) {x y : ℤ → ℝ} (_hx : ∀ n, 0 ≤ x n) (_hy : ∀ n, 0 ≤ y n) :
    ∑ n ∈ S, ∑ k ∈ S, c (n - k) * y k * x n ≤ (∑' j, c j) * finiteNorm S y * finiteNorm S x := by
  let J := (S ×ˢ S).image fun (p : ℤ × ℤ) ↦ p.1-p.2
  let D (j : ℤ) := S.filter fun k ↦ k+j ∈ S
  let A (n k j : ℤ) := if k+j = n then c j * (y k * x n) else 0
  have hn (n : ℤ) (hn : n ∈ S) (k : ℤ) (hk : k ∈ S) :
      ∑ j ∈ J, A n k j = c (n-k) * y k * x n := by
    have hh : n-k ∈ J := Finset.mem_image.mpr ⟨(n,k), Finset.mem_product.mpr ⟨hn,hk⟩, rfl⟩
    have he (j : ℤ) : k+j = n ↔ j = n-k := by omega
    simp [A, he, Finset.sum_ite_eq', hh, mul_assoc]
  have hj (j : ℤ) (k : ℤ) : ∑ n ∈ S, A n k j = if k+j ∈ S then c j * (y k * x (k+j)) else 0 := by simp [A, Finset.sum_ite_eq]
  have heq : ∑ n ∈ S, ∑ k ∈ S, c (n-k)*y k*x n = ∑ j ∈ J, c j * ∑ k ∈ D j, y k * x (k+j) := calc
    _ = ∑ n ∈ S, ∑ k ∈ S, ∑ j ∈ J, A n k j := Finset.sum_congr rfl fun n hN ↦ Finset.sum_congr rfl fun k hK ↦ (hn n hN k hK).symm
    _ = ∑ j ∈ J, ∑ k ∈ S, ∑ n ∈ S, A n k j := by
      calc
        _ = ∑ n ∈ S, ∑ j ∈ J, ∑ k ∈ S, A n k j := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ j ∈ J, ∑ n ∈ S, ∑ k ∈ S, A n k j := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = _ := by simp only [hj, D, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
  have hb (j : ℤ) : ∑ k ∈ D j, y k * x (k+j) ≤ finiteNorm S y * finiteNorm S x := by
    have hD : D j ⊆ S := Finset.filter_subset _ _
    have hDx : (D j).image (·+j) ⊆ S := by
      intro i hi
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
      exact (Finset.mem_filter.mp hk).2
    have he : ∑ k ∈ D j, x (k+j)^2 = ∑ i ∈ (D j).image (·+j), x i^2 := (Finset.sum_image (s := D j) (f := fun i ↦ x i ^ 2) (g := (·+j))
        (fun _ _ _ _ h ↦ add_right_cancel h)).symm
    refine (Real.sum_mul_le_sqrt_mul_sqrt (D j) y (fun k ↦ x (k+j))).trans ?_
    unfold finiteNorm
    rw [he]
    exact mul_le_mul (Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg hD fun _ _ _ ↦ sq_nonneg _))
      (Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg hDx fun _ _ _ ↦ sq_nonneg _))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [heq]
  refine (Finset.sum_le_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (hb j) (hc₀ j))).trans ?_
  rw [← Finset.sum_mul, mul_assoc (∑' j, c j)]
  exact mul_le_mul_of_nonneg_right (hc.sum_le_tsum J (fun j _ ↦ hc₀ j))
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

theorem finite_pair_add {S : Finset ℤ} {a b : ℤ → ℝ} {x y z : ℤ → ℝ} (ha : Summable a) (hb : Summable b) (ha₀ : ∀ j, 0 ≤ a j) (hb₀ : ∀ j, 0 ≤ b j)
    (hx : ∀ n, 0 ≤ x n) (hy : ∀ n, 0 ≤ y n) (hz : ∀ n, 0 ≤ z n) :
    ∑ n ∈ S, ∑ k ∈ S, (a (n - k) * y k + b (n - k) * z k) * x n ≤
      ((∑' j, a j) * finiteNorm S y + (∑' j, b j) * finiteNorm S z) * finiteNorm S x := by
  simp only [add_mul, Finset.sum_add_distrib]
  exact add_le_add (finite_pair ha ha₀ hx hy) (finite_pair hb hb₀ hx hz)

theorem finiteNorm_le_seqNorm (S : Finset ℤ) {q : ℝ} {a : ℤ → F} (ha : SeqSquare q a) :
    finiteNorm S (fun n ↦ freqWeight n ^ q * ‖a n‖) ≤ seqNorm q a :=
  Real.sqrt_le_sqrt (ha.sum_le_tsum S (fun _ _ ↦ sq_nonneg _))

theorem energy_gronwall {E E' : ℝ → ℝ} {a b d T : ℝ} (hT : 0 < T) (ha : 1 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (he : ∀ t ∈ Icc 0 T, HasDerivWithinAt E (E' t) (Icc 0 T) t)
    (he₀ : E 0 ≤ d ^ 2) (hle : ∀ t ∈ Icc 0 T, E' t ≤ a * E t + b ^ 2) :
    ∀ t ∈ Icc 0 T, √(E t) ≤ Real.exp (a * T) * (d + b) := by
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have hc : ContinuousOn E (Icc 0 T) := fun t ht ↦ (he t ht).continuousWithinAt
  have H := le_gronwallBound_of_liminf_deriv_right_le hc (f' := E') (K := a) (ε := b^2)
    (fun t ht r hr ↦ by
      have hh : HasDerivWithinAt E (E' t) (Ici t) t := by
        apply (he t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
        filter_upwards [self_mem_nhdsWithin (s := Ici t), (eventually_lt_nhds ht.2).filter_mono (nhdsWithin_le_nhds (s := Ici t))] with x hx hxb
        exact ⟨ht.1.trans hx, hxb.le⟩
      exact hh.liminf_right_slope_le hr)
    he₀ (fun t ht ↦ hle t (Ico_subset_Icc_self ht))
  intro t ht
  have hx : 1 ≤ Real.exp (a*T) := Real.one_le_exp (mul_nonneg ha₀.le hT.le)
  have hx' : Real.exp (a*t) ≤ Real.exp (a*T) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 ha₀.le)
  have hEt := H t ht
  rw [sub_zero, gronwallBound_of_K_ne_0 ha₀.ne'] at hEt
  have hdiv : b ^ 2 / a ≤ b ^ 2 := div_le_self (sq_nonneg _) ha
  have hh : E t ≤ (Real.exp (a*T) * (d+b))^2 := by
    calc
      _ ≤ d ^ 2 * Real.exp (a*T) + b ^ 2 * Real.exp (a*T) := hEt.trans (add_le_add (mul_le_mul_of_nonneg_left hx' (sq_nonneg _))
          (mul_le_mul hdiv (by linarith) (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg ha₀.le ht.1))) (sq_nonneg _)))
      _ = Real.exp (a*T) * (d^2 + b^2) := by ring
      _ ≤ Real.exp (a*T) ^ 2 * (d+b)^2 := by
        exact mul_le_mul (by nlinarith) (by nlinarith [mul_nonneg hd hb])
          (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
      _ = _ := by ring
  exact (Real.sqrt_le_sqrt hh).trans_eq (Real.sqrt_sq (by positivity))

def exponent (m : ℕ) (K Λ t : ℝ) : ℝ := m + 1 - ((K + 1) / Λ) * t

theorem exponent_bounds {T Λ K : ℝ} (hΛ : 2 ≤ Λ) (hKT : (K + 1) * T ≤ Λ) (hK : 0 ≤ K) {t : ℝ} (ht : t ∈ Icc 0 T) (m : ℕ) :
    (m : ℝ) ≤ exponent m K Λ t ∧ exponent m K Λ t ≤ (m : ℝ) + 1 := by
  have hp : 0 < Λ := by linarith
  have hq : 0 ≤ ((K + 1) / Λ) * t := mul_nonneg (div_nonneg (by linarith) hp.le) ht.1
  have hq' : ((K + 1) / Λ) * t ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hp]
    exact (mul_le_mul_of_nonneg_left ht.2 (by linarith)).trans hKT
  unfold exponent
  constructor <;> linarith

def rate (N : ℕ) : ℝ := ((N : ℝ)+1)⁻¹

theorem rate_nonneg (N : ℕ) : 0 ≤ rate N := by unfold rate; positivity

theorem tendsto_rate : Tendsto rate atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop)

theorem decay_sub {s R R' : ℝ} {a b : ℤ → F} (ha : decay s a R) (hb : decay s b R') :
    decay s (a-b) (R+R') := fun n ↦
  (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.rpow_nonneg (freqWeight_pos n).le _)).trans (by
    rw [mul_add]; exact add_le_add (ha n) (hb n))

theorem subseq_limit [CompleteSpace F] {T : ℝ} {U : ℕ → ℝ → ℤ → F}
    (hU : ∀ s ≥ 0, ∃ C ≥ 0, ∀ N M t, t ∈ Icc 0 T → decay s (U N t - U M t) (C*(rate N+rate M))) :
    ∃ V : ℝ → ℤ → F, (∀ t ∈ Icc 0 T, ∀ n, Tendsto (fun N ↦ U N t n) atTop (𝓝 (V t n))) ∧
        ∀ s ≥ 0, ∃ C ≥ 0, ∀ N t, t ∈ Icc 0 T → decay s (U N t - V t) (C*rate N) := by
  classical
  obtain ⟨C,hC,h⟩ := hU 0 le_rfl
  have hex (t : Icc (0 : ℝ) T) (n : ℤ) : ∃ v, Tendsto (fun N ↦ U N t n) atTop (𝓝 v) := by
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hh := (tendsto_rate.const_mul C).eventually (show Iio (ε/2) ∈ 𝓝 (C*0) by
      rw [mul_zero]; exact Iio_mem_nhds (half_pos hε))
    obtain ⟨N,hN⟩ := eventually_atTop.1 hh
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    rw [dist_eq_norm]
    have h' := h i j t t.2 n
    simp only [Real.rpow_zero, one_mul, Pi.sub_apply] at h'
    exact h'.trans_lt (by linarith [hN i hi, hN j hj])
  choose V hV using hex
  let W (t : ℝ) (n : ℤ) := if ht : t ∈ Icc 0 T then V ⟨t,ht⟩ n else 0
  have hW (t : ℝ) (ht : t ∈ Icc 0 T) (n : ℤ) :
      Tendsto (fun N ↦ U N t n) atTop (𝓝 (W t n)) := by rw [show W t n = V ⟨t,ht⟩ n from dite_eq_left ht]; exact hV ⟨t,ht⟩ n
  refine ⟨W,hW, fun s hs ↦ ?_⟩
  obtain ⟨C,hC,h⟩ := hU s hs
  refine ⟨C,hC,fun N t ht n ↦ ?_⟩
  exact le_of_tendsto_of_tendsto' ((((tendsto_const_nhds (x := U N t n)).sub (hW t ht n)).norm).const_mul _) (by
    simpa only [add_zero] using ((tendsto_const_nhds (x := rate N)).add tendsto_rate).const_mul C) fun M ↦ h N M t ht n

theorem eventually_mem_modes (n : ℤ) : ∀ᶠ N in atTop, n ∈ modes N := by
  filter_upwards [eventually_ge_atTop n.natAbs] with N hN
  simp only [modes, Finset.mem_Icc]
  have h : (n.natAbs : ℤ) ≤ N := by exact_mod_cast hN
  omega

theorem norm_sqrt_log (n : ℤ) :
    Real.sqrt (Real.log (freqWeight n)) ^ 2 = Real.log (freqWeight n) :=
  Real.sq_sqrt (freqWeight_log_nonneg n)

theorem log_split (n k : ℤ) :
    |Real.log (freqWeight k) -
      Real.sqrt (Real.log (freqWeight n)) * Real.sqrt (Real.log (freqWeight k))| ≤ freqWeight (n - k) := by
  let a := Real.sqrt (Real.log (freqWeight k))
  let b := Real.sqrt (Real.log (freqWeight n))
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  change |Real.log (freqWeight k) - b * a| ≤ _
  rw [← norm_sqrt_log k]
  change |a ^ 2 - b * a| ≤ _
  calc
    _ = |a - b| * a := by rw [show a ^ 2 - b * a = (a - b) * a by ring, abs_mul, abs_of_nonneg ha]
    _ ≤ |a - b| * (a + b) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ = |a ^ 2 - b ^ 2| := by rw [← abs_of_nonneg (add_nonneg ha hb), ← abs_mul]; congr 1; ring
    _ ≤ _ := by
      dsimp [a, b]
      rw [norm_sqrt_log, norm_sqrt_log, abs_sub_comm]
      exact freqWeight_log_dist n k

theorem weighted_commutator {m : ℕ} {q : ℝ} (hq : 1 ≤ q) (hq' : q ≤ (m : ℝ) + 1) (n k : ℤ) :
    |freqWeight n ^ q - freqWeight k ^ q| * freqWeight k ≤ ((m : ℝ) + 1) * 2 ^ m * (freqWeight (n - k) * freqWeight k ^ q +
        freqWeight (n - k) ^ ((m : ℝ) + 1) * freqWeight k) := by
  have h₁ : freqWeight k ^ (q - 1) * freqWeight k = freqWeight k ^ q := by
    nth_rw 2 [← Real.rpow_one (freqWeight k)]
    rw [← Real.rpow_add (freqWeight_pos k)]
    ring_nf
  have h₂ : freqWeight (n - k) * freqWeight (n - k) ^ (q - 1) ≤ freqWeight (n - k) ^ ((m : ℝ) + 1) := by
    nth_rw 1 [← Real.rpow_one (freqWeight (n - k))]
    rw [← Real.rpow_add (freqWeight_pos _)]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_freqWeight _) (by linarith)
  refine (mul_le_mul_of_nonneg_right (freqWeight_rpow_dist hq hq' n k) (freqWeight_pos k).le).trans ?_
  calc
    _ = ((m : ℝ) + 1) * 2 ^ m * (freqWeight (n - k) * freqWeight k ^ q +
        (freqWeight (n - k) * freqWeight (n - k) ^ (q - 1)) * freqWeight k) := by rw [← h₁]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (le_refl _)
      (mul_le_mul_of_nonneg_right h₂ (freqWeight_pos k).le)) (by positivity)

end GPFilament

end
