/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.SymbolData

/-! # Rapid Fourier coefficients and summability in the normal-field formula -/

@[expose] public section

open Function MeasureTheory
open scoped Topology ContDiff

set_option autoImplicit false

noncomputable section

namespace GPFilament

variable {L : ℝ} [Fact (0 < L)]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

private theorem freqWeight_le_twice_mode {n : ℤ} (hn : n ≠ 0) : freqWeight n ≤ 2 * |2 * Real.pi * n| := by
  have hpos : (0 : ℤ) < |n| := abs_pos.mpr hn
  have hi : (1 : ℤ) ≤ |n| := by omega
  have ha : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast hi
  have hp := Real.pi_gt_three
  have hj : 1 ≤ |2 * Real.pi * (n : ℝ)| := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    exact (by linarith : 1 ≤ 2 * Real.pi).trans (le_mul_of_one_le_right (by positivity) ha)
  have he : |2 * Real.pi * (n : ℝ)| ^ 2 = (2 * Real.pi * (n : ℝ)) ^ 2 := sq_abs _
  have hj' : 1 ≤ |2 * Real.pi * (n : ℝ)| ^ 2 := one_le_pow₀ hj
  have hs : freqWeight n ^ 2 ≤ (2 * |2 * Real.pi * n|) ^ 2 := by
    rw [freqWeight_sq, ← he]
    nlinarith
  exact le_of_sq_le_sq hs (by positivity)

theorem fourierCoeff_rapid {w : ℝ → F} (hw : IsSmoothPeriodic L w) :
    IsRapid (AddCircle.fourierCoeff (toCircle L w)) := by
  have hL : 0 < L := Fact.out
  have h (m : ℕ) {w : ℝ → F} (hw : IsSmoothPeriodic L w) :
      ∃ C : ℝ, ∀ n : ℤ, freqWeight n ^ m * ‖KernelFourier.coefficient n (toCircle L w)‖ ≤ C := by
    induction m generalizing w with
    | zero =>
      refine ⟨‖toCircle L w‖, fun n => ?_⟩
      simpa only [pow_zero, one_mul] using KernelFourier.norm_coefficient_le n (toCircle L w)
    | succ m ih =>
      have hD := hw.iteratedDeriv 1
      rw [iteratedDeriv_one] at hD
      obtain ⟨C, hC⟩ := ih hD
      refine ⟨‖toCircle L w‖ + 2 * L * C, fun n => ?_⟩
      have hC₀ : 0 ≤ C := (mul_nonneg (pow_nonneg (freqWeight_pos 0).le m)
        (norm_nonneg _)).trans (hC 0)
      by_cases hn : n = 0
      · subst n
        have hz : freqWeight 0 = 1 := by simp [freqWeight]
        simp only [hz, one_pow, one_mul]
        exact (KernelFourier.norm_coefficient_le _ _).trans (le_add_of_nonneg_right (by positivity))
      · rw [KernelFourier.coefficient_deriv (hw.smooth.of_le (by simp)) hw.periodic hn]
        have hn' : 0 < |2 * Real.pi * (n : ℝ)| := by positivity
        have hnorm : ‖(L : ℂ) / (2 * Real.pi * Complex.I * n)‖ = L / |2 * Real.pi * (n : ℝ)| := by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
          simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one]
          rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          simp only [Real.norm_eq_abs, Complex.norm_intCast, abs_of_pos Real.pi_pos]
        have hh : freqWeight n * (L / |2 * Real.pi * (n : ℝ)|) ≤ 2 * L := by
          rw [← mul_div_assoc, div_le_iff₀ hn']
          nlinarith [mul_le_mul_of_nonneg_right (freqWeight_le_twice_mode hn) hL.le]
        rw [norm_smul, hnorm, pow_succ]
        calc
          _ = (freqWeight n * (L / |2 * Real.pi * (n : ℝ)|)) *
              (freqWeight n ^ m * ‖KernelFourier.coefficient n (toCircle L (deriv w))‖) := by ring
          _ ≤ 2 * L * C := mul_le_mul hh (hC n)
            (mul_nonneg (pow_nonneg (freqWeight_pos n).le m) (norm_nonneg _)) (by positivity)
          _ ≤ _ := le_add_of_nonneg_left (norm_nonneg _)
  apply isRapid_of_pointwise
  intro s
  obtain ⟨m, hm⟩ := exists_nat_ge s
  obtain ⟨C, hC⟩ := h m hw
  refine ⟨C, fun n => ?_⟩
  calc
    _ ≤ freqWeight n ^ m * ‖KernelFourier.coefficient n (toCircle L w)‖ := by
      rw [← Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (one_le_freqWeight n) hm) (norm_nonneg _)
    _ ≤ C := hC n

namespace OpMatrix

omit [CompleteSpace F] in
theorem summable_apply_of_bound (R : OpMatrix F) {w : ℤ → F} {B : ℝ}
    (hw : ∀ n, ‖w n‖ ≤ B) (n : ℤ) :
    Summable fun j => ‖R j (n-j) (w (n-j))‖ :=
  ((R.summable_rows).mul_right B).of_nonneg_of_le (fun _ => norm_nonneg _) fun j =>
    ((R j (n-j)).le_opNorm _).trans (mul_le_mul (R.norm_entry_le j (n-j)) (hw _) (norm_nonneg _) (norm_nonneg _))

theorem apply_add_matrix (R S : OpMatrix F) {w : ℤ → F} {B : ℝ}
    (hw : ∀ n, ‖w n‖ ≤ B) (n : ℤ) : (R + S).apply w n = R.apply w n + S.apply w n := by
  unfold apply
  change (∑' j, (R j (n-j) (w (n-j)) + S j (n-j) (w (n-j)))) = _
  exact (summable_apply_of_bound R hw n).of_norm.tsum_add (summable_apply_of_bound S hw n).of_norm

theorem apply_add_seq (R : OpMatrix F) {v w : ℤ → F} {B C : ℝ}
    (hv : ∀ n, ‖v n‖ ≤ B) (hw : ∀ n, ‖w n‖ ≤ C) (n : ℤ) :
    R.apply (fun k => v k + w k) n = R.apply v n + R.apply w n := by
  unfold apply
  simp_rw [map_add]
  exact (summable_apply_of_bound R hv n).of_norm.tsum_add (summable_apply_of_bound R hw n).of_norm

omit [CompleteSpace F] in
theorem norm_apply_of_bound (R : OpMatrix F) {w : ℤ → F} {B : ℝ}
    (hw : ∀ n, ‖w n‖ ≤ B) (n : ℤ) : ‖R.apply w n‖ ≤ ‖R‖ * B := by
  have hB := summable_apply_of_bound R hw n
  unfold apply
  refine (norm_tsum_le_tsum_norm hB).trans ?_
  rw [R.norm_eq, ← tsum_mul_right]
  exact hB.tsum_le_tsum (fun j => ((R j (n-j)).le_opNorm _).trans
    (mul_le_mul (R.norm_entry_le j (n-j)) (hw _) (norm_nonneg _) (norm_nonneg _))) ((R.summable_rows).mul_right B)

end OpMatrix

end GPFilament
