/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.SymbolSequences
import all GPFilament.Curve.Kernels

/-! # Fourier convolution with the logarithmic and transport coefficients -/

@[expose] public section

open Function MeasureTheory
open scoped Topology ContDiff

set_option autoImplicit false

noncomputable section

namespace GPFilament

variable {L : ℝ} [Fact (0 < L)]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]

theorem fourierCoeff_pointwise (c : C(AddCircle L, E →L[ℂ] E)) (w : C(AddCircle L, E))
    (hw : Summable fun k => ‖AddCircle.fourierCoeff w k‖) (n : ℤ) :
    AddCircle.fourierCoeff (fun x => c x (w x)) n =
      ∑' k : ℤ, AddCircle.fourierCoeff c (n-k) (AddCircle.fourierCoeff w k) := by
  have hs := KernelFourier.hasSum_monomial w hw
  let A := (KernelFourier.coefficient n).comp (OpMatrix.pointwise c)
  have hm := A.hasSum hs
  have he (k : ℤ) : A (KernelFourier.monomial k (KernelFourier.coefficient k w)) =
      AddCircle.fourierCoeff c (n-k) (AddCircle.fourierCoeff w k) :=
    KernelFourier.coefficient_monomial_action c k n _
  simp_rw [he] at hm
  exact hm.tsum_eq.symm

omit [FiniteDimensional ℂ E] in
theorem fourierCoeff_pointwise_summable (c : C(AddCircle L, E →L[ℂ] E)) {w : ℤ → E}
    (hw : Summable fun k => ‖w k‖) (n : ℤ) :
    Summable fun k => AddCircle.fourierCoeff c (n-k) (w k) := by
  apply Summable.of_norm
  exact (hw.mul_left ‖c‖).of_nonneg_of_le (fun _ => norm_nonneg _) fun k =>
    ((KernelFourier.coefficient (n-k) c).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (KernelFourier.norm_coefficient_le (n-k) c) (norm_nonneg _))

omit [FiniteDimensional ℂ E] in
theorem fourierCoeff_derivative {w : ℝ → E} (hw : IsSmoothPeriodic L w) (n : ℤ) :
    AddCircle.fourierCoeff (toCircle L (deriv w)) n =
      (2 * Real.pi * Complex.I * n / L : ℂ) • AddCircle.fourierCoeff (toCircle L w) n := by
  have hL : 0 < L := Fact.out
  by_cases hn : n = 0
  · subst n
    rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0]
    simp only [zero_add, neg_zero, Int.cast_zero, mul_zero, zero_div, zero_smul, AddCircle.fourier_zero, one_smul]
    have hd := hw.iteratedDeriv 1
    rw [iteratedDeriv_one] at hd
    have he (s : ℝ) : (toCircle L (deriv w)) (s : AddCircle L) = deriv w s :=
      toCircle_apply hd.smooth.continuous hd.periodic s
    simp_rw [he]
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => ((hw.smooth.differentiable (by simp)) r).hasDerivAt)
      (hd.smooth.continuous.intervalIntegrable (μ := volume) 0 L)
    rw [hi, ← zero_add L, hw.periodic 0, sub_self, smul_zero]
  · have ha : (2 * Real.pi * Complex.I * n : ℂ) ≠ 0 := by
      have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hπ) Complex.I_ne_zero) hn'
    have h := KernelFourier.coefficient_deriv (hw.smooth.of_le (by simp)) hw.periodic hn
    rw [← KernelFourier.coefficient_apply, ← KernelFourier.coefficient_apply, h, smul_smul]
    rw [show (2 * Real.pi * Complex.I * n / L : ℂ) * (L / (2 * Real.pi * Complex.I * n)) = 1 by
      field_simp [ha, show (L : ℂ) ≠ 0 by exact_mod_cast hL.ne'], one_smul]

omit [FiniteDimensional ℂ E] in
theorem summable_log_smul_fourierCoeff {w : ℝ → E} (hw : IsSmoothPeriodic L w) :
    Summable fun n : ℤ => ‖(Real.log (freqWeight n) : ℂ) • AddCircle.fourierCoeff (toCircle L w) n‖ := by
  have h := fourierCoeff_rapid hw 1
  simp only [Real.rpow_one] at h
  apply h.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro n
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (freqWeight_log_nonneg n)]
  exact mul_le_mul_of_nonneg_right (freqWeight_log_le n) (norm_nonneg _)

end GPFilament
