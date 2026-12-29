/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.RemainderMatrices

/-! # Fourier coefficients of the constant-speed lift -/

@[expose] public section

open Function MeasureTheory
open scoped Topology ContDiff Matrix

set_option autoImplicit false

noncomputable section

namespace GPFilament.NormalKernel

local notation "ℂ²" => EuclideanSpace ℂ (Fin 2)

variable {L : ℝ} [Fact (0 < L)]

theorem fourierCoeff_real_zero {g : ℝ → ℝ} (hg : Continuous g) (hp : Periodic g L) :
    AddCircle.fourierCoeff (toCircle L (fun s => (g s : ℂ))) 0 = (circleMean L g : ℂ) := by
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0]
  simp only [zero_add, neg_zero, AddCircle.fourier_zero, one_smul]
  have hi : IntervalIntegrable g volume 0 L := hg.intervalIntegrable _ _
  rw [circleMean, Complex.ofReal_mul, Complex.ofReal_inv]
  have he (s : ℝ) : toCircle L (fun s => (g s : ℂ)) (s : AddCircle L) = (g s : ℂ) :=
    toCircle_apply (Complex.ofRealCLM.continuous.comp hg) (hp.comp Complex.ofReal) s
  simp_rw [he]
  have hl := Complex.ofRealCLM.intervalIntegral_comp_comm hi
  simp only [Complex.ofRealCLM_apply] at hl
  rw [hl, one_div, Complex.real_smul, Complex.ofReal_inv]

theorem fourierCoeff_const_ne_zero (a : ℂ) {n : ℤ} (hn : n ≠ 0) :
    AddCircle.fourierCoeff (toCircle L (fun _ => a)) n = 0 := by
  rw [← KernelFourier.coefficient_apply, KernelFourier.coefficient_deriv contDiff_const (fun _ => rfl) hn]
  rw [show deriv (fun _ : ℝ => a) = fun _ => 0 from funext fun s => deriv_const s a]
  have hz : toCircle L (fun _ : ℝ => (0 : ℂ)) = 0 :=
    toCircle_of_pointwise _ fun _ => rfl
  rw [hz]
  rw [map_zero, smul_zero]

theorem fourierCoeff_meanPrimitive {g : ℝ → ℝ} (hg : IsSmoothPeriodic L g) (n : ℤ) :
    AddCircle.fourierCoeff (toCircle L (fun s => (meanPrimitive L g s : ℂ))) n =
      if n = 0 then 0 else ((L : ℂ) / (2 * Real.pi * Complex.I * n)) *
        AddCircle.fourierCoeff (toCircle L (fun s => (g s : ℂ))) n := by
  have hC := ChartPrimitive.primitive_smooth (L := L) hg.smooth
  have hP := ChartPrimitive.primitive_periodic hg.smooth.continuous hg.periodic
  by_cases hn : n = 0
  · subst n
    rw [ite_eq_left rfl, fourierCoeff_real_zero hC.continuous hP, ChartPrimitive.primitive_mean (L := L) hg.smooth.continuous]
    rfl
  · rw [ite_eq_right hn, ← KernelFourier.coefficient_apply, KernelFourier.coefficient_deriv
      (f := fun s => (meanPrimitive L g s : ℂ))
      ((Complex.ofRealCLM.contDiff.comp hC).of_le (by simp)) (hP.comp Complex.ofReal) hn]
    have hd (s : ℝ) : deriv (fun s => (meanPrimitive L g s : ℂ)) s = (g s : ℂ) - circleMean L g := by
      rw [← Complex.ofReal_sub]
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s
        (ChartPrimitive.primitive_hasDerivAt hg.smooth.continuous s)).deriv
    rw [show deriv (fun s => (meanPrimitive L g s : ℂ)) = fun s => (g s : ℂ) - circleMean L g from funext hd]
    have hto : toCircle L (fun s => (g s : ℂ) - circleMean L g) =
        toCircle L (fun s => (g s : ℂ)) - toCircle L (fun _ => (circleMean L g : ℂ)) := by
      apply toCircle_of_pointwise
      intro s
      rw [sub_apply, toCircle_apply (f := fun s => (g s : ℂ))
        (Complex.ofRealCLM.continuous.comp hg.smooth.continuous) (hg.periodic.comp Complex.ofReal),
        toCircle_apply continuous_const (fun _ => rfl)]
    rw [hto, map_sub, KernelFourier.coefficient_apply, KernelFourier.coefficient_apply,
      fourierCoeff_const_ne_zero _ hn, sub_zero, smul_eq_mul]

theorem fourierCoeff_liftPair {g : ℝ → ℝ} (hg : IsSmoothPeriodic L g) (n : ℤ) :
    AddCircle.fourierCoeff (toCircle L (fun s => (!₂[(meanPrimitive L g s : ℂ), (circleMean L g : ℂ)] : ℂ²))) n =
      if n = 0 then !₂[0, AddCircle.fourierCoeff (toCircle L (fun s => (g s : ℂ))) 0]
      else !₂[((L : ℂ) / (2 * Real.pi * Complex.I * n)) * AddCircle.fourierCoeff (toCircle L (fun s => (g s : ℂ))) n, 0] := by
  let f (s : ℝ) : ℂ² := !₂[(meanPrimitive L g s : ℂ), (circleMean L g : ℂ)]
  have hc : Continuous f := by
    have h := (Complex.ofRealCLM.continuous.comp (ChartPrimitive.primitive_continuous (L := L) hg.smooth.continuous))
    exact (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 => ℂ)).symm.continuous.comp (continuous_pi fun j => by
      fin_cases j
      · exact h
      · exact continuous_const)
  have hp : Periodic f L := by
    intro s
    unfold f
    rw [ChartPrimitive.primitive_periodic hg.smooth.continuous hg.periodic s]
  have he (j : Fin 2) : (AddCircle.fourierCoeff (toCircle L f) n) j =
      AddCircle.fourierCoeff (toCircle L (fun s => f s j)) n := by
    let A : ℂ² →L[ℂ] ℂ := EuclideanSpace.proj j
    have hto : toCircle L (fun s => f s j) = ContinuousLinearMap.compLeftContinuous ℂ _ A (toCircle L f) :=
      toCircle_of_pointwise _ fun s => by
        change toCircle L f (s : AddCircle L) j = _
        rw [toCircle_apply hc hp]
    rw [hto]
    exact (KernelFourier.coefficient_map A (toCircle L f) n).symm
  ext j
  fin_cases j
  · change (AddCircle.fourierCoeff (toCircle L f) n) 0 = _
    rw [he 0]
    change AddCircle.fourierCoeff (toCircle L (fun s => (meanPrimitive L g s : ℂ))) n = _
    rw [fourierCoeff_meanPrimitive hg]
    split <;> rfl
  · change (AddCircle.fourierCoeff (toCircle L f) n) 1 = _
    rw [he 1]
    change AddCircle.fourierCoeff (toCircle L (fun _ => (circleMean L g : ℂ))) n = _
    by_cases hn : n = 0
    · subst n
      rw [ite_eq_left rfl]
      rw [show (fun _ : ℝ => (circleMean L g : ℂ)) = fun _ => ((circleMean L g : ℝ) : ℂ) by rfl,
        fourierCoeff_real_zero continuous_const (fun _ => rfl),
        fourierCoeff_real_zero hg.smooth.continuous hg.periodic, ChartPrimitive.mean_const]
      rfl
    · rw [ite_eq_right hn, fourierCoeff_const_ne_zero _ hn]
      rfl

end GPFilament.NormalKernel
