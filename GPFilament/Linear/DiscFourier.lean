/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.DiscGeometry
public import GPFilament.Planar.Angular
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Fourier coefficients on one angular period -/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Real Set
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.DiscCoercivity

open GLSolvability (frequency frequency_eq_fourier norm_frequency continuous_frequency
  fourierCoeffOn_eq_integral_frequency)

/-- The angular mean of an integrand, with the normalization of the complex coefficients. -/
def average {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) : E :=
  (2 * Real.pi)⁻¹ • ∫ t in -Real.pi..Real.pi, f t

def coeff (f : ℝ → ℂ) (n : ℤ) : ℂ := AddCircle.fourierCoeffOn (neg_lt_self pi_pos) f n

theorem coeff_eq (f : ℝ → ℂ) (n : ℤ) : coeff f n = average (fun t ↦ frequency (-n) t * f t) :=
  fourierCoeffOn_eq_integral_frequency f n

@[simp] theorem frequency_zero (t : ℝ) : frequency 0 t = 1 := by simp [frequency]

theorem frequency_add (n m : ℤ) (t : ℝ) : frequency (n + m) t = frequency n t * frequency m t := by
  simp only [frequency,Int.cast_add,add_mul,Complex.exp_add]

theorem frequency_conj (n : ℤ) (t : ℝ) : starRingEnd ℂ (frequency n t) = frequency (-n) t := by
  rw [frequency,frequency,← Complex.exp_conj]
  congr 1
  push_cast
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I,map_intCast]
  ring

theorem frequency_periodic (n : ℤ) : Periodic (frequency n) (2 * Real.pi) := by
  intro t
  simp only [frequency_eq_fourier,AddCircle.coe_add,AddCircle.coe_period,add_zero]

theorem coeff_zero (f : ℝ → ℂ) : coeff f 0 = average f := by simp [coeff_eq]

theorem coeff_const_mul (f : ℝ → ℂ) (c : ℂ) (n : ℤ) : coeff (fun t ↦ c * f t) n = c * coeff f n :=
  AddCircle.fourierCoeffOn_const_mul f c n _

theorem coeff_frequency_mul (f : ℝ → ℂ) (m n : ℤ) :
    coeff (fun t ↦ frequency m t * f t) n = coeff f (n - m) := by
  simp only [coeff_eq,← mul_assoc,← frequency_add]
  rw [show -n + m = -(n - m) by omega]

theorem coeff_add {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (n : ℤ) :
    coeff (fun t ↦ f t + g t) n = coeff f n + coeff g n := by
  simp only [coeff_eq,average,mul_add]
  have hi : IntervalIntegrable (fun t ↦ frequency (-n) t * f t) volume (-π) π := ((continuous_frequency _).mul hf).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun t ↦ frequency (-n) t * g t) volume (-π) π := ((continuous_frequency _).mul hg).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi hj,smul_add]

theorem coeff_sub {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (n : ℤ) :
    coeff (fun t ↦ f t - g t) n = coeff f n - coeff g n := by
  simp only [coeff_eq,average,mul_sub]
  have hi : IntervalIntegrable (fun t ↦ frequency (-n) t * f t) volume (-π) π := ((continuous_frequency _).mul hf).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun t ↦ frequency (-n) t * g t) volume (-π) π := ((continuous_frequency _).mul hg).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hi hj,smul_sub]

theorem coeff_conj {f : ℝ → ℂ} (hf : Continuous f) (n : ℤ) :
    coeff (fun t ↦ starRingEnd ℂ (f t)) n = starRingEnd ℂ (coeff f (-n)) := by
  rw [coeff_eq,coeff_eq,neg_neg]
  unfold average
  let C := Complex.conjCLE.toContinuousLinearMap
  have hI : IntervalIntegrable (fun t ↦ frequency n t * f t) volume (-π) π := ((continuous_frequency n).mul hf).intervalIntegrable _ _
  change _ = C ((2 * π)⁻¹ • ∫ t in -π..π, frequency n t * f t)
  rw [C.map_smul,← C.intervalIntegral_comp_comm hI]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  change _ = starRingEnd ℂ (frequency n t * f t)
  rw [map_mul,frequency_conj]

theorem coeff_im {f : ℝ → ℂ} (hf : Continuous f) (n : ℤ) :
    coeff (fun t ↦ ((f t).im : ℂ)) n = (2 * Complex.I)⁻¹ * (coeff f n - starRingEnd ℂ (coeff f (-n))) := by
  have he (t : ℝ) : ((f t).im : ℂ) = (2 * Complex.I)⁻¹ * (f t - starRingEnd ℂ (f t)) := by
    have h := Complex.re_add_im (f t)
    have hs := Complex.re_add_im (starRingEnd ℂ (f t))
    simp only [Complex.conj_re,Complex.conj_im,Complex.ofReal_neg] at hs
    field_simp [Complex.I_ne_zero]
    linear_combination h - hs
  simp_rw [he]
  have hc : Continuous (fun t ↦ starRingEnd ℂ (f t)) := Complex.continuous_conj.comp hf
  rw [coeff_const_mul,coeff_sub hf hc,coeff_conj hf]

theorem coeff_constant (c : ℂ) (n : ℤ) : coeff (fun _ ↦ c) n = if n = 0 then c else 0 := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨period_pos⟩
  have h := congrFun (AddCircle.fourierCoeff_const (T := 2 * Real.pi) c) n
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ (-Real.pi),show -Real.pi + 2 * Real.pi = Real.pi by ring] at h
  simpa only [coeff_eq,average,one_div,← frequency_eq_fourier,smul_eq_mul,Pi.single_apply,eq_comm] using h

theorem coeff_bound {f : ℝ → ℂ} {M : ℝ} (hM : ∀ t ∈ Icc (-Real.pi) Real.pi, ‖f t‖ ≤ M) (n : ℤ) :
    ‖coeff f n‖ ≤ M := by
  rw [coeff_eq,average,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr period_pos.le)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -Real.pi) (b := Real.pi) (C := M) (f := fun t ↦ frequency (-n) t * f t) (fun t ht ↦ by
      rw [norm_mul,norm_frequency,one_mul]
      rw [uIoc_of_le (neg_le_self Real.pi_pos.le)] at ht
      exact hM t (Ioc_subset_Icc_self ht))
  rw [show Real.pi - -Real.pi = 2 * Real.pi by ring,abs_of_pos period_pos] at h
  exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr period_pos.le)).trans_eq (by field_simp [period_pos.ne'])

theorem coeff_deriv {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hp : Periodic f (2 * Real.pi)) (n : ℤ) :
    coeff (deriv f) n = (n : ℂ) * Complex.I * coeff f n := by
  simpa [coeff,iteratedDeriv_one] using circleFourierCoeff_iteratedDeriv (n := 1) hf hp n

theorem parseval {f : ℝ → ℂ} (hf : Continuous f) :
    HasSum (fun n ↦ ‖coeff f n‖ ^ 2) (average (fun t ↦ ‖f t‖ ^ 2)) := by
  have : IsFiniteMeasure (volume.restrict (Ioc (-Real.pi) Real.pi)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := f) hf.continuousOn
  have hLp : MemLp f 2 (volume.restrict (Ioc (-Real.pi) Real.pi)) :=
    MemLp.of_bound hf.aestronglyMeasurable M
      ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun t ht ↦ hM t (Ioc_subset_Icc_self ht)))
  simpa only [coeff,average,show Real.pi - -Real.pi = 2 * Real.pi by ring] using
    AddCircle.hasSum_sq_fourierCoeffOn (neg_lt_self Real.pi_pos) hLp

/-- Group `n` and `-n` for every positive frequency, keeping the mean separate. -/
theorem hasSum_pairs {f : ℤ → ℝ} {a : ℝ} (hf : HasSum f a) :
    HasSum (fun n : ℕ ↦ f ((n : ℤ) + 1) + f (-((n : ℤ) + 1))) (a - f 0) := by
  have h := hf.nat_add_neg
  rw [← hasSum_nat_add_iff' 1] at h
  simpa only [Finset.sum_range_one,Nat.cast_zero,neg_zero,Nat.cast_add,Nat.cast_one,
    add_sub_add_right_eq_sub] using h

end GPFilament.DiscCoercivity
