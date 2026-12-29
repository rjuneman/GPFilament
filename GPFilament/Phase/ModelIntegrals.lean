/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.IntegralBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Exact integrals for the straight-line and curvature models -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Interval

namespace GPFilament.PhaseKernel

def modelDistance (r q : ℝ) : ℝ := √(r^2 + q^2)

private theorem modelDistance_pos {r : ℝ} (hr : 0 < r) (q : ℝ) :
    0 < modelDistance r q := Real.sqrt_pos.2 (by positivity)

private theorem modelDistance_sq (r q : ℝ) : modelDistance r q ^ 2 = r^2+q^2 :=
  Real.sq_sqrt (by positivity)

private theorem modelDistance_deriv {r : ℝ} (hr : 0 < r) (q : ℝ) :
    HasDerivAt (modelDistance r) (q / modelDistance r q) q := by
  have hh : HasDerivAt (fun t : ℝ ↦ r^2 + t^2) (2*q) q := by
    have H := (hasDerivAt_const q (r^2)).add ((hasDerivAt_id q).pow 2)
    refine H.congr_deriv ?_
    simp
  refine (hh.sqrt (by positivity : r^2 + q^2 ≠ 0)).congr_deriv ?_
  unfold modelDistance
  field_simp [Real.sqrt_ne_zero'.2 (by positivity : 0 < r^2 + q^2)]

private theorem modelDistance_even (r q : ℝ) : modelDistance r (-q) = modelDistance r q := by
  simp [modelDistance]

private theorem modelDistance_log_pos {r : ℝ} (hr : 0 < r) (q : ℝ) :
    0 < q + modelDistance r q := by
  have hh := modelDistance_sq r q
  have hp := modelDistance_pos hr q
  by_contra! h
  have hr' : 0 < r^2 := by positivity
  have hn : modelDistance r q ≤ -q := by linarith
  have hs := (sq_le_sq₀ hp.le (by linarith : 0 ≤ -q)).mpr hn
  nlinarith

theorem integral_model_pole {r : ℝ} (hr : 0 < r) (a : ℝ) :
    (∫ q in -a..a, (modelDistance r q ^ 3)⁻¹) = 2*a / (r^2 * modelDistance r a) := by
  have hd (q : ℝ) :
      HasDerivAt (fun t ↦ t / (r^2 * modelDistance r t)) ((modelDistance r q ^ 3)⁻¹) q := by
    have H := (hasDerivAt_id q).div ((modelDistance_deriv hr q).const_mul (r^2))
      (mul_ne_zero (pow_ne_zero _ hr.ne') (modelDistance_pos hr q).ne')
    refine H.congr_deriv ?_
    simp only [id_eq,one_mul]
    field_simp [(modelDistance_pos hr q).ne', hr.ne']
    linear_combination modelDistance_sq r q
  have hc : Continuous (fun q ↦ (modelDistance r q ^ 3)⁻¹) :=
    ((continuous_iff_continuousAt.mpr fun q ↦ (modelDistance_deriv hr q).continuousAt).pow 3).inv₀
      (fun q ↦ pow_ne_zero _ (modelDistance_pos hr q).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q _ ↦ hd q) (hc.intervalIntegrable _ _),
    modelDistance_even]
  ring

theorem integral_model_curvature {r : ℝ} (hr : 0 < r) (a : ℝ) :
    (∫ q in -a..a, q^2 / (modelDistance r q ^ 3)) =
      2 * (Real.log ((a + modelDistance r a)/r) - a / modelDistance r a) := by
  have hd (q : ℝ) :
      HasDerivAt (fun t ↦ Real.log (t + modelDistance r t) - t / modelDistance r t)
        (q^2 / (modelDistance r q ^ 3)) q := by
    have hp := modelDistance_pos hr q
    have hlog := ((hasDerivAt_id q).add (modelDistance_deriv hr q)).log
      (modelDistance_log_pos hr q).ne'
    have hrat := (hasDerivAt_id q).div (modelDistance_deriv hr q) hp.ne'
    refine (hlog.sub hrat).congr_deriv ?_
    simp only [Pi.add_apply,id_eq,one_mul]
    field_simp [hp.ne', (modelDistance_log_pos hr q).ne']
    ring
  have hdc : Continuous (modelDistance r) :=
    continuous_iff_continuousAt.mpr fun q ↦ (modelDistance_deriv hr q).continuousAt
  have hc : Continuous (fun q ↦ q^2 / (modelDistance r q ^ 3)) :=
    (continuous_id.pow 2).div (hdc.pow 3) (fun q ↦ pow_ne_zero 3 (modelDistance_pos hr q).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q _ ↦ hd q) (hc.intervalIntegrable _ _),
    modelDistance_even]
  have hp : 0 < a+modelDistance r a := modelDistance_log_pos hr a
  have hh : -a+modelDistance r a = r^2/(a+modelDistance r a) := by
    apply (eq_div_iff hp.ne').2
    nlinarith [modelDistance_sq r a]
  rw [hh, Real.log_div (pow_ne_zero _ hr.ne') hp.ne', Real.log_pow,
    Real.log_div hp.ne' hr.ne']
  ring

theorem integral_model_angular {r : ℝ} (hr : 0 < r) (a : ℝ) :
    (∫ q in -a..a, q^2 / (modelDistance r q ^ 5)) =
      2*a^3 / (3*r^2 * modelDistance r a ^ 3) := by
  have hd (q : ℝ) :
      HasDerivAt (fun t ↦ t^3 / (3*r^2 * modelDistance r t ^ 3))
        (q^2 / (modelDistance r q ^ 5)) q := by
    have hp := modelDistance_pos hr q
    have H := ((hasDerivAt_id q).pow 3).div (((modelDistance_deriv hr q).pow 3).const_mul (3*r^2))
      (by positivity : 3*r^2 * modelDistance r q ^ 3 ≠ 0)
    refine H.congr_deriv ?_
    simp only [id_eq,Pi.pow_apply,Nat.cast_ofNat,show (3-1:ℕ) = 2 by decide,mul_one]
    field_simp [hp.ne',hr.ne']
    linear_combination q^2 * (modelDistance_sq r q)
  have hdc : Continuous (modelDistance r) :=
    continuous_iff_continuousAt.mpr fun q ↦ (modelDistance_deriv hr q).continuousAt
  have hc : Continuous (fun q ↦ q^2 / (modelDistance r q ^ 5)) :=
    (continuous_id.pow 2).div (hdc.pow 5) (fun q ↦ pow_ne_zero 5 (modelDistance_pos hr q).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q _ ↦ hd q) (hc.intervalIntegrable _ _),
    modelDistance_even]
  ring

/-- The polar multiplier differs from one by a smooth multiple of the squared radius. -/
theorem model_polar_factor {r a : ℝ} (ha : 0 < a) :
    a/modelDistance r a - 1 = -r^2/(modelDistance r a*(modelDistance r a+a)) := by
  have hd : 0 < modelDistance r a := Real.sqrt_pos.2 (by positivity)
  field_simp [hd.ne',(add_pos hd ha).ne']
  linear_combination -(modelDistance_sq r a)

/-- The finite-radius logarithm after removing the singular counterterm. -/
theorem model_log_factor {r a : ℝ} (hr : 0 < r) (ha : 0 < a) :
    Real.log ((a+modelDistance r a)/r) - a/modelDistance r a - (Real.log (2*a/r)-1) =
      Real.log ((a+modelDistance r a)/(2*a)) - (a/modelDistance r a - 1) := by
  have hd := modelDistance_pos hr a
  rw [Real.log_div (add_pos ha hd).ne' hr.ne',
    Real.log_div (by positivity : 2*a ≠ 0) hr.ne',
    Real.log_div (add_pos ha hd).ne' (by positivity : 2*a ≠ 0)]
  ring

/-- The angular multiplier has the same smooth quadratic vanishing after subtraction. -/
theorem model_angular_factor {r a : ℝ} (ha : 0 < a) :
    (a/modelDistance r a)^3 - 1 =
      -r^2/(modelDistance r a*(modelDistance r a+a)) *
        ((a/modelDistance r a)^2 + a/modelDistance r a + 1) := by
  rw [← model_polar_factor (r := r) ha]
  ring

/-- Odd kernel terms vanish on the symmetric integration interval. -/
theorem integral_odd_symmetric {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a : ℝ} (hf : Function.Odd f) : (∫ h in -a..a, f h) = 0 := by
  have hh := intervalIntegral.integral_comp_neg (f := f) (a := -a) (b := a)
  have H : (∫ h in -a..a, f (-h)) = ∫ h in -a..a, f h := by simpa only [neg_neg] using hh
  have H' : (∫ h in -a..a, f (-h)) = -(∫ h in -a..a, f h) := by
    simp only [show ∀ h : ℝ, f (-h) = -f h from hf, intervalIntegral.integral_neg]
  have h := congrArg (fun w : E ↦ (1/2:ℝ) • w) (neg_eq_iff_add_eq_zero.mp (H'.symm.trans H))
  rw [smul_zero, smul_add, ← add_smul, show (1/2:ℝ) + 1/2 = 1 by norm_num, one_smul] at h
  exact h

theorem scaled_model_pole {r lam : ℝ} (hr : 0 < r) (hl : 0 < lam) (a : ℝ) :
    (∫ h in -a..a, (modelDistance r (lam*h)^3)⁻¹) =
      2*a/(r^2*modelDistance r (lam*a)) := by
  rw [intervalIntegral.integral_comp_mul_left (f := fun q ↦ (modelDistance r q^3)⁻¹) hl.ne',
    mul_neg,integral_model_pole hr,smul_eq_mul]
  field_simp [hl.ne',hr.ne',(modelDistance_pos hr _).ne']

theorem scaled_model_curvature {r lam : ℝ} (hr : 0 < r) (hl : 0 < lam) (a : ℝ) :
    (∫ h in -a..a, h^2/(modelDistance r (lam*h)^3)) =
      (2/lam^3) * (Real.log ((lam*a+modelDistance r (lam*a))/r) - (lam*a)/modelDistance r (lam*a)) := by
  have H (h : ℝ) : h^2/(modelDistance r (lam*h)^3) =
      (lam^2)⁻¹ * ((lam*h)^2/(modelDistance r (lam*h)^3)) := by
    field_simp [hl.ne',(modelDistance_pos hr _).ne']
  simp_rw [H]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (f := fun q ↦ q^2/(modelDistance r q^3)) hl.ne',
    mul_neg,integral_model_curvature hr,smul_eq_mul]
  field_simp [hl.ne']

theorem scaled_model_angular {r lam : ℝ} (hr : 0 < r) (hl : 0 < lam) (a : ℝ) :
    (∫ h in -a..a, h^2/(modelDistance r (lam*h)^5)) =
      2*a^3/(3*r^2*modelDistance r (lam*a)^3) := by
  have H (h : ℝ) : h^2/(modelDistance r (lam*h)^5) =
      (lam^2)⁻¹ * ((lam*h)^2/(modelDistance r (lam*h)^5)) := by
    field_simp [hl.ne',(modelDistance_pos hr _).ne']
  simp_rw [H]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (f := fun q ↦ q^2/(modelDistance r q^5)) hl.ne',
    mul_neg,integral_model_angular hr,smul_eq_mul]
  field_simp [hl.ne',hr.ne',(modelDistance_pos hr _).ne']

end GPFilament.PhaseKernel

end
