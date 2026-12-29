/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.FlatSymbol
public import GPFilament.Curve.KernelFourier
import all GPFilament.Curve.FlatRegularization
import all GPFilament.Curve.FlatSymbol
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Fourier coefficients of the full shifted flat and logarithmic operators -/

@[expose] public section

open Set Filter Function MeasureTheory
open scoped Topology ContDiff Interval

set_option autoImplicit false

noncomputable section

namespace GPFilament

open KernelFourier

variable {L : ℝ} [Fact (0 < L)]

private def shiftedWave (a : ℝ) (u : C(AddCircle L, ℂ)) (h : ℝ) : C(AddCircle L, ℂ) :=
  Complex.exp (Complex.I * a * h) • translateCircle h u

omit [Fact (0 < L)] in
private theorem shiftedWave_continuous (a : ℝ) (u : C(AddCircle L, ℂ)) : Continuous (shiftedWave a u) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ℝ × AddCircle L => Complex.exp (Complex.I * a * p.1) * u (p.2 + (p.1 : AddCircle L)))
  exact (by fun_prop : Continuous (fun p : ℝ × AddCircle L => Complex.exp (Complex.I * a * p.1))).mul
    (u.continuous.comp (continuous_snd.add ((AddCircle.continuous_mk' L).comp continuous_fst)))

omit [Fact (0 < L)] in
private theorem covDeriv_smooth_periodic {f : ℝ → ℂ} (hf : IsSmoothPeriodic L f) (a : ℝ) :
    IsSmoothPeriodic L (covDeriv a f) := by
  refine ⟨cov_smooth hf.smooth a, ?_⟩
  have hd := (hf.iteratedDeriv 1).periodic
  rw [iteratedDeriv_one] at hd
  intro x
  change deriv f (x + L) + Complex.I * a * f (x + L) = deriv f x + Complex.I * a * f x
  rw [hd x, hf.periodic x]

private def logRegular (a : ℝ) (zD : C(AddCircle L, ℂ)) (h : ℝ) : C(AddCircle L, ℂ) :=
  ∫ r : ℝ in 0..1, shiftedWave a zD (r * h) - shiftedWave a zD (-(r * h))

private theorem logRegular_continuous (a : ℝ) (zD : C(AddCircle L, ℂ)) : Continuous (logRegular a zD) := by
  have hs := shiftedWave_continuous a zD
  unfold logRegular
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold uncurry
  fun_prop

private theorem logRegular_mul (a : ℝ) {z : ℝ → ℂ} (hz : IsSmoothPeriodic L z) (h : ℝ) :
    (h : ℂ) • logRegular a (toCircle L (covDeriv a z)) h =
      shiftedWave a (toCircle L z) h + shiftedWave a (toCircle L z) (-h) - (2 : ℂ) • toCircle L z := by
  have hzD := covDeriv_smooth_periodic hz a
  apply ContinuousMap.ext
  intro x
  induction x using QuotientAddGroup.induction_on with
  | H s =>
    let e : C(AddCircle L, ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ (s : AddCircle L)
    let u := toCircle L (covDeriv a z)
    have hc (h' : ℝ) : e (shiftedWave a u h') = wave a (covDeriv a z) s h' := by
      change Complex.exp (Complex.I * a * h') * u ((s : AddCircle L) + (h' : AddCircle L)) = _
      rw [← AddCircle.coe_add, toCircle_apply hzD.smooth.continuous hzD.periodic]
      rfl
    change (h : ℂ) * e (logRegular a u h) = _
    unfold logRegular
    have hcont : Continuous (fun r : ℝ => shiftedWave a u (r * h) - shiftedWave a u (-(r * h))) := by
      have hu := shiftedWave_continuous a u
      fun_prop
    have hi := hcont.intervalIntegrable (μ := volume) 0 1
    rw [← e.intervalIntegral_comp_comm hi, ← intervalIntegral.integral_const_mul]
    simp only [map_sub, hc]
    have hd (r : ℝ) : HasDerivAt (fun t => evenWave a z s (t * h))
        ((h : ℂ) * (wave a (covDeriv a z) s (r * h) - wave a (covDeriv a z) s (-(r * h)))) r := by
      simpa only [one_mul, Function.comp_def, id_eq, Complex.real_smul] using
        (even_deriv hz.smooth a s (r * h)).scomp r ((hasDerivAt_id r).mul_const h)
    have hip := ((e.continuous.comp hcont).intervalIntegrable (μ := volume) 0 1).const_mul (h : ℂ)
    have hi' : IntervalIntegrable (fun r => (h : ℂ) *
        (wave a (covDeriv a z) s (r * h) - wave a (covDeriv a z) s (-(r * h)))) volume 0 1 := by
      simpa only [Function.comp_def, map_sub, hc] using hip
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) hi', one_mul, zero_mul, even_zero, evenWave_eq]
    simp only [shiftedWave, sub_apply, add_apply, smul_apply, translateCircle_apply, ← AddCircle.coe_add,
      toCircle_apply hz.smooth.continuous hz.periodic, smul_eq_mul, wave]

private theorem coefficient_shiftedWave (a : ℝ) (u : C(AddCircle L, ℂ)) (h : ℝ) (n : ℤ) :
    coefficient n (shiftedWave a u h) =
      Complex.exp (Complex.I * ((2 * Real.pi * n / L + a : ℝ) : ℂ) * h) * coefficient n u := by
  rw [shiftedWave, map_smul, coefficient_translate, AddCircle.fourier_coe_apply]
  simp only [smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private theorem logRegular_div (a : ℝ) {z : ℝ → ℂ} (hz : IsSmoothPeriodic L z) (h : ℝ) (hh : h ≠ 0) :
    logRegular a (toCircle L (covDeriv a z)) h =
      (h : ℂ)⁻¹ • (shiftedWave a (toCircle L z) h + shiftedWave a (toCircle L z) (-h) - (2 : ℂ) • toCircle L z) := by
  rw [← logRegular_mul a hz h, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hh), one_smul]

private theorem logOperator_integral_eval (a : ℝ) {z : ℝ → ℂ} (hz : IsSmoothPeriodic L z) (s : ℝ) :
    (∫ h in 0..L / 2, logRegular a (toCircle L (covDeriv a z)) h) (s : AddCircle L) = logOperator L a z s := by
  have hL : 0 < L := Fact.out
  let e : C(AddCircle L, ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ (s : AddCircle L)
  change e (∫ h in 0..L / 2, logRegular a (toCircle L (covDeriv a z)) h) = _
  rw [← e.intervalIntegral_comp_comm ((logRegular_continuous a (toCircle L (covDeriv a z))).intervalIntegrable _ _),
    logOperator]
  apply intervalIntegral.integral_congr_ae
  refine .of_forall fun h hh => ?_
  rw [uIoc_of_le (by positivity : 0 ≤ L / 2)] at hh
  change e (logRegular a (toCircle L (covDeriv a z)) h) = _
  rw [logRegular_div a hz h hh.1.ne']
  simp only [e, shiftedWave, ContinuousMap.evalCLM_apply, sub_apply, add_apply, smul_apply,
    smul_eq_mul, translateCircle_apply, ← AddCircle.coe_add, toCircle_apply hz.smooth.continuous hz.periodic,
    Complex.ofReal_neg, ← sub_eq_add_neg, mul_neg]

/-- The shifted logarithmic operator acts on each coefficient by the full regularized cosine integral. -/
theorem logOperator_fourierCoeff (a : ℝ) {z : ℝ → ℂ} (hz : IsSmoothPeriodic L z) (n : ℤ) :
    coefficient n (toCircle L (logOperator L a z)) =
      ((-2 * cosIntegral (|2 * Real.pi * n + L * a| / 2) : ℝ) : ℂ) * coefficient n (toCircle L z) := by
  let u := toCircle L z
  let zD := toCircle L (covDeriv a z)
  let B := logRegular a zD
  let ξ : ℝ := 2 * Real.pi * n / L
  have hL : 0 < L := Fact.out
  have hB : Continuous B := logRegular_continuous a zD
  have hBa (h : ℝ) (hh : h ≠ 0) : B h =
      (h : ℂ)⁻¹ • (shiftedWave a u h + shiftedWave a u (-h) - (2 : ℂ) • u) := logRegular_div a hz h hh
  have he (s : ℝ) : (∫ h in 0..L / 2, B h) (s : AddCircle L) = logOperator L a z s := logOperator_integral_eval a hz s
  have hp : Periodic (logOperator L a z) L := by
    intro s
    rw [← he, ← he, AddCircle.coe_add, AddCircle.coe_period, add_zero]
  have hc : Continuous (logOperator L a z) := by
    rw [show logOperator L a z = fun s : ℝ => (∫ h in 0..L / 2, B h) (s : AddCircle L) from
      funext fun s => (he s).symm]
    exact (∫ h in 0..L / 2, B h).continuous.comp (AddCircle.continuous_mk' L)
  have hto : toCircle L (logOperator L a z) = ∫ h in 0..L / 2, B h := by
    apply ContinuousMap.ext
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H s => rw [toCircle_apply hc hp, he]
  rw [hto, ← (coefficient n).intervalIntegral_comp_comm (hB.intervalIntegrable _ _)]
  have hm := logOperator_exp hL a ξ 0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hm
  have arg : L * |ξ + a| / 2 = |2 * Real.pi * n + L * a| / 2 := by
    rw [← abs_of_pos hL, ← abs_mul, abs_of_pos hL]
    congr 2
    dsimp [ξ]
    field_simp [hL.ne']
  rw [← arg, ← hm, logOperator, ← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr_ae
  refine .of_forall fun h hh => ?_
  rw [uIoc_of_le (by positivity : 0 ≤ L / 2)] at hh
  change coefficient n (B h) = _
  rw [hBa h hh.1.ne', map_smul, map_sub, map_add, map_smul,
    coefficient_shiftedWave, coefficient_shiftedWave]
  have ep : Complex.exp (Complex.I * a * h) * Complex.exp (Complex.I * ξ * h) =
      Complex.exp (Complex.I * ((ξ + a : ℝ) : ℂ) * h) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have em : Complex.exp (-(Complex.I * a * h)) * Complex.exp (Complex.I * ξ * ((-h : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((ξ + a : ℝ) : ℂ) * ((-h : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [zero_add, zero_sub, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, smul_eq_mul]
  rw [ep, em]
  change _ = _ * coefficient n u
  ring

omit [Fact (0 < L)] in
private theorem toCircle_add {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hfp : Periodic f L) (hgp : Periodic g L) :
    toCircle L (fun s => f s + g s) = toCircle L f + toCircle L g := by
  apply ContinuousMap.ext
  intro x
  induction x using QuotientAddGroup.induction_on with
  | H s =>
    have hp : Periodic (fun s => f s + g s) L := hfp.add hgp
    rw [add_apply, toCircle_apply (f := fun s => f s + g s) (hf.add hg) hp s,
      toCircle_apply hf hfp, toCircle_apply hg hgp]

omit [Fact (0 < L)] in
private theorem toCircle_mul_const (c : ℂ) {f : ℝ → ℂ} (hf : Continuous f) (hp : Periodic f L) :
    toCircle L (fun s => c * f s) = c • toCircle L f := by
  apply ContinuousMap.ext
  intro x
  induction x using QuotientAddGroup.induction_on with
  | H s =>
    have hp' : Periodic (fun s => c * f s) L := fun s => congrArg (c * ·) (hp s)
    rw [smul_apply, toCircle_apply (f := fun s => c * f s) (continuous_const.mul hf) hp' s,
      toCircle_apply hf hp, smul_eq_mul]

private theorem coefficient_deriv_all {z : ℝ → ℂ} (hz : IsSmoothPeriodic L z) (n : ℤ) :
    coefficient n (toCircle L (deriv z)) = (Complex.I * (2 * Real.pi * n / L : ℝ)) * coefficient n (toCircle L z) := by
  have hL : 0 < L := Fact.out
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  by_cases hn : n = 0
  · subst n
    have hdz : IsSmoothPeriodic L (deriv z) := by simpa only [iteratedDeriv_one] using hz.iteratedDeriv 1
    rw [coefficient_apply, AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0, zero_add]
    simp only [neg_zero, AddCircle.fourier_zero, one_smul, toCircle_apply hdz.smooth.continuous hdz.periodic]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (hz.smooth.differentiable (by simp) t).hasDerivAt)
      (hdz.smooth.continuous.intervalIntegrable _ _), show z L = z 0 by simpa only [zero_add] using hz.periodic 0, sub_self]
    simp
  have h := KernelFourier.coefficient_deriv (hz.smooth.of_le (by simp)) hz.periodic hn
  have hNc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [h, smul_eq_mul]
  push_cast
  field_simp [hLc, hNc, Complex.I_ne_zero, Real.pi_ne_zero]

theorem covDeriv_fourierCoeff (a : ℝ) {z : ℝ → ℂ} (hz : IsSmoothPeriodic L z) (n : ℤ) :
    coefficient n (toCircle L (covDeriv a z)) =
      (Complex.I * ((2 * Real.pi * n / L + a : ℝ) : ℂ)) * coefficient n (toCircle L z) := by
  have hdz : IsSmoothPeriodic L (deriv z) := by simpa only [iteratedDeriv_one] using hz.iteratedDeriv 1
  let c : ℂ := Complex.I * a
  have hp : Periodic (fun s => c * z s) L := fun s => congrArg (c * ·) (hz.periodic s)
  change coefficient n (toCircle L (fun s => deriv z s + c * z s)) = _
  rw [toCircle_add (f := deriv z) (g := fun s => c * z s) hdz.smooth.continuous (continuous_const.mul hz.smooth.continuous) hdz.periodic
    hp, toCircle_mul_const c hz.smooth.continuous hz.periodic, map_add, map_smul,
    coefficient_deriv_all hz n, smul_eq_mul]
  dsimp [c]
  push_cast
  ring

omit [Fact (0 < L)] in
private theorem toCircle_of_eval (u : C(AddCircle L, ℂ)) {f : ℝ → ℂ}
    (he : ∀ x : ℝ, u (x : AddCircle L) = f x) : toCircle L f = u := by
  have hp : Periodic f L := fun s => by rw [← he, ← he, AddCircle.coe_add, AddCircle.coe_period, add_zero]
  have hc : Continuous f := by
    rw [← funext he]
    exact u.continuous.comp (AddCircle.continuous_mk' L)
  apply ContinuousMap.ext
  intro x
  induction x using QuotientAddGroup.induction_on with
  | H s => rw [toCircle_apply hc hp, he]

omit [Fact (0 < L)] in
private theorem shiftedWave_eval (a : ℝ) {z : ℝ → ℂ} (hz : IsSmoothPeriodic L z) (s h : ℝ) :
    shiftedWave a (toCircle L z) h (s : AddCircle L) = wave a z s h := by
  change Complex.exp (Complex.I * a * h) * toCircle L z ((s : AddCircle L) + (h : AddCircle L)) = _
  rw [← AddCircle.coe_add, toCircle_apply hz.smooth.continuous hz.periodic]
  rfl

private def flatRemainderMap (a : ℝ) (u uD uDD : C(AddCircle L, ℂ)) : C(AddCircle L, ℂ) :=
  (1 / 2 : ℂ) • uDD - (L : ℂ)⁻¹ • (shiftedWave a uD (L / 2) - shiftedWave a uD (-(L / 2))) +
    (2 / (L : ℂ)^2) • (shiftedWave a u (L / 2) + shiftedWave a u (-(L / 2)) - (2 : ℂ) • u)

private theorem flatRemainder_circle_eval (a : ℝ) {z : ℝ → ℂ} (hz : IsSmoothPeriodic L z) (s : ℝ) :
    flatRemainderMap a (toCircle L z) (toCircle L (covDeriv a z))
      (toCircle L (covDeriv a (covDeriv a z))) (s : AddCircle L) = flatRemainder L a z s := by
  have hzD := covDeriv_smooth_periodic hz a
  have hzDD := covDeriv_smooth_periodic hzD a
  simp only [flatRemainderMap, add_apply, sub_apply, smul_apply, shiftedWave_eval a hz, shiftedWave_eval a hzD,
    toCircle_apply hz.smooth.continuous hz.periodic, toCircle_apply hzDD.smooth.continuous hzDD.periodic,
    smul_eq_mul, wave, Complex.ofReal_neg, mul_neg, ← sub_eq_add_neg]
  rw [flatRemainder_eq (Fact.out : 0 < L) a hz.smooth]
  push_cast
  ring

private theorem flatRemainder_circle (a : ℝ) {z : ℝ → ℂ} (hz : IsSmoothPeriodic L z) :
    toCircle L (flatRemainder L a z) = flatRemainderMap a (toCircle L z) (toCircle L (covDeriv a z))
      (toCircle L (covDeriv a (covDeriv a z))) := toCircle_of_eval _ (flatRemainder_circle_eval a hz)

theorem flatRemainder_fourierCoeff (a : ℝ) {z : ℝ → ℂ} (hz : IsSmoothPeriodic L z) (n : ℤ) :
    let ζ : ℝ := 2 * Real.pi * n / L + a
    coefficient n (toCircle L (flatRemainder L a z)) =
      ((ζ^2 * flatRho (L * |ζ| / 2) : ℝ) : ℂ) * coefficient n (toCircle L z) := by
  dsimp only
  let ξ : ℝ := 2 * Real.pi * n / L
  let ζ : ℝ := ξ + a
  let r : ℂ := Complex.I * ζ
  let p : ℂ := Complex.exp (r * (L / 2 : ℝ))
  let m : ℂ := Complex.exp (r * (-(L / 2) : ℝ))
  have hL : 0 < L := Fact.out
  have he := flatRemainder_eq hL a (mode_smooth ξ) 0
  change flatRemainder L a (mode ξ) 0 = _ at he
  have hD : covDeriv a (mode ξ) = fun t => r * mode ξ t := by simpa only [one_mul, mul_one] using mode_cov a ξ 1
  have hDD : covDeriv a (covDeriv a (mode ξ)) = fun t => r^2 * mode ξ t := by
    rw [hD, sq]
    exact mode_cov a ξ r
  have hm := flat_multiplier hL a ξ 0
  change flatRemainder L a (mode ξ) 0 = _ at hm
  rw [hm, hDD, hD] at he
  simp only [mode, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at he
  have ep : Complex.exp (Complex.I * a * (L / 2 : ℝ)) * Complex.exp (Complex.I * ξ * (L / 2 : ℝ)) = p := by
    rw [← Complex.exp_add]
    dsimp [p, r, ζ]
    congr 1
    push_cast
    ring
  have em : Complex.exp (-(Complex.I * a * (L / 2 : ℝ))) * Complex.exp (Complex.I * ξ * (-(L / 2) : ℝ)) = m := by
    rw [← Complex.exp_add]
    dsimp [m, r, ζ]
    congr 1
    push_cast
    ring
  have hprofile : ((ζ^2 * flatRho (L * |ζ| / 2) : ℝ) : ℂ) = r^2 / 2 - (L : ℂ)⁻¹ * (p * r - m * r) +
      2 / (L : ℂ)^2 * (p + m - 2) := by
    simp only [zero_add, zero_sub] at he
    dsimp only [ζ] at ⊢
    push_cast at ep em he ⊢
    linear_combination he + (-(L : ℂ)⁻¹ * r + 2 / (L : ℂ)^2) * ep +
      ((L : ℂ)⁻¹ * r + 2 / (L : ℂ)^2) * em
  rw [flatRemainder_circle a hz]
  simp only [flatRemainderMap, map_add, map_sub, map_smul, coefficient_shiftedWave,
    covDeriv_fourierCoeff a (covDeriv_smooth_periodic hz a), covDeriv_fourierCoeff a hz, smul_eq_mul]
  change _ = ((ζ^2 * flatRho (L * |ζ| / 2) : ℝ) : ℂ) * _
  rw [hprofile]
  change (1 / 2 : ℂ) * (r * (r * coefficient n (toCircle L z))) -
    (L : ℂ)⁻¹ * (p * (r * coefficient n (toCircle L z)) - m * (r * coefficient n (toCircle L z))) +
      2 / (L : ℂ)^2 * (p * coefficient n (toCircle L z) + m * coefficient n (toCircle L z) -
        2 * coefficient n (toCircle L z)) = _
  ring

theorem logOperator_continuous_periodic (a : ℝ) {z : ℝ → ℂ} (hz : IsSmoothPeriodic L z) :
    Continuous (logOperator L a z) ∧ Periodic (logOperator L a z) L := by
  let B := ∫ h in 0..L / 2, logRegular a (toCircle L (covDeriv a z)) h
  have he : logOperator L a z = fun s : ℝ => B (s : AddCircle L) :=
    funext fun s => (logOperator_integral_eval a hz s).symm
  rw [he]
  refine ⟨B.continuous.comp (AddCircle.continuous_mk' L), fun s => ?_⟩
  change B ((s + L : ℝ) : AddCircle L) = B (s : AddCircle L)
  rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]

theorem flatOperator_continuous_periodic (a : ℝ) {z : ℝ → ℂ} (hz : IsSmoothPeriodic L z) :
    Continuous (flatOperator L a z) ∧ Periodic (flatOperator L a z) L := by
  let B := flatRemainderMap a (toCircle L z) (toCircle L (covDeriv a z))
    (toCircle L (covDeriv a (covDeriv a z))) +
    (1 / 2 : ℂ) • (∫ h in 0..L / 2, logRegular a (toCircle L (covDeriv a (covDeriv a (covDeriv a z)))) h)
  have he : flatOperator L a z = fun s : ℝ => B (s : AddCircle L) := by
    funext s
    dsimp only [B]
    rw [add_apply, smul_apply, flatRemainder_circle_eval a hz, logOperator_integral_eval a
      (covDeriv_smooth_periodic (covDeriv_smooth_periodic hz a) a), flatRemainder, smul_eq_mul]
    ring
  rw [he]
  refine ⟨B.continuous.comp (AddCircle.continuous_mk' L), fun s => ?_⟩
  change B ((s + L : ℝ) : AddCircle L) = B (s : AddCircle L)
  rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]

theorem flatOperator_fourierCoeff (a : ℝ) {z : ℝ → ℂ} (hz : IsSmoothPeriodic L z) (n : ℤ) :
    let ζ : ℝ := 2 * Real.pi * n / L + a
    coefficient n (toCircle L (flatOperator L a z)) =
      ((ζ^2 * (cosIntegral (L * |ζ| / 2) + flatRho (L * |ζ| / 2)) : ℝ) : ℂ) *
        coefficient n (toCircle L z) := by
  dsimp only
  let D := covDeriv a z
  let DD := covDeriv a D
  let ζ : ℝ := 2 * Real.pi * n / L + a
  let B := ∫ h in 0..L / 2, logRegular a (toCircle L (covDeriv a DD)) h
  have hL : 0 < L := Fact.out
  have hzD : IsSmoothPeriodic L D := covDeriv_smooth_periodic hz a
  have hzDD : IsSmoothPeriodic L DD := covDeriv_smooth_periodic hzD a
  have hF : toCircle L (flatOperator L a z) = toCircle L (flatRemainder L a z) + (1 / 2 : ℂ) • B := by
    apply toCircle_of_eval
    intro s
    rw [add_apply, smul_apply, flatRemainder_circle a hz, flatRemainder_circle_eval a hz]
    rw [logOperator_integral_eval a hzDD s, flatRemainder, smul_eq_mul]
    ring
  have hB : B = toCircle L (logOperator L a DD) :=
    (toCircle_of_eval B (logOperator_integral_eval a hzDD)).symm
  have harg : |2 * Real.pi * n + L * a| / 2 = L * |ζ| / 2 := by
    rw [← abs_of_pos hL, ← abs_mul, abs_of_pos hL]
    congr 2
    dsimp [ζ]
    field_simp [hL.ne']
  rw [hF, hB, map_add, map_smul, flatRemainder_fourierCoeff a hz,
    logOperator_fourierCoeff a hzDD, harg]
  change _ + (1 / 2 : ℂ) • (((-2 * cosIntegral (L * |ζ| / 2) : ℝ) : ℂ) *
    coefficient n (toCircle L (covDeriv a (covDeriv a z)))) = _
  rw [covDeriv_fourierCoeff a hzD, covDeriv_fourierCoeff a hz, smul_eq_mul]
  change ((ζ^2 * flatRho (L * |ζ| / 2) : ℝ) : ℂ) * coefficient n (toCircle L z) +
    1 / 2 * (((-2 * cosIntegral (L * |ζ| / 2) : ℝ) : ℂ) *
      ((Complex.I * (ζ : ℂ)) * ((Complex.I * (ζ : ℂ)) * coefficient n (toCircle L z)))) =
    ((ζ^2 * (cosIntegral (L * |ζ| / 2) + flatRho (L * |ζ| / 2)) : ℝ) : ℂ) * coefficient n (toCircle L z)
  push_cast
  linear_combination
    (-((ζ : ℂ)^2) * (cosIntegral (L * |ζ| / 2) : ℂ) * coefficient n (toCircle L z)) * Complex.I_sq

end GPFilament
