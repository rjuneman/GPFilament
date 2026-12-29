/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.Circle
public import GPFilament.Curve.FlatRegularization
import all GPFilament.Curve.FlatRegularization
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff ComplexConjugate Interval

noncomputable section

namespace GPFilament

/-- The logarithmic operator with the two halves of the symmetric interval combined. -/
def logOperator (ℓ 𝔞 : ℝ) (z : ℝ → ℂ) (s : ℝ) : ℂ := ∫ h in (0 : ℝ)..ℓ / 2, (h : ℂ)⁻¹ * (Complex.exp (Complex.I * 𝔞 * h) * z (s + h) +
    Complex.exp (-(Complex.I * 𝔞 * h)) * z (s - h) - 2 * z s)

/-- The flat operator, with its principal value written as the integral of the even part. -/
def flatOperator (ℓ 𝔞 : ℝ) (z : ℝ → ℂ) (s : ℝ) : ℂ :=
  ∫ h in (0 : ℝ)..ℓ / 2, ((h : ℂ) ^ 3)⁻¹ * (flatNumerator 𝔞 z s h + flatNumerator 𝔞 z s (-h))

/-- The flat remainder after the logarithmic term is subtracted. -/
def flatRemainder (ℓ 𝔞 : ℝ) (z : ℝ → ℂ) (s : ℝ) : ℂ := flatOperator ℓ 𝔞 z s - logOperator ℓ 𝔞 (covDeriv 𝔞 (covDeriv 𝔞 z)) s / 2

/-- The function `Cin(r)`. -/
def cosIntegral (r : ℝ) : ℝ := ∫ q in (0 : ℝ)..r, (1 - Real.cos q) / q

/-- The multiplier profile with its removable singularity filled at zero. -/
def flatRho (Q : ℝ) : ℝ := if Q = 0 then 0 else Real.sin Q / Q - (1 - Real.cos Q) / Q ^ 2 - 1 / 2

private theorem rho_integral (Q : ℝ) :
    flatRho Q + 1 / 2 = ∫ t in (0 : ℝ)..1, t * Real.cos (Q * t) := by
  by_cases h : Q = 0
  · norm_num [h, flatRho, integral_id]
  have hd (t : ℝ) : HasDerivAt (fun t ↦ t * Real.sin (Q*t) / Q + Real.cos (Q*t) / Q^2)
      (t * Real.cos (Q*t)) t := by
    have hl := (hasDerivAt_id t).const_mul Q
    convert (((hasDerivAt_id t).mul ((Real.hasDerivAt_sin _).comp t hl)).div_const Q).add
      (((Real.hasDerivAt_cos _).comp t hl).div_const (Q^2)) using 1
    · rfl
    · simp
      field_simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    ((by fun_prop : Continuous (fun t ↦ t * Real.cos (Q*t))).intervalIntegrable _ _)]
  simp [flatRho, h]; ring

theorem flatRho_smooth : ContDiff ℝ ∞ flatRho := by
  have h : flatRho = fun Q ↦ (∫ t in (0 : ℝ)..1, t * Real.cos (Q * t)) - 1 / 2 := by
    funext Q
    linarith [rho_integral Q]
  rw [h]
  have hs : ContDiff ℝ ∞ (fun Q ↦ ∫ t : ℝ in 0..1, t * Real.cos (Q*t)) :=
    ContDiff.parametric_intervalIntegral (by fun_prop : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ p.2 * Real.cos (p.1*p.2)))
  exact hs.sub contDiff_const

theorem abs_flatRho_add_half_le {Q : ℝ} (hQ : 0 ≤ Q) : |flatRho Q + 1 / 2| ≤ 3 / (1 + Q) := by
  have hb : |flatRho Q + 1 / 2| ≤ 1 / 2 := by
    rw [rho_integral, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    calc
      _ ≤ ∫ t : ℝ in 0..1, t := by
        apply intervalIntegral.integral_mono_on zero_le_one
          ((by fun_prop : Continuous (fun t ↦ ‖t * Real.cos (Q*t)‖)).intervalIntegrable _ _)
          (continuous_id.intervalIntegrable _ _)
        intro t ht
        rw [norm_mul, Real.norm_of_nonneg ht.1, Real.norm_eq_abs]
        exact mul_le_of_le_one_right ht.1 (Real.abs_cos_le_one _)
      _ = _ := by norm_num [integral_id]
  by_cases h : Q ≤ 2
  · exact hb.trans ((le_div_iff₀ (by positivity)).mpr (by linarith))
  have hp : 0 < Q := by linarith
  have hc : |1 - Real.cos Q| ≤ 2 := by rw [abs_of_nonneg (by linarith [Real.cos_le_one Q])]; linarith [Real.neg_one_le_cos Q]
  rw [flatRho, ite_eq_right hp.ne', sub_add_cancel]
  refine (abs_sub _ _).trans ?_
  simp only [abs_div, abs_of_nonneg hQ, abs_pow]
  calc
    _ ≤ 1 / Q + 2 / Q^2 := add_le_add (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hQ)
      (div_le_div_of_nonneg_right hc (sq_nonneg _))
    _ ≤ 3 / (1 + Q) := by
      apply (le_div_iff₀ (by positivity)).mpr
      rw [show (1 / Q + 2 / Q^2) = (Q+2)/Q^2 by field_simp]
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [mul_nonneg (show 0 ≤ Q-2 by linarith) (show 0 ≤ 2*Q+1 by positivity)]

/-- The symmetric truncated integrals converge to the flat operator. -/
theorem tendsto_flatOperator {ℓ : ℝ} (hℓ : 0 < ℓ) (𝔞 : ℝ) {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) (s : ℝ) :
    Tendsto (fun δ ↦ (∫ h in δ..ℓ / 2, ((|h| ^ 3 : ℝ) : ℂ)⁻¹ * flatNumerator 𝔞 z s h)
      + ∫ h in -(ℓ / 2)..-δ, ((|h| ^ 3 : ℝ) : ℂ)⁻¹ * flatNumerator 𝔞 z s h) (𝓝[>] 0) (𝓝 (flatOperator ℓ 𝔞 z s)) := by
  obtain ⟨V, B, L, hV, hB, hL, hv, he, he', hb, hl, hd⟩ := regular_parts 𝔞 hz s
  rw [flatOperator, integral_replace hb]
  have hc : Continuous (fun δ : ℝ ↦ ∫ h in δ..ℓ/2, B h) := by
    exact continuous_iff_continuousAt.mpr fun δ ↦
      (intervalIntegral.integral_hasDerivAt_left (hB.intervalIntegrable _ _) hB.stronglyMeasurable.stronglyMeasurableAtFilter hB.continuousAt).continuousAt
  have lim : Tendsto (fun δ : ℝ ↦ ∫ h in δ..ℓ/2, B h) (𝓝[>] 0) (𝓝 (∫ h in (0 : ℝ)..ℓ/2, B h)) :=
    hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < ℓ/2 by positivity))] with δ hδ hδ'
  rw [← intervalIntegral.integral_comp_neg]
  have hi (sgn : ℝ) : IntervalIntegrable (fun h ↦ ((|h|^3 : ℝ) : ℂ)⁻¹ * flatNumerator 𝔞 z s (sgn*h))
      volume δ (ℓ/2) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hδ'.le]
    apply ContinuousOn.mul
    · exact (Complex.continuous_ofReal.comp (continuous_abs.pow 3)).continuousOn.inv₀ (fun h hh ↦ by
        have hn : 0 < h := hδ.trans_le hh.1
        change (↑(|h|^3 : ℝ) : ℂ) ≠ 0
        exact_mod_cast pow_ne_zero 3 (abs_ne_zero.mpr hn.ne'))
    · have hcast : Continuous (fun t : ℝ ↦ (t : ℂ)) := Complex.continuous_ofReal
      have hz₁ := hz.continuous
      have hz₂ := (cov_smooth hz 𝔞).continuous
      exact (show Continuous (fun h ↦ flatNumerator 𝔞 z s (sgn*h)) by
        unfold flatNumerator
        fun_prop).continuousOn
  rw [← intervalIntegral.integral_add (by simpa using hi 1) (by simpa using hi (-1))]
  apply intervalIntegral.integral_congr
  intro h hh
  rw [uIcc_of_le hδ'.le] at hh
  have hp : 0 < h := hδ.trans_le hh.1
  simp only [abs_neg, abs_of_pos hp, Complex.ofReal_pow, ← mul_add]
  exact (hb h hp.ne').symm

/-- The flat remainder is a combination of the second derivative and endpoint translations. -/
theorem flatRemainder_eq {ℓ : ℝ} (hℓ : 0 < ℓ) (𝔞 : ℝ) {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) (s : ℝ) :
    flatRemainder ℓ 𝔞 z s = covDeriv 𝔞 (covDeriv 𝔞 z) s / 2
      - (ℓ : ℂ)⁻¹ * (Complex.exp (Complex.I * 𝔞 * (ℓ / 2)) * covDeriv 𝔞 z (s + ℓ / 2)
          - Complex.exp (-(Complex.I * 𝔞 * (ℓ / 2))) * covDeriv 𝔞 z (s - ℓ / 2))
      + 2 / (ℓ : ℂ) ^ 2 * (Complex.exp (Complex.I * 𝔞 * (ℓ / 2)) * z (s + ℓ / 2)
          + Complex.exp (-(Complex.I * 𝔞 * (ℓ / 2))) * z (s - ℓ / 2) - 2 * z s) := by
  obtain ⟨V, B, L, hV, hB, hL, hv, he, he', hb, hl, hd⟩ := regular_parts 𝔞 hz s
  unfold flatRemainder flatOperator logOperator
  change (∫ h in (0 : ℝ)..ℓ/2, _) - (∫ h in (0 : ℝ)..ℓ/2, logIntegrand 𝔞 _ s h) / 2 = _
  rw [integral_replace hb, integral_replace hl]
  rw [show (∫ h in (0 : ℝ)..ℓ/2, L h) / (2 : ℂ) = ∫ h in (0 : ℝ)..ℓ/2, L h / 2 by
      simp only [div_eq_mul_inv, intervalIntegral.integral_mul_const],
    ← intervalIntegral.integral_sub (hB.intervalIntegrable _ _) ((hL.div_const _).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun h _ ↦ hd h)
    ((hB.sub (hL.div_const _)).intervalIntegrable _ _)]
  have hn : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
  have e₁ := he (ℓ / 2)
  have e₂ := he' (ℓ / 2)
  rw [(even_deriv hz 𝔞 s (ℓ/2)).deriv] at e₂
  simp only [evenWave, wave, Complex.ofReal_neg, mul_neg, Complex.ofReal_div, Complex.ofReal_ofNat] at e₁ e₂
  simp only [Complex.ofReal_zero, zero_mul, add_zero, hv, Complex.ofReal_div, Complex.ofReal_ofNat]
  simp only [← sub_eq_add_neg] at e₁ e₂
  linear_combination (norm := skip) (ℓ : ℂ)⁻¹ * e₂ - (2/(ℓ : ℂ)^2)*e₁
  field_simp; ring

private def mode (ξ s : ℝ) : ℂ := Complex.exp (Complex.I * ξ * s)

private theorem mode_smooth (ξ : ℝ) : ContDiff ℝ ∞ (mode ξ) := by
  unfold mode
  exact (contDiff_const.mul smooth_cast).cexp

private theorem mode_cov (a ξ : ℝ) (c : ℂ) :
    covDeriv a (fun s ↦ c * mode ξ s) = fun s ↦ (Complex.I * (↑(ξ+a) : ℂ)) * c * mode ξ s := by
  funext s
  have hd := ((Complex.hasDerivAt_exp (Complex.I * ξ * s)).comp s
    ((deriv_cast s).const_mul (Complex.I * ξ))).const_mul c
  unfold covDeriv mode
  have e := hd.deriv
  dsimp only [Function.comp_def] at e
  rw [e]
  push_cast; ring

private theorem mode_shift (a ξ s h : ℝ) :
    wave a (mode ξ) s h = mode ξ s *
      ((↑(Real.cos ((ξ+a)*h)) : ℂ) + ↑(Real.sin ((ξ+a)*h))*Complex.I) := by
  rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]
  simp only [wave, mode, ← Complex.exp_add]
  push_cast
  congr 1
  ring

private theorem mode_pair (a ξ s h : ℝ) :
    evenWave a (mode ξ) s h = 2 * (↑(Real.cos ((ξ+a)*h)) : ℂ) * mode ξ s := by
  simp only [evenWave_eq, mode_shift, mul_neg, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]; ring

theorem logOperator_exp {ℓ : ℝ} (hℓ : 0 < ℓ) (𝔞 ξ : ℝ) (s : ℝ) :
    logOperator ℓ 𝔞 (fun s ↦ Complex.exp (Complex.I * ξ * s)) s =
      ((-2 * cosIntegral (ℓ * |ξ + 𝔞| / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * ξ * s) := by
  let c := |ξ+𝔞|
  have he (h : ℝ) : Real.cos ((ξ+𝔞)*h) = Real.cos (c*h) := by
    rcases le_total 0 (ξ+𝔞) with h₁ | h₁
    · rw [show c = _ from abs_of_nonneg h₁]
    · rw [show c = _ from abs_of_nonpos h₁, neg_mul, Real.cos_neg]
  change logOperator ℓ 𝔞 (mode ξ) s = _ * mode ξ s
  have hi : logOperator ℓ 𝔞 (mode ξ) s = (-2 : ℂ) * (↑(∫ h in (0 : ℝ)..ℓ/2, (1 - Real.cos (c*h))/h) : ℂ) * mode ξ s := by
    rw [logOperator, ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro h _
    change logIntegrand 𝔞 (mode ξ) s h = _
    rw [logIntegrand, mode_pair, he]
    push_cast; ring
  rw [hi, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
  suffices (∫ h in (0 : ℝ)..ℓ/2, (1 - Real.cos (c*h))/h) = cosIntegral (ℓ*c/2) by rw [this]
  by_cases hc : c = 0
  · simp [hc, cosIntegral]
  unfold cosIntegral
  have e := intervalIntegral.smul_integral_comp_mul_left
    (f := fun q ↦ (1-Real.cos q)/q) (a := 0) (b := ℓ/2) c
  simp only [smul_eq_mul, mul_zero] at e
  rw [show ℓ*c/2 = c*(ℓ/2) by ring, ← e, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_ae
  exact .of_forall fun h hh ↦ by
    rw [uIoc_of_le (show 0 ≤ ℓ/2 by positivity)] at hh
    have hn : h ≠ 0 := hh.1.ne'
    field_simp

/-- C2, the multiplier of the flat remainder. -/
theorem flat_multiplier {ℓ : ℝ} (hℓ : 0 < ℓ) (𝔞 ξ : ℝ) (s : ℝ) :
    flatRemainder ℓ 𝔞 (fun s ↦ Complex.exp (Complex.I * ξ * s)) s =
      (((ξ + 𝔞) ^ 2 * flatRho (ℓ * |ξ + 𝔞| / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * ξ * s) := by
  let ζ := ξ+𝔞
  let q := ℓ*ζ/2
  have hd : covDeriv 𝔞 (mode ξ) = fun s ↦ (Complex.I * (ζ : ℂ)) * mode ξ s := by
    funext x
    simpa [ζ] using congrFun (mode_cov 𝔞 ξ 1) x
  have hdd : covDeriv 𝔞 (covDeriv 𝔞 (mode ξ)) = fun s ↦ -(ζ : ℂ)^2 * mode ξ s := by
    rw [hd, mode_cov]
    funext x
    linear_combination (ζ : ℂ)^2 * mode ξ x * Complex.I_sq
  change flatRemainder ℓ 𝔞 (mode ξ) s = _ * mode ξ s
  have ep : wave 𝔞 (mode ξ) s (ℓ/2) = mode ξ s * ((↑(Real.cos q) : ℂ) + ↑(Real.sin q)*Complex.I) := by
    rw [mode_shift, show (ξ+𝔞)*(ℓ/2)=q by dsimp [q, ζ]; ring]
  have en : wave 𝔞 (mode ξ) s (-(ℓ/2)) = mode ξ s * ((↑(Real.cos q) : ℂ) - ↑(Real.sin q)*Complex.I) := by
    rw [mode_shift, show (ξ+𝔞)*(-(ℓ/2)) = -q by dsimp [q, ζ]; ring]
    simp [sub_eq_add_neg]
  have h : flatRemainder ℓ 𝔞 (mode ξ) s = -(ζ : ℂ)^2 * mode ξ s / 2 - (ℓ : ℂ)⁻¹ * (wave 𝔞 (fun x ↦ Complex.I * (ζ : ℂ) * mode ξ x) s (ℓ/2) -
      wave 𝔞 (fun x ↦ Complex.I * (ζ : ℂ) * mode ξ x) s (-(ℓ/2))) +
    2/(ℓ : ℂ)^2*(wave 𝔞 (mode ξ) s (ℓ/2) + wave 𝔞 (mode ξ) s (-(ℓ/2)) - 2*mode ξ s) := by
    have hh := flatRemainder_eq hℓ 𝔞 (mode_smooth ξ) s
    rw [hdd, hd] at hh
    simpa only [wave, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat, mul_neg, ← sub_eq_add_neg] using hh
  have hw (r : ℝ) : wave 𝔞 (fun x ↦ Complex.I * (ζ : ℂ) * mode ξ x) s r = Complex.I * (ζ : ℂ) * wave 𝔞 (mode ξ) s r := by unfold wave; ring
  rw [h, hw, hw, ep, en]
  have hn : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
  have prof : ζ^2 * flatRho (ℓ*|ζ|/2) = -(ζ^2)/2 + 2/ℓ*ζ*Real.sin q + 4/ℓ^2*(Real.cos q - 1) := by
    have e : ζ^2 * flatRho (ℓ*|ζ|/2) = ζ^2 * flatRho q := by
      rcases le_total 0 ζ with hp | hp
      · rw [abs_of_nonneg hp]
      · rw [abs_of_nonpos hp, show ℓ*(-ζ)/2 = -q by dsimp [q]; ring]
        simp [flatRho, Real.sin_neg, Real.cos_neg]
    rw [e]
    by_cases hz : ζ = 0
    · simp [q, hz]
    have hq : q ≠ 0 := div_ne_zero (mul_ne_zero hℓ.ne' hz) (by norm_num)
    rw [flatRho, ite_eq_right hq]
    dsimp [q]; field_simp; ring
  change _ = (↑(ζ^2 * flatRho (ℓ*|ζ|/2)) : ℂ) * mode ξ s
  rw [prof]
  push_cast; field_simp
  ring_nf
  simp [Complex.I_sq]

theorem flat_symbol_bound {ℓ : ℝ} (hℓ : 0 < ℓ) (𝔞 : ℝ) :
    ∃ C : ℝ, ∀ ξ : ℝ, |(ξ + 𝔞) ^ 2 * flatRho (ℓ * |ξ + 𝔞| / 2) + (ξ + 𝔞) ^ 2 / 2| ≤ C * (1 + |ξ|) := by
  refine ⟨6/ℓ*(1+|𝔞|), fun ξ ↦ ?_⟩
  let x := |ξ+𝔞|
  rw [show (ξ+𝔞)^2 * flatRho (ℓ*|ξ+𝔞|/2) + (ξ+𝔞)^2/2 = (ξ+𝔞)^2 * (flatRho (ℓ*|ξ+𝔞|/2) + 1/2) by ring, abs_mul, abs_pow]
  refine (mul_le_mul_of_nonneg_left (abs_flatRho_add_half_le (by positivity)) (by positivity)).trans ?_
  change x^2 * (3/(1+ℓ*x/2)) ≤ _
  have hx : 0 ≤ x := abs_nonneg _
  calc
    _ ≤ 6/ℓ*x := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity)).mpr
      field_simp
      nlinarith
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (abs_add_le ξ 𝔞).trans (by nlinarith [mul_nonneg (abs_nonneg ξ) (abs_nonneg 𝔞)])

private theorem periodic_mul {ℓ : ℝ} {z : ℝ → ℂ} (hz : IsSmoothPeriodic ℓ z) (c : ℂ) :
    IsSmoothPeriodic ℓ (fun s ↦ c*z s) :=
  ⟨contDiff_const.mul hz.smooth, fun s ↦ congrArg (c * ·) (hz.periodic s)⟩

private theorem periodic_cov {ℓ : ℝ} {z : ℝ → ℂ} (hz : IsSmoothPeriodic ℓ z) (a : ℝ) :
    IsSmoothPeriodic ℓ (covDeriv a z) := hz.deriv.add (periodic_mul hz _)

private def halfShift (ℓ : ℝ) (z : ℝ → ℂ) (s : ℝ) : ℂ := z (s+ℓ/2)

private theorem flat_periodic_form {ℓ : ℝ} (hℓ : 0 < ℓ) {z : ℝ → ℂ} (hz : IsSmoothPeriodic ℓ z) (a : ℝ) :
    flatRemainder ℓ a z = fun s ↦ (1/2 : ℂ) * covDeriv a (covDeriv a z) s -
      (2*Complex.I*↑(Real.sin (a*(ℓ/2)))/↑ℓ) * halfShift ℓ (covDeriv a z) s +
      (4*↑(Real.cos (a*(ℓ/2)))/↑ℓ^2) * halfShift ℓ z s - (4/↑ℓ^2) * z s := by
  funext s
  have hp (f : ℝ → ℂ) (hf : Periodic f ℓ) : f (s-ℓ/2) = f (s+ℓ/2) := by
    rw [← show s-ℓ/2+ℓ = s+ℓ/2 by ring, hf]
  rw [flatRemainder_eq hℓ a hz.smooth, hp _ hz.periodic, hp _ (periodic_cov hz a).periodic]
  rw [show Complex.I * (a : ℂ) * ((ℓ : ℂ)/2) = (↑(a*(ℓ/2) : ℝ) : ℂ)*Complex.I by push_cast; ring]
  rw [show -(↑(a*(ℓ/2) : ℝ) * Complex.I) = (-(↑(a*(ℓ/2) : ℝ) : ℂ))*Complex.I by ring]
  simp only [halfShift, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring

attribute [local fun_prop] Complex.continuous_conj

private def pairing (ℓ : ℝ) (z y : ℝ → ℂ) : ℂ := ∫ s in (0 : ℝ)..ℓ, conj (z s) * y s

private theorem pairing_cov {ℓ a : ℝ} {z y : ℝ → ℂ}
    (hz : IsSmoothPeriodic ℓ z) (hy : IsSmoothPeriodic ℓ y) :
    pairing ℓ (covDeriv a z) y = -pairing ℓ z (covDeriv a y) := by
  have hd (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (s : ℝ) := (hf.differentiable (by simp) s).hasDerivAt
  have hc : Continuous (fun s ↦ conj (z s)) := Complex.continuous_conj.comp hz.smooth.continuous
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := ℓ) hc.continuousOn hy.smooth.continuous.continuousOn
    (fun s _ ↦ Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s (hd z hz.smooth s))
    (fun s _ ↦ hd y hy.smooth s)
    ((Complex.continuous_conj.comp hz.deriv.smooth.continuous).intervalIntegrable _ _)
    (hy.deriv.smooth.continuous.intervalIntegrable _ _)
  have hz0 := hz.periodic 0
  have hy0 := hy.periodic 0
  simp at hz0 hy0
  simp [hz0, hy0] at h
  have hcz := hz.deriv.smooth.continuous
  have hcy := hy.deriv.smooth.continuous
  have hyc := hy.smooth.continuous
  unfold pairing covDeriv
  simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, add_mul, mul_add]
  simp_rw [show ∀ x y : ℂ, (-Complex.I * (a : ℂ) * x) * y = -(Complex.I * (a : ℂ)) * (x*y) by intros; ring,
    show ∀ x y : ℂ, x * (Complex.I * (a : ℂ) * y) = (Complex.I * (a : ℂ)) * (x*y) by intros; ring]
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only
    [intervalIntegral.integral_add, intervalIntegral.integral_const_mul]
  linear_combination h

private theorem pairing_shift {ℓ : ℝ} {z y : ℝ → ℂ}
    (hz : IsSmoothPeriodic ℓ z) (hy : IsSmoothPeriodic ℓ y) :
    pairing ℓ (halfShift ℓ z) y = pairing ℓ z (halfShift ℓ y) := by
  let f (s : ℝ) := conj (z s) * y (s+ℓ/2)
  have hp : Periodic f ℓ := fun s ↦ by
    simp [f, hz.periodic s, add_right_comm s ℓ (ℓ/2), hy.periodic (s+ℓ/2)]
  have he (s : ℝ) : f (s+ℓ/2) = conj (halfShift ℓ z s) * y s := by
    simp [f, halfShift, show s+ℓ/2+ℓ/2 = s+ℓ by ring, hy.periodic s]
  unfold pairing
  simp_rw [← he, intervalIntegral.integral_comp_add_right, zero_add]
  simpa only [zero_add, add_comm (ℓ/2) ℓ, f, halfShift] using hp.intervalIntegral_add_eq (ℓ/2) 0

/-- Symmetry of the flat remainder on smooth periodic functions. -/
theorem flatRemainder_symm {ℓ : ℝ} (hℓ : 0 < ℓ) (𝔞 : ℝ) {z y : ℝ → ℂ} (hz : IsSmoothPeriodic ℓ z) (hy : IsSmoothPeriodic ℓ y) :
    ∫ s in (0 : ℝ)..ℓ, (conj (flatRemainder ℓ 𝔞 z s) * y s) = ∫ s in (0 : ℝ)..ℓ, (conj (z s) * flatRemainder ℓ 𝔞 y s) := by
  have hc (z : ℝ → ℂ) :
      covDeriv 𝔞 (halfShift ℓ z) = halfShift ℓ (covDeriv 𝔞 z) := by
    funext s
    unfold covDeriv halfShift
    exact congrArg (· + Complex.I * (𝔞 : ℂ) * z (s+ℓ/2)) (deriv_comp_add_const z (ℓ/2) s)
  change pairing ℓ (flatRemainder ℓ 𝔞 z) y = pairing ℓ z (flatRemainder ℓ 𝔞 y)
  rw [flat_periodic_form hℓ hz, flat_periodic_form hℓ hy]
  have h₁ := pairing_cov (a := 𝔞) (periodic_cov hz 𝔞) hy
  rw [pairing_cov hz (periodic_cov hy 𝔞), neg_neg] at h₁
  have h₂ := pairing_shift (periodic_cov hz 𝔞) hy
  have hys : IsSmoothPeriodic ℓ (halfShift ℓ y) := hy.translate (ℓ/2)
  rw [pairing_cov hz hys, hc y] at h₂
  have h₃ := pairing_shift hz hy
  unfold pairing at *
  simp only [map_add, map_sub, map_mul, map_div₀, map_pow, map_ofNat, map_one,
    Complex.conj_I, Complex.conj_ofReal, add_mul, sub_mul, mul_add, mul_sub]
  have hz₁ := (periodic_cov hz 𝔞).smooth.continuous
  have hz₂ := (periodic_cov (periodic_cov hz 𝔞) 𝔞).smooth.continuous
  have hy₁ := (periodic_cov hy 𝔞).smooth.continuous
  have hy₂ := (periodic_cov (periodic_cov hy 𝔞) 𝔞).smooth.continuous
  have hz₀ := hz.smooth.continuous
  have hy₀ := hy.smooth.continuous
  simp only [halfShift] at *
  simp_rw [show ∀ c v w : ℂ, c*v*w = c*(v*w) by intros; ring, show ∀ c v w : ℂ, v*(c*w) = c*(v*w) by intros; ring]
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only
    [intervalIntegral.integral_add, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul]
  rw [h₁, h₂, h₃]; ring

private theorem circleNorm_mul {ℓ : ℝ} {z : ℝ → ℂ} (hz : IsSmoothPeriodic ℓ z) (c : ℂ) (m : ℕ) :
    circleNorm ℓ m (fun s ↦ c*z s) = ‖c‖ * circleNorm ℓ m z := by
  unfold circleNorm
  have he (q : ℕ) : iteratedDeriv q (fun s ↦ c*z s) = fun s ↦ c * iteratedDeriv q z s := by
    funext s
    exact iteratedDeriv_const_smul (hz.smooth.contDiffAt.of_le (by simp)) c
  simp_rw [he, norm_mul, mul_pow, intervalIntegral.integral_const_mul, ← Finset.mul_sum,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- The flat remainder maps the circle norm of order `m+2` to order `m`. -/
theorem flatRemainder_bound {ℓ : ℝ} (hℓ : 0 < ℓ) (𝔞 : ℝ) (m : ℕ) : ∃ C : ℝ, ∀ {z : ℝ → ℂ}, IsSmoothPeriodic ℓ z →
    IsSmoothPeriodic ℓ (flatRemainder ℓ 𝔞 z) ∧ circleNorm ℓ m (flatRemainder ℓ 𝔞 z) ≤ C * circleNorm ℓ (m + 2) z := by
  let c : ℂ := -(2*Complex.I*↑(Real.sin (𝔞*(ℓ/2)))/↑ℓ)
  let e : ℂ := 4*↑(Real.cos (𝔞*(ℓ/2)))/↑ℓ^2
  let f : ℂ := -(4/↑ℓ^2)
  let K := 1 + ‖Complex.I * (𝔞 : ℂ)‖
  refine ⟨‖(1/2 : ℂ)‖*K^2 + ‖c‖*K + ‖e‖ + ‖f‖, ?_⟩
  intro z hz
  have hd {w : ℝ → ℂ} (hw : IsSmoothPeriodic ℓ w) (n : ℕ) :
      circleNorm ℓ n (covDeriv 𝔞 w) ≤ K * circleNorm ℓ (n+1) w := by
    apply (circleNorm_add_le hℓ.le hw.deriv (periodic_mul hw (Complex.I * 𝔞)) n).trans
    rw [circleNorm_mul hw]
    dsimp [K]
    rw [add_mul, one_mul]
    exact add_le_add (circleNorm_deriv_le (f := w) hℓ.le n)
      (mul_le_mul_of_nonneg_left (circleNorm_mono hℓ.le (by omega)) (norm_nonneg _))
  have p := periodic_cov hz 𝔞
  have p₁ := periodic_mul (periodic_cov p 𝔞) (1/2)
  have p₂ := periodic_mul (p.translate (ℓ/2)) c
  have p₃ := periodic_mul (hz.translate (ℓ/2)) e
  have p₄ := periodic_mul hz f
  let z₁ (s : ℝ) := (1/2 : ℂ)*covDeriv 𝔞 (covDeriv 𝔞 z) s
  let z₂ (s : ℝ) := c*halfShift ℓ (covDeriv 𝔞 z) s
  let z₃ (s : ℝ) := e*halfShift ℓ z s
  let z₄ (s : ℝ) := f*z s
  have he : flatRemainder ℓ 𝔞 z = z₁ + z₂ + z₃ + z₄ := by
    rw [flat_periodic_form hℓ hz]
    funext s
    simp only [z₁, z₂, z₃, z₄, Pi.add_apply, c, e, f]; ring
  rw [he]
  refine ⟨((p₁.add p₂).add p₃).add p₄, ?_⟩
  calc
    _ ≤ ((circleNorm ℓ m z₁ + circleNorm ℓ m z₂) + circleNorm ℓ m z₃) + circleNorm ℓ m z₄ :=
      (circleNorm_add_le hℓ.le ((p₁.add p₂).add p₃) p₄ m).trans (add_le_add
        ((circleNorm_add_le hℓ.le (p₁.add p₂) p₃ m).trans
          (add_le_add (circleNorm_add_le hℓ.le p₁ p₂ m) le_rfl)) le_rfl)
    _ ≤ _ := by
      dsimp only [z₁, z₂, z₃, z₄, halfShift]
      rw [circleNorm_mul (periodic_cov p 𝔞), circleNorm_mul (p.translate _), circleNorm_mul (hz.translate _),
        circleNorm_mul hz, circleNorm_translate p, circleNorm_translate hz]
      have hK : 0 ≤ K := by dsimp [K]; positivity
      have hdd := (hd p m).trans (mul_le_mul_of_nonneg_left (hd hz (m+1)) hK)
      have hd' := (hd hz m).trans (mul_le_mul_of_nonneg_left
        (circleNorm_mono hℓ.le (f := z) (show m+1 ≤ m+2 by omega)) hK)
      have hm := circleNorm_mono hℓ.le (f := z) (show m ≤ m+2 by omega)
      simp only [add_mul, pow_two, mul_assoc]
      exact add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left hdd (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hd' (norm_nonneg _)))
        (mul_le_mul_of_nonneg_left hm (norm_nonneg _)))
        (mul_le_mul_of_nonneg_left hm (norm_nonneg _))

end GPFilament
