/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff ComplexConjugate Interval

noncomputable section

namespace GPFilament

/-- The covariant derivative `D z = z' + i 𝔞 z`. -/
def covDeriv (𝔞 : ℝ) (z : ℝ → ℂ) (s : ℝ) : ℂ := deriv z s + Complex.I * 𝔞 * z s

private def wave (a : ℝ) (z : ℝ → ℂ) (s h : ℝ) : ℂ := Complex.exp (Complex.I * a * h) * z (s + h)

private def evenWave (a : ℝ) (z : ℝ → ℂ) (s h : ℝ) : ℂ := wave a z s h + Complex.exp (-(Complex.I * a * h)) * z (s - h)

private theorem evenWave_eq (a : ℝ) (z : ℝ → ℂ) (s h : ℝ) :
    evenWave a z s h = wave a z s h + wave a z s (-h) := by
  simp [evenWave, wave, sub_eq_add_neg, mul_neg]

private def logIntegrand (a : ℝ) (z : ℝ → ℂ) (s h : ℝ) : ℂ := (h : ℂ)⁻¹ * (evenWave a z s h - 2*z s)

/-- The numerator of the flat operator at offset `h`. -/
def flatNumerator (𝔞 : ℝ) (z : ℝ → ℂ) (s h : ℝ) : ℂ := z s - Complex.exp (Complex.I * 𝔞 * h) * (z (s + h) - h * covDeriv 𝔞 z (s + h)) -
    (h : ℂ) ^ 2 / 2 * covDeriv 𝔞 (covDeriv 𝔞 z) s

private theorem smooth_division {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ∃ g : ℝ → ℂ, ContDiff ℝ ∞ g ∧ (∀ x, f x - f 0 = (x : ℂ) * g x) ∧ g 0 = deriv f 0 := by
  have hd := ContDiff.deriv' (n := ∞) (by simpa using hf)
  refine ⟨fun x ↦ ∫ t in (0 : ℝ)..1, deriv f (x*t), ?_, ?_, by simp⟩
  · exact ContDiff.parametric_intervalIntegral (hd.comp
      (by fun_prop : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ p.1*p.2)))
  · intro x
    have h (t : ℝ) : HasDerivAt (fun t ↦ f (x*t)) ((x : ℂ) * deriv f (x*t)) t := by
      convert ((hf.differentiable (by simp) _).hasDerivAt.scomp t ((hasDerivAt_id t).const_mul x)) using 1
      · rfl
      · rw [mul_one, Complex.real_smul]
        rfl
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ h t)
        ((by fun_prop : Continuous (fun t ↦ (x : ℂ) * deriv f (x*t))).intervalIntegrable _ _)]
    simp

private theorem cov_smooth {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) (a : ℝ) :
    ContDiff ℝ ∞ (covDeriv a z) :=
  (ContDiff.deriv' (n := ∞) (by simpa using hz)).add (contDiff_const.mul hz)

private theorem smooth_cast : ContDiff ℝ ∞ (fun t : ℝ ↦ (t : ℂ)) := by
  simpa only [← Complex.ofRealCLM_apply] using Complex.ofRealCLM.contDiff

private theorem deriv_cast (t : ℝ) : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 t := by
  rw [show (fun t : ℝ ↦ (t : ℂ)) = Complex.ofRealCLM from funext (fun x ↦ (Complex.ofRealCLM_apply x).symm)]
  exact Complex.ofRealCLM.hasFDerivAt.hasDerivAt

private theorem wave_smooth {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) (a s : ℝ) :
    ContDiff ℝ ∞ (wave a z s) := by
  unfold wave
  exact ((contDiff_const.mul smooth_cast).cexp).mul (hz.comp (contDiff_const.add contDiff_id))

private theorem wave_deriv {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) (a s h : ℝ) :
    HasDerivAt (wave a z s) (wave a (covDeriv a z) s h) h := by
  have hl := (deriv_cast h).const_mul (Complex.I * a)
  have he := Complex.hasDerivAt_exp (Complex.I * a * h) |>.scomp h hl
  have hz' := ((hz.differentiable (by simp) (s+h)).hasDerivAt.scomp h ((hasDerivAt_id h).const_add s))
  convert he.mul hz' using 1
  · rfl
  · simp [wave, covDeriv]
    ring

private theorem even_deriv {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) (a s h : ℝ) :
    HasDerivAt (evenWave a z s) (wave a (covDeriv a z) s h - wave a (covDeriv a z) s (-h)) h := by
  rw [funext (evenWave_eq a z s)]
  convert (wave_deriv hz a s h).add ((wave_deriv hz a s (-h)).scomp h (hasDerivAt_neg h)) using 1
  · rfl
  · simp [sub_eq_add_neg]

private theorem even_second {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) (a s h : ℝ) :
    HasDerivAt (deriv (evenWave a z s)) (evenWave a (covDeriv a (covDeriv a z)) s h) h := by
  rw [funext fun x ↦ (even_deriv hz a s x).deriv]
  convert (wave_deriv (cov_smooth hz a) a s h).sub
    ((wave_deriv (cov_smooth hz a) a s (-h)).scomp h (hasDerivAt_neg h)) using 1
  · rfl
  · rw [evenWave_eq, neg_one_smul, sub_neg_eq_add]

private theorem even_zero (a : ℝ) (z : ℝ → ℂ) (s : ℝ) : evenWave a z s 0 = 2 * z s := by
  simp [evenWave_eq, wave, two_mul]

private theorem regular_parts (a : ℝ) {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) (s : ℝ) :
    ∃ V B L : ℝ → ℂ, ContDiff ℝ ∞ V ∧ Continuous B ∧ Continuous L ∧ V 0 = covDeriv a (covDeriv a z) s ∧
      (∀ h, evenWave a z s h - 2*z s = (h : ℂ)^2 * V h) ∧ (∀ h, deriv (evenWave a z s) h = 2*(h : ℂ)*V h + (h : ℂ)^2*deriv V h) ∧
      (∀ h : ℝ, h ≠ 0 → ((h : ℂ)^3)⁻¹ * (flatNumerator a z s h + flatNumerator a z s (-h)) = B h) ∧
      (∀ h ≠ 0, logIntegrand a (covDeriv a (covDeriv a z)) s h = L h) ∧
      ∀ h, HasDerivAt (fun h ↦ -(V h + (h : ℂ)*deriv V h)/2) (B h - L h/2) h := by
  let W := evenWave a z s
  have hW : ContDiff ℝ ∞ W := by
    rw [show W = wave a z s + wave a z s ∘ Neg.neg from funext (evenWave_eq a z s)]
    exact (wave_smooth hz a s).add ((wave_smooth hz a s).comp contDiff_neg)
  have hW0 : deriv W 0 = 0 := by rw [(even_deriv hz a s 0).deriv]; simp
  obtain ⟨U, hU, hUeq, hU0⟩ := smooth_division hW
  obtain ⟨V, hV, hVeq, _⟩ := smooth_division hU
  obtain ⟨G, hG, hGeq, _⟩ := smooth_division hV
  have e (h : ℝ) : W h - 2*z s = (h : ℂ)^2 * V h := by
    rw [← even_zero a z s]
    change W h - W 0 = _
    have hu := hVeq h
    rw [hU0, hW0, sub_zero] at hu
    rw [hUeq, hu]; ring
  have hV' := ContDiff.deriv' (n := ∞) (by simpa using hV)
  have e' (h : ℝ) : deriv W h = 2*(h : ℂ)*V h + (h : ℂ)^2*deriv V h := by
    have d := (((deriv_cast h).fun_pow 2).mul (hV.differentiable (by simp) h).hasDerivAt).add_const (2*z s)
    have he : W = fun h : ℝ ↦ (h : ℂ)^2*V h + 2*z s := funext fun h ↦ sub_eq_iff_eq_add.mp (e h)
    rw [he]
    simpa only [Pi.mul_apply, Nat.reduceSub, pow_one, mul_one, Nat.cast_ofNat] using d.deriv
  have e'' (h : ℝ) : evenWave a (covDeriv a (covDeriv a z)) s h = 2*V h + 4*(h : ℂ)*deriv V h + (h : ℂ)^2*deriv (deriv V) h := by
    have d := (((deriv_cast h).const_mul 2).mul (hV.differentiable (by simp) h).hasDerivAt).add
      (((deriv_cast h).fun_pow 2).mul (hV'.differentiable (by simp) h).hasDerivAt)
    have dd := (even_second hz a s h).deriv
    change deriv (deriv W) h = _ at dd
    rw [funext e'] at dd
    rw [← dd]
    convert d.deriv using 1
    simp; ring
  have hv0 : V 0 = covDeriv a (covDeriv a z) s := by
    have h := e'' 0
    rw [even_zero] at h
    push_cast at h
    linear_combination -h/2
  let B (h : ℝ) := G h + deriv V h
  let L (h : ℝ) := 2*G h + 4*deriv V h + (h : ℂ)*deriv (deriv V) h
  have hc := (ContDiff.deriv' (n := ∞) (by simpa using hV')).continuous
  refine ⟨V, B, L, hV, hG.continuous.add hV'.continuous, ?_, hv0, e, e', ?_, ?_, ?_⟩
  · unfold L
    fun_prop (disch := assumption)
  · intro h hh
    have hw : flatNumerator a z s h + flatNumerator a z s (-h) = 2*z s - W h + (h : ℂ)*deriv W h - (h : ℂ)^2*V 0 := by
      rw [hv0, (even_deriv hz a s h).deriv]
      simp only [flatNumerator, W, evenWave_eq, wave, Complex.ofReal_neg, mul_neg]; ring
    rw [hw, e', show 2*z s - W h = -(W h - 2*z s) by ring, e]
    unfold B
    have hn : (h : ℂ) ≠ 0 := by exact_mod_cast hh
    field_simp
    linear_combination hGeq h
  · intro h hh
    unfold logIntegrand
    rw [e'', ← hv0]
    unfold L
    have hn : (h : ℂ) ≠ 0 := by exact_mod_cast hh
    field_simp
    linear_combination 2 * hGeq h
  · intro h
    convert (((hV.differentiable (by simp) h).hasDerivAt.add
      ((deriv_cast h).mul (hV'.differentiable (by simp) h).hasDerivAt)).neg.div_const 2) using 1
    unfold B L; ring

private theorem integral_replace {f g : ℝ → ℂ} (h : ∀ x ≠ 0, f x = g x) (a b : ℝ) :
    (∫ x in a..b, f x) = ∫ x in a..b, g x := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [(volume : Measure ℝ).ae_ne (0 : ℝ)] with x hx using fun _ ↦ h x hx

end GPFilament
