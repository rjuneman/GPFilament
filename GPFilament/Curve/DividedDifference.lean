/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Basic.Flow
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Divided differences of a curve -/

@[expose] public section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace Matrix Interval

noncomputable section

namespace GPFilament

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation:74 v:74 " ×ₑ " w:75 => WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp w)

namespace Field

theorem smooth_deriv {f : ℝ → ℝ³} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  ContDiff.deriv' (n := ∞) (by simpa using hf)

/-- The average of the derivative along the offset segment. -/
def average (f : ℝ → ℝ³) (n : ℕ) (s h : ℝ) : ℝ³ :=
  ∫ r in (0 : ℝ)..1, r^n • f (s+r*h)

theorem average_smooth {f : ℝ → ℝ³} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (uncurry (average f n)) :=
  ContDiff.parametric_intervalIntegral
    (by fun_prop : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ ↦ p.2^n • f (p.1.1 + p.2*p.1.2)))

theorem average_deriv {f : ℝ → ℝ³} (hf : ContDiff ℝ ∞ f) (n : ℕ) (s h : ℝ) :
    HasDerivAt (average f n s) (average (deriv f) (n+1) s h) h := by
  let G (h r : ℝ) := r^n • f (s+r*h)
  have hd (t r : ℝ) : HasDerivAt (G · r) (r^(n+1) • deriv f (s+r*t)) t := by
    have hl := ((hasDerivAt_id t).const_mul r).const_add s
    have hh := ((hf.differentiable (by simp) (s+r*t)).hasDerivAt.scomp t hl).const_smul (r^n)
    convert hh using 1
    · rfl
    · simp [pow_succ, smul_smul]
  have hc : Continuous (uncurry G) := by unfold G uncurry; fun_prop
  have hc' : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ (G · p.2) p.1) := by
    simp_rw [(hd _ _).hasFDerivAt.fderiv]
    have hf' := (smooth_deriv hf).continuous
    exact (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ³).continuous.comp (by fun_prop)
  have hh := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume)
    (a := 0) (b := 1) (univ_mem (f := 𝓝 h)) hc.continuousOn
    (fun r _ t _ ↦ (hd t r).differentiableAt.differentiableWithinAt) hc'.continuousOn
  convert hh.hasDerivAt using 1
  · rfl
  · let E := ContinuousLinearMap.apply ℝ ℝ³ (1 : ℝ)
    change _ = E (∫ r in (0 : ℝ)..1, fderiv ℝ (G · r) h)
    have hi : IntervalIntegrable (fun r ↦ fderiv ℝ (G · r) h) volume 0 1 :=
      (hc'.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    rw [← E.intervalIntegral_comp_comm hi]
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only
    rw [(hd h r).hasFDerivAt.fderiv]
    simp [E]

theorem average_zero {f : ℝ → ℝ³} (s : ℝ) : average f 0 s 0 = f s := by simp [average]

theorem average_one_zero {f : ℝ → ℝ³} (s : ℝ) : average f 1 s 0 = (1/2 : ℝ) • f s := by
  simp [average, intervalIntegral.integral_smul_const, integral_id]

theorem sub_eq_average {f : ℝ → ℝ³} (hf : ContDiff ℝ ∞ f) (s h : ℝ) :
    h • average (deriv f) 0 s h = f (s+h) - f s := by
  have hd (r : ℝ) : HasDerivAt (fun r ↦ f (s+r*h)) (h • deriv f (s+r*h)) r := by
    have hl := ((hasDerivAt_id r).mul_const h).const_add s
    simpa [Function.comp_def] using (hf.differentiable (by simp) _).hasDerivAt.scomp r hl
  simp only [average, pow_zero, one_smul]
  rw [← intervalIntegral.integral_smul]
  have hf' := (smooth_deriv hf).continuous
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hd r)
    ((by fun_prop :
      Continuous (fun r ↦ h • deriv f (s + r*h))).intervalIntegrable _ _)]
  simp

end Field

/-- The divided difference, extended at zero by averaging the derivative. -/
def dividedDiff (c : ℝ → ℝ³) (s h : ℝ) : ℝ³ := ∫ r in (0 : ℝ)..1, deriv c (s + r * h)

/-- The offset derivative of the divided difference. -/
def dividedDiffDeriv (c : ℝ → ℝ³) (s h : ℝ) : ℝ³ := ∫ r in (0 : ℝ)..1, r • deriv (deriv c) (s + r * h)

theorem dividedDiff_eq {c : ℝ → ℝ³} (hc : ContDiff ℝ ∞ c) (s h : ℝ) :
    h • dividedDiff c s h = c (s + h) - c s := by
  simpa [Field.average, dividedDiff] using Field.sub_eq_average hc s h

theorem hasDerivAt_dividedDiff {c : ℝ → ℝ³} (hc : ContDiff ℝ ∞ c) (s h : ℝ) :
    HasDerivAt (dividedDiff c s) (dividedDiffDeriv c s h) h := by
  have e : Field.average (deriv c) 0 s = dividedDiff c s := by funext x; simp [Field.average, dividedDiff]
  simpa [e, Field.average, dividedDiffDeriv] using Field.average_deriv (Field.smooth_deriv hc) 0 s h

/-- The desingularized numerator of the finite-part field. -/
def fieldNumerator (c : ℝ → ℝ³) (s h : ℝ) : ℝ³ :=
  (‖dividedDiff c s h‖ ^ 3)⁻¹ • (dividedDiff c s h ×ₑ dividedDiffDeriv c s h)

/-- The variation of the desingularized numerator. -/
def fieldVariation (c X : ℝ → ℝ³) (s h : ℝ) : ℝ³ :=
  (‖dividedDiff c s h‖ ^ 3)⁻¹ •
    (dividedDiff X s h ×ₑ dividedDiffDeriv c s h + dividedDiff c s h ×ₑ dividedDiffDeriv X s h)
    - (3 * ⟪dividedDiff c s h, dividedDiff X s h⟫_ℝ * (‖dividedDiff c s h‖ ^ 5)⁻¹) •
      (dividedDiff c s h ×ₑ dividedDiffDeriv c s h)

namespace Field

theorem diff_smooth {c : ℝ → ℝ³} (hc : ContDiff ℝ ∞ c) : ContDiff ℝ ∞ (uncurry (dividedDiff c)) := by
  rw [show dividedDiff c = average (deriv c) 0 by funext s h; simp [dividedDiff, average] ]
  exact average_smooth (smooth_deriv hc) 0

theorem diffDeriv_smooth {c : ℝ → ℝ³} (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ (uncurry (dividedDiffDeriv c)) := by
  rw [show dividedDiffDeriv c = average (deriv (deriv c)) 1 by funext s h; simp [dividedDiffDeriv, average] ]
  exact average_smooth (smooth_deriv (smooth_deriv hc)) 1

@[simp] theorem diff_zero (c : ℝ → ℝ³) (s : ℝ) : dividedDiff c s 0 = deriv c s :=
  by simp [dividedDiff]

@[simp] theorem diffDeriv_zero (c : ℝ → ℝ³) (s : ℝ) :
    dividedDiffDeriv c s 0 = (1/2 : ℝ) • deriv (deriv c) s := by
  simp [dividedDiffDeriv, intervalIntegral.integral_smul_const, integral_id]

theorem deriv_eq {c : ℝ → ℝ³} (hc : ContDiff ℝ ∞ c) (s h : ℝ) :
    deriv c (s+h) = dividedDiff c s h + h • dividedDiffDeriv c s h := by
  have hd := (hasDerivAt_id h).smul (hasDerivAt_dividedDiff hc s h)
  have he := ((hc.differentiable (by simp) (s+h)).hasDerivAt.scomp h
    ((hasDerivAt_id h).const_add s)).sub_const (c s)
  have e : (fun r ↦ r • dividedDiff c s r) = fun r ↦ c (s+r) - c s := funext (dividedDiff_eq hc s)
  change HasDerivAt (fun r ↦ c (s+r) - c s) _ h at he
  rw [← e] at he
  simpa [add_comm] using he.unique hd

end Field

end GPFilament
