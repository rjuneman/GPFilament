/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.Moving
public import GPFilament.Conclusion.NonlinearAlgebra

/-! # Phase and amplitude coefficients of the moving form -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace Laplacian

namespace GPFilament

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e" => fun i : Fin 3 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ³)

/-- Smooth real functions with bounded derivatives of all orders. -/
def IsBoundedSmooth (a : ℝ³ → ℝ) : Prop := ContDiff ℝ ∞ a ∧ ∀ k, ∃ A, ∀ x, ‖iteratedFDeriv ℝ k a x‖ ≤ A

/-- The derivative of the phase of `V` in the direction `v`. -/
def phaseSlope (V : ℝ³ → ℂ) (x v : ℝ³) : ℝ := ⟪Complex.I * V x, fderiv ℝ V x v⟫_ℝ / ‖V x‖ ^ 2

/-- The derivative of `log |V|` in the direction `v`. -/
def modulusSlope (V : ℝ³ → ℂ) (x v : ℝ³) : ℝ := ⟪V x, fderiv ℝ V x v⟫_ℝ / ‖V x‖ ^ 2

/-- The drift `D = 2∇Θ - c Y`, as a function of the direction. -/
def phaseDrift (c : ℝ) (V : ℝ³ → ℂ) (Y : ℝ³ → ℝ³) (x v : ℝ³) : ℝ := 2 * phaseSlope V x v - c * ⟪Y x, v⟫_ℝ

/-- The motion of the phase correction, `D_t Θ - θ` (`D_t^mat α` in the paper). -/
def phaseMotion (T : ℝ) (V : ℝ³ → ℝ → ℂ) (Y : ℝ³ → ℝ → ℝ³) (θ : ℝ³ → ℝ → ℝ) (x : ℝ³) (t : ℝ) : ℝ :=
  ⟪Complex.I * V x t, backgroundDefect T V Y θ x t⟫_ℝ / ‖V x t‖ ^ 2

/-- The change of the density, `k = D_t log ρ² + div Y`. -/
def densityMotion (T : ℝ) (V : ℝ³ → ℝ → ℂ) (Y : ℝ³ → ℝ → ℝ³) (θ : ℝ³ → ℝ → ℝ) (x : ℝ³) (t : ℝ) : ℝ :=
  2 * ⟪V x t, backgroundDefect T V Y θ x t⟫_ℝ / ‖V x t‖ ^ 2 + fieldDivergence (Y · t) x

/-- The two components `r₁`, `r₂` of `𝓡/V`. -/
def residualReal (c T : ℝ) (V : ℝ³ → ℝ → ℂ) (x : ℝ³) (t : ℝ) : ℝ := ⟪V x t, rescaledResidual c T V x t⟫_ℝ / ‖V x t‖ ^ 2
def residualImag (c T : ℝ) (V : ℝ³ → ℝ → ℂ) (x : ℝ³) (t : ℝ) : ℝ := ⟪Complex.I * V x t, rescaledResidual c T V x t⟫_ℝ / ‖V x t‖ ^ 2

/-- The quotient `ψ = h/(i V)`. -/
def quotient (V h : ℝ³ → ℂ) (x : ℝ³) : ℂ := h x / (Complex.I * V x)

/-- The density of the form in phase and amplitude (`linear-eq-fullphaseform`), with `e = -c D_tα - r₁` and `s = 2 r₂ - c k`. -/
def phaseDensity (c T : ℝ) (V : ℝ³ → ℝ → ℂ) (Y : ℝ³ → ℝ → ℝ³) (θ : ℝ³ → ℝ → ℝ) (t : ℝ) (ψ : ℝ³ → ℂ) (x : ℝ³) : ℝ :=
  ‖V x t‖ ^ 2 * (∑ i, ‖fderiv ℝ ψ x (e i)‖ ^ 2 - 2 * (∑ i, phaseDrift c (V · t) (Y · t) x (e i) * (fderiv ℝ ψ x (e i)).re) * (ψ x).im
    + 2 * ‖V x t‖ ^ 2 * (ψ x).im ^ 2 - (2 * residualImag c T V x t - c * densityMotion T V Y θ x t) * ((ψ x).re * (ψ x).im)
    + (-c * phaseMotion T V Y θ x t - residualReal c T V x t) * ‖ψ x‖ ^ 2)

/-- The derivative of a scalar along the motion. -/
def scalarMotion (T : ℝ) (Y : ℝ³ → ℝ → ℝ³) (g : ℝ³ → ℝ → ℝ) (x : ℝ³) (t : ℝ) : ℝ := derivWithin (g x) (Icc 0 T) t + fderiv ℝ (g · t) x (Y x t)

/-- The coefficient `F₀ = c Y_t - 2∇θ + 4 S(Y) ∇Θ`, as a function of the direction. -/
def driftRate (c T : ℝ) (V : ℝ³ → ℝ → ℂ) (Y : ℝ³ → ℝ → ℝ³) (θ : ℝ³ → ℝ → ℝ) (x : ℝ³) (t : ℝ) (v : ℝ³) : ℝ :=
  c * ⟪derivWithin (Y x) (Icc 0 T) t, v⟫_ℝ - 2 * fderiv ℝ (θ · t) x v
    + 2 * ∑ j, (fderiv ℝ (Y · t) x v j + ⟪fderiv ℝ (Y · t) x (e j), v⟫_ℝ) * phaseSlope (V · t) x (e j)

/-- The coefficients `L₀` and `E₀` in the form (`linear-eq-structuredcoefficients`). -/
def mixedRate (c T : ℝ) (V : ℝ³ → ℝ → ℂ) (Y : ℝ³ → ℝ → ℝ³) (θ : ℝ³ → ℝ → ℝ) (x : ℝ³) (t : ℝ) : ℝ :=
  c * scalarMotion T Y (densityMotion T V Y θ) x t + ∑ i, phaseDrift c (V · t) (Y · t) x (e i) * fderiv ℝ (densityMotion T V Y θ · t) x (e i)
    - 2 * scalarMotion T Y (residualImag c T V) x t
    + 2 * ((Δ (phaseMotion T V Y θ · t)) x + 2 * ∑ i, modulusSlope (V · t) x (e i) * fderiv ℝ (phaseMotion T V Y θ · t) x (e i))
    - 4 * ‖V x t‖ ^ 2 * phaseMotion T V Y θ x t
def potentialRate (c T : ℝ) (V : ℝ³ → ℝ → ℂ) (Y : ℝ³ → ℝ → ℝ³) (θ : ℝ³ → ℝ → ℝ) (x : ℝ³) (t : ℝ) : ℝ :=
  -scalarMotion T Y (residualReal c T V) x t - c * scalarMotion T Y (phaseMotion T V Y θ) x t
    - ∑ i, phaseDrift c (V · t) (Y · t) x (e i) * fderiv ℝ (phaseMotion T V Y θ · t) x (e i)

/-- The six terms of the coefficient derivative (`linear-eq-sixterms`). -/
def phaseRateDensity (c T : ℝ) (V : ℝ³ → ℝ → ℂ) (Y : ℝ³ → ℝ → ℝ³) (θ : ℝ³ → ℝ → ℝ) (t : ℝ) (ψ : ℝ³ → ℂ) (x : ℝ³) : ℝ :=
  ‖V x t‖ ^ 2 * (-2 * ∑ i, ∑ j, fderiv ℝ (Y · t) x (e i) j * ⟪fderiv ℝ ψ x (e i), fderiv ℝ ψ x (e j)⟫_ℝ
    + 2 * (∑ i, driftRate c T V Y θ x t (e i) * (fderiv ℝ ψ x (e i)).re) * (ψ x).im + mixedRate c T V Y θ x t * ((ψ x).re * (ψ x).im)
    + potentialRate c T V Y θ x t * ‖ψ x‖ ^ 2 - ∑ i, fderiv ℝ (densityMotion T V Y θ · t) x (e i) * ⟪ψ x, fderiv ℝ ψ x (e i)⟫_ℝ
    + 2 * ‖V x t‖ ^ 2 * (densityMotion T V Y θ x t - fieldDivergence (Y · t) x) * (ψ x).im ^ 2)

end GPFilament
