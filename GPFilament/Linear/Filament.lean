/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.PhaseForm
public import GPFilament.Linear.ExteriorGeometry
public import GPFilament.Linear.DiscPhase
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Static data and energies of a single filament -/

@[expose] public noncomputable section

open MeasureTheory Set Function
open scoped ContDiff InnerProductSpace Matrix Real

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The data of a background with one filament, in the variables `X = x/ε` and the slow time `t`. The curve `γ` and its frame are physical. In the tube
`V = e^{iΘ} v` in the coordinates `(s, y)`, `X = ε⁻¹ γ(s, t) + y₁ e₁ + y₂ e₂`. -/
structure FilamentData where
  (L T ε d r₁ : ℝ)
  (γ e₁ e₂ : ℝ → ℝ → ℝ³)
  (Θ : ℝ → ℝ² → ℝ → ℝ)
  (v : ℝ → ℝ² → ℝ → ℂ)
  (V : ℝ³ → ℝ → ℂ)
  (Y : ℝ³ → ℝ → ℝ³)
  (θ : ℝ³ → ℝ → ℝ)

namespace FilamentData

variable (B : FilamentData) (t : ℝ)

/-- The small parameter in front of `∂_t`. -/
def c : ℝ := B.ε ^ 2 * |Real.log B.ε|
/-- The filament in the variables `X`. -/
def curve (s : ℝ) : ℝ³ := B.ε⁻¹ • B.γ s t
/-- The point with the coordinates `(s, y)`. -/
def point (s : ℝ) (y : ℝ²) : ℝ³ := tubePoint (B.curve t) (B.e₁ · t) (B.e₂ · t) s y
/-- The distance to the filament. -/
def dist (x : ℝ³) : ℝ := Metric.infDist x (range (B.curve t))
/-- The radius where the tube norms end. -/
def R : ℝ := 4 * B.d / B.ε
/-- The unit tangent at the parameter `s`. -/
def tangent (s : ℝ) : ℝ³ := framedTangent (speed B.γ t / B.ε) (B.curve t) s
/-- The radial cutoff: `0` for `r ≤ r₁`, `1` for `r ≥ 2 r₁`. -/
def cut (r : ℝ) : ℝ := Real.smoothTransition ((r ^ 2 / B.r₁ ^ 2 - 1) / 3)
/-- The coefficient `s` of (`linear-eq-defects`). -/
def sDefect (x : ℝ³) : ℝ := 2 * residualImag B.c B.T B.V x t - B.c * densityMotion B.T B.V B.Y B.θ x t
/-- The coefficient `e` of (`linear-eq-defects`). -/
def eDefect (x : ℝ³) : ℝ := -B.c * phaseMotion B.T B.V B.Y B.θ x t - residualReal B.c B.T B.V x t

/-- The field `η` of a perturbation in the normal discs: `i W ψ` for `r ≥ 2 r₁`, and `e^{-iΘ} h` for `r ≤ r₁`. -/
def reduced (w : ℝ → ℝ) (h : ℝ³ → ℂ) (s : ℝ) (y : ℝ²) : ℂ :=
  (((1 - B.cut ‖y‖ : ℝ) : ℂ) + (B.cut ‖y‖ : ℂ) * (GLSolvability.vortex w y / B.v s y t)) * Complex.exp (-Complex.I * B.Θ s y t) * h (B.point t s y)

/-- The energy of a perturbation transverse to the filament, `𝒩_*`. -/
def transverseEnergy (w : ℝ → ℝ) (h : ℝ³ → ℂ) : ℝ :=
  B.ε⁻¹ * (∫ s in (0 : ℝ)..B.L, splitEnergy w B.R (B.reduced t w h s))
    + ∫ x in {x | B.R ≤ B.dist t x}, ‖B.V x t‖ ^ 2 * (‖fderiv ℝ (quotient (B.V · t) h) x‖ ^ 2 + ‖B.V x t‖ ^ 2 * (quotient (B.V · t) h x).im ^ 2)

/-- The square of the tangential derivative in the form, over the part `A` of the normal discs. -/
def longFormOn (A : Set ℝ²) (h : ℝ³ → ℂ) : ℝ :=
  B.ε⁻¹ * ∫ s in (0 : ℝ)..B.L, ∫ y in A, speed B.γ t * tubeFactor (speed B.γ t / B.ε) (B.curve t) (B.e₁ · t) (B.e₂ · t) s y *
    ((1 - B.cut ‖y‖) * ‖fderiv ℝ h (B.point t s y) (B.tangent t s)‖ ^ 2
      + B.cut ‖y‖ * (‖B.V (B.point t s y) t‖ ^ 2 * ‖fderiv ℝ (quotient (B.V · t) h) (B.point t s y) (B.tangent t s)‖ ^ 2))

/-- The square of the tangential derivative over the tube of radius `R = 4 d/ε`, and over its outer part `R/4 ≤ r < R`. -/
def longForm (h : ℝ³ → ℂ) : ℝ := B.longFormOn t (Metric.ball 0 B.R) h
def farForm (h : ℝ³ → ℂ) : ℝ := B.longFormOn t (Metric.ball 0 B.R \ Metric.ball 0 (B.R / 4)) h

/-- The square of the auxiliary norm `𝒳`. -/
def auxEnergy (w : ℝ → ℝ) (h : ℝ³ → ℂ) : ℝ := B.transverseEnergy t w h + B.longForm t h + B.c ^ 2 * ∫ x, ‖h x‖ ^ 2

/-- The fixed-core measurements of the translations. -/
def coreMoment (w χ : ℝ → ℝ) (h : ℝ³ → ℂ) (j : Fin 2) (s : ℝ) : ℝ := cutoffMoment w χ B.R (B.reduced t w h s) j

end FilamentData

/-- The properties of the background at one time that the static estimates use. `K` bounds everything that is not small. -/
structure IsStaticBackground (w : ℝ → ℝ) (K : ℝ) (B : FilamentData) (t : ℝ) : Prop where
  scales : 0 < B.L ∧ B.L ≤ K ∧ 0 < B.T ∧ 0 < B.ε ∧ 0 < B.d ∧ 1 ≤ B.r₁ ∧ B.r₁ ≤ K ∧ 8 * B.r₁ ≤ B.R ∧ t ∈ Icc 0 B.T
  data : IsMovingData B.T B.V B.Y B.θ
  tube : IsControlledTube K B.L (8 * B.d / B.ε) (speed B.γ t / B.ε) (B.curve t) (B.e₁ · t) (B.e₂ · t)
  speed_mem : speed B.γ t ∈ Icc K⁻¹ K
  curvature (s : ℝ) : ‖normalCurvature (speed B.γ t / B.ε) (B.curve t) (B.e₁ · t) (B.e₂ · t) s‖ ≤ K * B.ε
  connection (s : ℝ) : |frameConnection (B.e₁ · t) (B.e₂ · t) s| ≤ K
  smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ² ↦ B.Θ p.1 p.2 t) (univ ×ˢ Metric.ball 0 (8 * B.d / B.ε)) ∧
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ² ↦ B.v p.1 p.2 t) (univ ×ˢ Metric.ball 0 (8 * B.d / B.ε))
  field (s : ℝ) : ∀ y ∈ Metric.ball (0 : ℝ²) (8 * B.d / B.ε), B.V (B.point t s y) t = Complex.exp (Complex.I * B.Θ s y t) * B.v s y t
  /- the core -/
  core (s : ℝ) : ∀ y ∈ Metric.closedBall (0 : ℝ²) (2 * B.r₁), ‖B.v s y t - GLSolvability.vortex w y‖ ≤ B.ε ^ (7 / 8 : ℝ) ∧
    ‖fderiv ℝ (fun y ↦ B.v s y t - GLSolvability.vortex w y) y‖ ≤ B.ε ^ (7 / 8 : ℝ) ∧ ‖deriv (fun s ↦ B.v s y t) s‖ ≤ K
  corePhase (s : ℝ) : ∀ y ∈ Metric.closedBall (0 : ℝ²) (2 * B.r₁), ‖fderiv ℝ (fun y ↦ B.Θ s y t) y‖ ≤ B.ε ^ (7 / 8 : ℝ) ∧ |deriv (fun s ↦ B.Θ s y t) s| ≤ K
  velocity (x : ℝ³) : B.c * ‖B.Y x t‖ ≤ B.ε ^ (7 / 8 : ℝ)
  gauge (x : ℝ³) : B.dist t x ≤ 2 * B.r₁ → B.c * |B.θ x t| ≤ B.ε ^ (7 / 8 : ℝ)
  /- the tube outside the core -/
  modulus (s : ℝ) : ∀ y ∈ Metric.ball (0 : ℝ²) (8 * B.d / B.ε), B.r₁ ≤ ‖y‖ → |‖B.v s y t‖ / w ‖y‖ - 1| ≤ B.ε ^ (3 / 4 : ℝ)
  slope (s : ℝ) : ∀ y ∈ Metric.ball (0 : ℝ²) (8 * B.d / B.ε), B.r₁ ≤ ‖y‖ → ∀ u : ℝ²,
    |modulusSlope (B.V · t) (B.point t s y) (u 0 • B.e₁ s t + u 1 • B.e₂ s t) - logDeriv w ‖y‖ * (⟪y, u⟫_ℝ / ‖y‖)| ≤ B.ε ^ (7 / 8 : ℝ) * ‖u‖
  longDrift (s : ℝ) : ∀ y ∈ Metric.ball (0 : ℝ²) (8 * B.d / B.ε), B.r₁ ≤ ‖y‖ →
    |phaseDrift B.c (B.V · t) (B.Y · t) (B.point t s y) (B.tangent t s)| ≤ B.ε ^ (7 / 8 : ℝ)
  drift (s : ℝ) : ∀ y ∈ Metric.ball (0 : ℝ²) (8 * B.d / B.ε), B.r₁ ≤ ‖y‖ → ∀ u : ℝ²,
    |phaseDrift B.c (B.V · t) (B.Y · t) (B.point t s y) (u 0 • B.e₁ s t + u 1 • B.e₂ s t) - 2 * (⟪!₂[-y 1, y 0], u⟫_ℝ / ‖y‖ ^ 2)| ≤ B.ε ^ (3 / 4 : ℝ) * ‖u‖
  defects (x : ℝ³) : B.r₁ ≤ B.dist t x → |B.sDefect t x| ≤ K * B.c ∧ (B.dist t x < 8 * B.d / B.ε → |B.eDefect t x| ≤ K * B.c / B.dist t x)
  /- the exterior -/
  outside (x : ℝ³) : B.R ≤ B.dist t x → ‖B.V x t‖ ∈ Icc (1 / 2) 2 ∧ ∀ u : ℝ³, |phaseDrift B.c (B.V · t) (B.Y · t) x u| ≤ B.ε ^ (3 / 4 : ℝ) * ‖u‖
  outsideDefect : ∃ g : ℝ³ → ℝ, (∀ x, 0 ≤ g x) ∧ Measurable g ∧ (∀ x, B.R ≤ B.dist t x → |B.eDefect t x| ≤ g x + K * B.c ^ 2) ∧
    Integrable (fun x ↦ g x ^ (3 / 2 : ℝ)) ∧ ∫ x, g x ^ (3 / 2 : ℝ) ≤ B.ε ^ (1 / 8 : ℝ)

end GPFilament

end
