/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.RelativePhase
public import GPFilament.Inner.LeadingProfileCorrection
public import GPFilament.Approximation.TubeOperator
public import GPFilament.Phase.ProjectionBase

/-! # The inner field and its leading correction -/

@[expose] public noncomputable section

open Set Function GLSolvability
open scoped ContDiff

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- I8: the curvature of a family of curves in the frame. -/
def frameCurvature {P : Type} (lam : P → ℝ) (γ e₁ e₂ : ℝ → P → ℝ³) (v : ℝ × P) : ℝ² := normalCurvature (lam v.2) (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1

/-- I8: the vector `b = log (ℓ/ε) J k + 𝒩` of the leading source, for a family of curves. -/
def frameDrift {P : Type} (L ε : ℝ) (lam : P → ℝ) (γ e₁ e₂ : ℝ → P → ℝ³) (v : ℝ × P) : ℝ² :=
  Real.log (L * lam v.2 / ε) • rotPlane (frameCurvature lam γ e₁ e₂ v) + normalComponents (e₁ · v.2) (e₂ · v.2) v.1 (loopField L (γ · v.2) v.1)

/-- I8: the exponent of the inner field: the axis phase, the relative phase without its values at the core, and the logarithm of the modulus, removed towards the outside. -/
def innerExponent {P : Type} (w : ℝ → ℝ) (ε R : ℝ) (Φ : ℝ → P → ℝ² → ℝ) (β : ℝ → P → ℝ) (v : ℝ × P) (y : ℝ²) : ℂ :=
  Complex.I * ((β v.1 v.2 + phaseCutoff y * (Φ v.1 v.2 (ε • y) - β v.1 v.2) : ℝ) : ℂ) - (((1 - matchingCutoff (R / 2) y) * Real.log (w ‖y‖) : ℝ) : ℂ)

/-- I8: the first inner correction for the leading source, along a family of curves. The matching radius is `R₁ = δ/ε`. -/
def innerCorrection {P : Type} {w : ℝ → ℝ} (hw : IsVortexProfile w) (L ε R₁ : ℝ) (lam : P → ℝ) (γ e₁ e₂ : ℝ → P → ℝ³) (v : ℝ × P) (y : ℝ²) : ℂ :=
  ε * firstCorrection hw R₁ (frameCurvature lam γ e₁ e₂ v) (frameDrift L ε lam γ e₁ e₂ v) y

/-- I8: `𝒯` is the operator of the residual in the tube of a family of curves, with the time `t = a τ`. -/
def IsCurveOperator {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (ε a R T : ℝ) (K : Set P) (γ e₁ e₂ : ℝ → ℝ × P → ℝ³) (𝒯 : TubeCoefficients (ℝ × P)) : Prop :=
  ∀ g : ℝ × (ℝ × P) → ℝ² → ℂ, ContDiffOn ℝ ∞ (uncurry g) ((univ ×ˢ (Icc 0 T ×ˢ K)) ×ˢ Metric.ball 0 R) → ∀ s, ∀ τ ∈ Icc 0 T, ∀ q ∈ K, ∀ y ∈ Metric.ball 0 R,
    tubeResidual ε (a * T) (fun s t ↦ γ s (t / a, q)) (fun s t ↦ e₁ s (t / a, q)) (fun s t ↦ e₂ s (t / a, q)) (fun s y t ↦ g (s, (t / a, q)) y) s y (a * τ) =
      𝒯.apply (Icc 0 T ×ˢ K) g (s, (τ, q)) y + (1 - ‖g (s, (τ, q)) y‖ ^ 2 : ℝ) * g (s, (τ, q)) y

end GPFilament
