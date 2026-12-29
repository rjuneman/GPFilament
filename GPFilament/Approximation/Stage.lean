/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.Symbols

/-!
# The residual of a stage in the tube

The operator of second order in the tube, the factor by which a correction is inserted, and the residual of a stage, in the variables of the core.
-/

@[expose] public section

open Set
open scoped ContDiff InnerProductSpace Laplacian

set_option autoImplicit false

noncomputable section

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The tube at the scale of the core, with parameters in `P` besides the parameter `s` along the filament, and an operator of second order on it:
`Δ_y f + iσ ∂_τ f + a ∂_s² f + Σ_j a₁ⱼ ∂_s ∂_j f + Σ_{j,k} a₂ⱼₖ ∂_j ∂_k f + Σ_l b_l ∂_l f + Σ_j b₁ⱼ ∂_j f`. The directions of the parameters are `∂_s` and `∂_τ`. -/
structure TubeCoefficients (P : Type) where
  (σ : ℝ)
  (τ : P)
  (a : ℝ × P → ℝ² → ℝ)
  (a₁ : Fin 2 → ℝ × P → ℝ² → ℝ)
  (a₂ : Fin 2 → Fin 2 → ℝ × P → ℝ² → ℝ)
  (b : Fin 2 → ℝ × P → ℝ² → ℂ)
  (b₁ : Fin 2 → ℝ × P → ℝ² → ℂ)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The derivative in the parameter along the filament. -/
def alongDeriv (f : ℝ × P → ℝ² → ℂ) (v : ℝ × P) (y : ℝ²) : ℂ := deriv (fun s ↦ f (s, v.2) y) v.1
/-- The derivative in the direction `τ` of the other parameters. -/
def paramDeriv (K : Set P) (τ : P) (f : ℝ × P → ℝ² → ℂ) (v : ℝ × P) (y : ℝ²) : ℂ := fderivWithin ℝ (fun q ↦ f (v.1, q) y) K v.2 τ
/-- The derivative in the variable `y j`. -/
def normalDeriv (j : Fin 2) (f : ℝ × P → ℝ² → ℂ) (v : ℝ × P) (y : ℝ²) : ℂ := fderiv ℝ (f v) y (EuclideanSpace.single j 1)

/-- The operator with the coefficients `𝒯`. -/
def TubeCoefficients.apply (𝒯 : TubeCoefficients P) (K : Set P) (f : ℝ × P → ℝ² → ℂ) (v : ℝ × P) (y : ℝ²) : ℂ :=
  (Δ (f v)) y + Complex.I * 𝒯.σ * paramDeriv K 𝒯.τ f v y + 𝒯.a v y * alongDeriv (alongDeriv f) v y
    + ∑ j, 𝒯.a₁ j v y * alongDeriv (normalDeriv j f) v y + ∑ j, ∑ k, 𝒯.a₂ j k v y * normalDeriv j (normalDeriv k f) v y
    + 𝒯.b 0 v y * alongDeriv f v y + 𝒯.b 1 v y * paramDeriv K 𝒯.τ f v y + ∑ j, 𝒯.b₁ j v y * normalDeriv j f v y

/-- The size of the coefficients: `ε²` for the second derivatives and for the derivatives in the parameters, `ε` for the derivatives in `y`. -/
structure IsSmallOperator (m : ℕ) (G ε : ℝ) (K : Set P) (R : ℝ) (𝒯 : TubeCoefficients P) : Prop where
  time : |𝒯.σ| ≤ 2 * ε ∧ ‖𝒯.τ‖ ≤ 1
  along : IsSymbol m (ε ^ 2 * G) 0 (univ ×ˢ K) (Metric.ball 0 R) 𝒯.a
  mixed : ∀ j, IsSymbol m (ε ^ 2 * G) 1 (univ ×ˢ K) (Metric.ball 0 R) (𝒯.a₁ j)
  normal : ∀ j k, IsSymbol m (ε ^ 2 * G) 2 (univ ×ˢ K) (Metric.ball 0 R) (𝒯.a₂ j k)
  params : ∀ i, IsSymbol m (ε ^ 2 * G) 0 (univ ×ˢ K) (Metric.ball 0 R) (𝒯.b i)
  drift : ∀ j, IsSymbol m (ε * G) 0 (univ ×ˢ K) (Metric.ball 0 R) (𝒯.b₁ j)

/-- The radial cutoff of the core: `1` for `‖y‖ ≤ 1` and `0` for `‖y‖ ≥ 2`. -/
def coreCut (y : ℝ²) : ℝ := Real.smoothTransition ((4 - ‖y‖ ^ 2) / 3)
/-- The part of a correction in the exponent. -/
def logPart (w : ℝ → ℝ) (Ξ : ℝ² → ℂ) (y : ℝ²) : ℂ := (1 - coreCut y : ℝ) * (Ξ y / GLSolvability.vortex w y)
/-- The vortex with the correction `Ξ`: additive in the core, multiplicative outside, equal to `W + Ξ` up to terms of second order. -/
def innerFactor (w : ℝ → ℝ) (Ξ : ℝ² → ℂ) (y : ℝ²) : ℂ := (GLSolvability.vortex w y + coreCut y * Ξ y) * Complex.exp (logPart w Ξ y)

/-- The residual of `e^κ 𝔄(Ξ)` for the operator `𝒯`, divided by the exponential factors. For `‖y‖ ≥ 2` it is `iW (E₁ + iE₂)`. -/
def stageResidual (w : ℝ → ℝ) (𝒯 : TubeCoefficients P) (K : Set P) (κ Ξ : ℝ × P → ℝ² → ℂ) (v : ℝ × P) (y : ℝ²) : ℂ :=
  let g : ℝ × P → ℝ² → ℂ := fun v y ↦ Complex.exp (κ v y) * innerFactor w (Ξ v) y
  (𝒯.apply K g v y + (1 - ‖g v y‖ ^ 2 : ℝ) * g v y) / Complex.exp (κ v y + logPart w (Ξ v) y)

/-- The size of the exponent `κ` of the outer factors and of the corrections `Ξ` in the background. -/
structure IsSmallBackground (w : ℝ → ℝ) (m : ℕ) (G ε : ℝ) (K : Set P) (R : ℝ) (κ Ξ : ℝ × P → ℝ² → ℂ) : Prop where
  smooth : ContDiffOn ℝ ∞ (Function.uncurry κ) ((univ ×ˢ K) ×ˢ Metric.ball 0 R)
  modulus : IsSymbol m (ε * G) (-1) (univ ×ˢ K) (Metric.ball 0 R) (fun v y ↦ (κ v y).re)
  normal : ∀ j, IsSymbol m (ε * G) 0 (univ ×ˢ K) (Metric.ball 0 R) (normalDeriv j κ)
  along : IsSymbol m G 0 (univ ×ˢ K) (Metric.ball 0 R) (alongDeriv κ)
  param : ∀ u, ‖u‖ ≤ 1 → IsSymbol m G 0 (univ ×ˢ K) (Metric.ball 0 R) (paramDeriv K u κ)
  correction : IsFieldSymbol w m (ε * G) 0 (-1) (univ ×ˢ K) R Ξ

/-- The common hypotheses on the parameters and the scales. -/
structure IsStageScale (G ε R : ℝ) (K : Set P) : Prop where
  convex : Convex ℝ K
  unique : UniqueDiffOn ℝ K
  scales : 1 ≤ G ∧ 0 < ε ∧ ε * G ≤ 1 ∧ 20 ≤ R ∧ ε * (1 + R) ≤ G ∧ 1 ≤ G * ε * R ∧ Real.log R ≤ G

/-- The correction of a stage, cut off in the outer half of the tube. -/
def cutProfile (R : ℝ) (Φ : ℝ × P → ℝ² → ℂ) (v : ℝ × P) (y : ℝ²) : ℂ := matchingCutoff (R / 2) y * Φ v y

/-- The data are invariant under a translation `u` along the filament. The exponent `κ` may change by a multiple of `2πi`. -/
def IsStagePeriodic (𝒯 : TubeCoefficients P) (K : Set P) (R u : ℝ) (κ Ξ : ℝ × P → ℝ² → ℂ) : Prop := ∀ s, ∀ q ∈ K, ∀ y ∈ Metric.ball (0 : ℝ²) R,
  𝒯.a (s + u, q) y = 𝒯.a (s, q) y ∧ (∀ j, 𝒯.a₁ j (s + u, q) y = 𝒯.a₁ j (s, q) y) ∧ (∀ j k, 𝒯.a₂ j k (s + u, q) y = 𝒯.a₂ j k (s, q) y) ∧
    (∀ j, 𝒯.b j (s + u, q) y = 𝒯.b j (s, q) y ∧ 𝒯.b₁ j (s + u, q) y = 𝒯.b₁ j (s, q) y) ∧
    (∃ n : ℤ, κ (s + u, q) y = κ (s, q) y + 2 * Real.pi * n * Complex.I) ∧ Ξ (s + u, q) y = Ξ (s, q) y

/-- The conclusion of the two parts of Lemma 6.2: a centred correction `Φ` with the bound `B` and the orders `a`, `b`, and the residual after it. -/
def HasBatch (w : ℝ → ℝ) (𝒯 : TubeCoefficients P) (K : Set P) (R : ℝ) (κ Ξ : ℝ × P → ℝ² → ℂ) (m : ℕ) (B a b B' a' b' : ℝ) : Prop :=
  ∃ Φ : ℝ × P → ℝ² → ℂ, ContDiffOn ℝ ∞ (Function.uncurry Φ) ((univ ×ˢ K) ×ˢ univ) ∧ (∀ v, Φ v 0 = 0) ∧
    (∀ u, IsStagePeriodic 𝒯 K R u κ Ξ → ∀ s, ∀ q ∈ K, ∀ y, Φ (s + u, q) y = Φ (s, q) y) ∧ IsFieldSymbol w m B a b (univ ×ˢ K) R Φ ∧
    IsFieldSymbol w m B' a' b' (univ ×ˢ K) R (stageResidual w 𝒯 K κ fun v y ↦ Ξ v y + cutProfile R Φ v y)

end GPFilament

end
