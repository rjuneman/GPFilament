/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftData

/-! # The parts of the background: the tube, the outside, the velocity field with the gauge -/

@[expose] public noncomputable section

open Set Function MeasureTheory
open scoped ContDiff InnerProductSpace Interval Matrix

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- L6: the properties of the curve, the phase `Θ` and `μ = log (v/W)` in the tube of radius `8 d/ε`. They do not depend on the velocity field `Y` and the gauge `θ`. The tangential velocity is
`O(1/|log ε|)`, and `μ` is real for `r ≥ 19 d/(4 ε)`. -/
structure IsTubeBackground (w : ℝ → ℝ) (K : ℝ) (P : ℕ) (B : FilamentData) (μ : ℝ → ℝ² → ℝ → ℂ) (t : ℝ) : Prop extends IsMovingTube K B where
  scales : B.L ≤ K ∧ 1 ≤ B.r₁ ∧ B.r₁ ≤ K ∧ t ∈ Icc 0 B.T
  speed_mem : speed B.γ t ∈ Icc K⁻¹ K
  curveJets : ∀ f ∈ ({B.γ, B.e₁, B.e₂} : Set (ℝ → ℝ → ℝ³)), ∀ k ≤ 4, ∀ q ≤ 2, ∀ s, ‖iteratedDerivWithin q (fun t ↦ iteratedDeriv k (f · t) s) (Icc 0 B.T) t‖ ≤ K
  tangential : ∀ s, |⟪derivWithin (B.γ s) (Icc 0 B.T) t, deriv (B.γ · t) s⟫_ℝ| ≤ K * |Real.log B.ε|⁻¹
  tubeSmooth : ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ²) × ℝ ↦ B.Θ p.1.1 p.1.2 p.2) ((univ ×ˢ Metric.ball 0 (8 * B.d / B.ε)) ×ˢ Icc 0 B.T) ∧
    ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ²) × ℝ ↦ B.v p.1.1 p.1.2 p.2) ((univ ×ˢ Metric.ball 0 (8 * B.d / B.ε)) ×ˢ Icc 0 B.T) ∧
    ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ²) × ℝ ↦ μ p.1.1 p.1.2 p.2) ((univ ×ˢ {y | B.r₁ / 2 < ‖y‖ ∧ ‖y‖ < 8 * B.d / B.ε}) ×ˢ Icc 0 B.T)
  tubeField : ∀ τ ∈ Icc 0 B.T, ∀ s, ∀ y ∈ Metric.ball (0 : ℝ²) (8 * B.d / B.ε), B.V (B.point τ s y) τ = Complex.exp (Complex.I * B.Θ s y τ) * B.v s y τ ∧
    (B.r₁ / 2 < ‖y‖ → B.v s y τ = GLSolvability.vortex w y * Complex.exp (μ s y τ)) ∧ (19 / 4 * B.d / B.ε ≤ ‖y‖ → (μ s y τ).im = 0)
  phasePeriodic : ∀ τ ∈ Icc 0 B.T, ∀ y ∈ Metric.ball (0 : ℝ²) (8 * B.d / B.ε), Periodic (fun s ↦ B.Θ s y τ) B.L
  coreJets : ∀ i k q, i + k ≤ 3 → q ≤ 2 → ∀ s, ∀ y ∈ Metric.closedBall (0 : ℝ²) (2 * B.r₁),
    max ‖tubeJet B.T (fun s y t ↦ B.v s y t - GLSolvability.vortex w y) i k q s y t‖ (if i = 0 then 0 else ‖tubeJet B.T B.Θ i k q s y t‖) ≤
      if q ≤ 1 then K * B.ε * |Real.log B.ε| else B.ε ^ (1 / 8 : ℝ)
  phaseJets : ∀ i k q, 1 ≤ i → i + k ≤ 3 → q ≤ 2 → ∀ s, ∀ y : ℝ², B.r₁ ≤ ‖y‖ → ‖y‖ < 8 * B.d / B.ε → ‖tubeJet B.T B.Θ i k q s y t‖ ≤
    if q ≤ 1 then K * B.ε * (if i = 1 then 1 + |Real.log (B.ε * ‖y‖)| else ‖y‖ ^ (1 - i : ℝ)) else B.ε ^ (1 / 8 : ℝ)
  phaseRate : ∀ k q, k ≤ 3 → q ≤ 2 → 1 ≤ k + q → ∀ s, ∀ y ∈ Metric.ball (0 : ℝ²) (8 * B.d / B.ε), ‖tubeJet B.T B.Θ 0 k q s y t‖ ≤ if q ≤ 1 then K else B.ε ^ (-7 / 8 : ℝ)
  modulusJets : ∀ i k q, i + k ≤ 3 → q ≤ 2 → ∀ s, ∀ y : ℝ², B.r₁ ≤ ‖y‖ → ‖y‖ < 8 * B.d / B.ε → ‖tubeJet B.T μ i k q s y t‖ ≤
    K * B.ε * (1 + Real.log ‖y‖) ^ P * ‖y‖ ^ (-1 - i : ℝ) + B.ε ^ (15 / 8 : ℝ) * ‖y‖ ^ (-i : ℝ)
      + if q = 0 then 0 else B.ε ^ (17 / 8 - q : ℝ) * (‖y‖ ^ (-2 - i : ℝ) + if i = 0 then 1 else B.ε * ‖y‖ ^ (1 - i : ℝ))

/-- L6: the modulus and the phase of the background at a distance at least `23 d/(4 ε)` from the filament. Each derivative in the variable `X` gains a factor `ε`. -/
structure IsOuterBackground (K : ℝ) (B : FilamentData) (t : ℝ) : Prop where
  modulus : ∀ x, 23 / 4 * B.d / B.ε ≤ B.dist t x → B.V x t ≠ 0 ∧ ∀ i ≤ 2, ∀ q ≤ 2,
    ‖iteratedFDeriv ℝ i (fun x ↦ iteratedDerivWithin q (fun t ↦ Real.log ‖B.V x t‖) (Icc 0 B.T) t) x‖ ≤ B.ε ^ (i + (if q = 0 then 15 / 8 else 17 / 8 - q) : ℝ)
  slope : ∀ x, 23 / 4 * B.d / B.ε ≤ B.dist t x → ∀ u : ℝ³, ∀ i ≤ 1, ∀ q ≤ 1,
    ‖iteratedFDeriv ℝ i (fun x ↦ iteratedDerivWithin q (fun t ↦ phaseSlope (B.V · t) x u) (Icc 0 B.T) t) x‖ ≤ K * B.ε ^ (i + 1) * ‖u‖
  rate : ∀ x, 23 / 4 * B.d / B.ε ≤ B.dist t x → |⟪Complex.I * B.V x t, derivWithin (B.V x) (Icc 0 B.T) t⟫_ℝ| ≤ K * ‖B.V x t‖ ^ 2

/-- L6: the velocity field `Y` moves the points of the tube of radius `5 d/ε` with fixed coordinates and is zero from `13 d/(2 ε)` on. The gauge `θ` is the rate of `Θ` in the tube of radius `5 d/ε`,
and the rate of the phase of `V` along `Y` from `19 d/(4 ε)` on. -/
structure IsGaugeBackground (K : ℝ) (B : FilamentData) (t : ℝ) : Prop where
  smooth : (∀ i : Fin 3, IsSlabBounded B.T fun x t ↦ ((B.Y x t i : ℝ) : ℂ)) ∧ IsSlabBounded B.T fun x t ↦ ((B.θ x t : ℝ) : ℂ)
  material : ∀ τ ∈ Icc 0 B.T, ∀ s, ∀ y ∈ Metric.ball (0 : ℝ²) (5 * B.d / B.ε), HasDerivWithinAt (fun τ ↦ B.point τ s y) (B.Y (B.point τ s y) τ) (Icc 0 B.T) τ ∧
    B.θ (B.point τ s y) τ = derivWithin (B.Θ s y) (Icc 0 B.T) τ
  velocity : ∀ x, (∀ i ≤ 2, ‖iteratedFDeriv ℝ i (B.Y · t) x‖ ≤ K * B.ε ^ (i - 1 : ℝ)) ∧ ∀ i ≤ 1, ‖iteratedFDeriv ℝ i (fun x ↦ derivWithin (B.Y x) (Icc 0 B.T) t) x‖ ≤ K * B.ε ^ (i - 1 : ℝ)
  support : ∀ τ ∈ Icc 0 B.T, ∀ x, 13 / 2 * B.d / B.ε ≤ B.dist τ x → B.Y x τ = 0
  gauge : ∀ x, |B.θ x t| ≤ K ∧ ‖fderiv ℝ (B.θ · t) x‖ ≤ K * B.ε * |Real.log B.ε| ∧ (B.dist t x ≤ 4 * B.r₁ → |derivWithin (B.θ x) (Icc 0 B.T) t| ≤ B.ε⁻¹)
  outer : ∀ τ ∈ Icc 0 B.T, ∀ x, 19 / 4 * B.d / B.ε ≤ B.dist τ x → phaseMotion B.T B.V B.Y B.θ x τ = 0

end GPFilament

end
