/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.Filament

/-! # Background bounds for the coefficient derivative -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The further properties of the background at one time that the bound of the coefficient derivative uses (`linear-eq-strain`, `linear-eq-lowercoeffnorms`). -/
structure IsRateBackground (w : ℝ → ℝ) (K : ℝ) (B : FilamentData) (t : ℝ) : Prop extends IsStaticBackground w K B t where
  strain (x u : ℝ³) : |⟪fderiv ℝ (B.Y · t) x u, u⟫_ℝ| ≤ K * ‖u‖ ^ 2
  /- the core -/
  coreStrain (s : ℝ) : ∀ y ∈ Metric.closedBall (0 : ℝ²) (2 * B.r₁), ∀ u : ℝ³,
    |⟪fderiv ℝ (B.Y · t) (B.point t s y) u, u⟫_ℝ| ≤ K * ⟪u, B.tangent t s⟫_ℝ ^ 2 + B.ε ^ (7 / 8 : ℝ) * ‖u‖ ^ 2
  coreRate (x : ℝ³) : B.dist t x ≤ 2 * B.r₁ → ‖fderiv ℝ (fieldDivergence (B.Y · t)) x‖ ≤ B.ε ^ (7 / 8 : ℝ) ∧
    B.c * |derivWithin (B.θ x) (Icc 0 B.T) t| ≤ B.ε ^ (7 / 8 : ℝ) ∧ ‖backgroundDefect B.T B.V B.Y B.θ x t‖ ≤ B.ε ^ (7 / 8 : ℝ) ∧
    ‖fderiv ℝ (B.θ · t) x‖ ≤ B.ε ^ (7 / 8 : ℝ) ∧ B.c * ‖derivWithin (B.Y x) (Icc 0 B.T) t‖ ≤ B.ε ^ (7 / 8 : ℝ)
  /- near the core -/
  annulus (x : ℝ³) : B.r₁ ≤ B.dist t x → B.dist t x ≤ 4 * B.r₁ → (∀ u : ℝ³, |driftRate B.c B.T B.V B.Y B.θ x t u| ≤ B.ε ^ (3 / 4 : ℝ) * ‖u‖) ∧
    |mixedRate B.c B.T B.V B.Y B.θ x t| ≤ B.ε ^ (3 / 4 : ℝ) ∧ |potentialRate B.c B.T B.V B.Y B.θ x t| ≤ B.ε ^ (3 / 4 : ℝ) ∧
    ‖fderiv ℝ (densityMotion B.T B.V B.Y B.θ · t) x‖ ≤ B.ε ^ (3 / 4 : ℝ)
  annulusSlope (s : ℝ) : ∀ y ∈ Metric.closedBall (0 : ℝ²) (2 * B.r₁), B.r₁ ≤ ‖y‖ → |modulusSlope (B.V · t) (B.point t s y) (B.tangent t s)| ≤ B.ε ^ (3 / 4 : ℝ)
  /- outside the core -/
  driftRate_le (x : ℝ³) : B.r₁ ≤ B.dist t x → ∀ u : ℝ³, |driftRate B.c B.T B.V B.Y B.θ x t u| ≤ K * ‖u‖
  density (x : ℝ³) : B.r₁ ≤ B.dist t x → |densityMotion B.T B.V B.Y B.θ x t - fieldDivergence (B.Y · t) x| ≤ K
  mixed : ∃ g : ℝ³ → ℝ, (∀ x, 0 ≤ g x) ∧ Measurable g ∧ Integrable (fun x ↦ g x ^ 3) ∧ ∫ x, g x ^ 3 ≤ K ∧ ∀ x, B.r₁ ≤ B.dist t x →
    |mixedRate B.c B.T B.V B.Y B.θ x t| ≤ g x + K * B.c ∧ ‖fderiv ℝ (densityMotion B.T B.V B.Y B.θ · t) x‖ ≤ g x + K * B.c
  potential : ∃ g : ℝ³ → ℝ, (∀ x, 0 ≤ g x) ∧ Measurable g ∧ Integrable (fun x ↦ g x ^ (3 / 2 : ℝ)) ∧ ∫ x, g x ^ (3 / 2 : ℝ) ≤ K ∧ ∀ x, B.r₁ ≤ B.dist t x →
    |potentialRate B.c B.T B.V B.Y B.θ x t| ≤ g x + K * B.c ^ 2

end GPFilament

end
