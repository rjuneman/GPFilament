/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.SlowVariation
public import GPFilament.Conclusion.Construction

/-! # The initial graphs and the approximations of a family of initial curves (A11)

The parameter `p` is the variation of the initial curve divided by `ε`, so the weight `ε^q` of a derivative of order `q` in the paper does not appear in the bounds. -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A11: the initial graphs of a family of initial curves over the reference curve. They have the size `ε`, with the bounds `Mg` for the derivatives in the point and in the parameter; the second component does
not depend on the point. -/
structure IsInitialGraph (L : ℝ) (Mg : ℕ → ℝ) (ε : ℝ) (V : Set P) (g : ℝ → P → ℝ² × ℝ) : Prop where
  shape : ∀ p ∈ V, Periodic (g · p) L ∧ ∀ s, (g s p).2 = (g 0 p).2
  bound : ∀ n, IsBoundedFamily n (fun _ ↦ Mg n * ε) V g

/-- A11: the initial graphs of a family of initial curves in a neighbourhood of fixed size. They are small with `k₀` derivatives, where the size `a` does not depend on `ε`, and all derivatives have the bounds
`Mg n * σ`. With `σ = ε` this contains `IsInitialGraph`. -/
structure IsSmallInitialGraph (L : ℝ) (k₀ : ℕ) (a σ : ℝ) (Mg : ℕ → ℝ) (V : Set P) (g : ℝ → P → ℝ² × ℝ) : Prop where
  shape : ∀ p ∈ V, Periodic (g · p) L ∧ ∀ s, (g s p).2 = (g 0 p).2
  small : IsBoundedFamily k₀ (fun _ ↦ a) V g
  bound : ∀ n, IsBoundedFamily n (fun _ ↦ Mg n * σ) V g

/-- The curve `Γ` is the curve `η` in another parametrisation, with the same orientation and one turn for one turn. -/
def IsReparametrisation (L : ℝ) (η Γ : ℝ → ℝ³) : Prop :=
  ∃ σ : ℝ → ℝ, StrictMono σ ∧ ContDiff ℝ ∞ σ ∧ (∀ s, σ (s + L) = σ s + L) ∧ ∀ s, Γ s = η (σ s)

/-- A family of approximations that is smooth in the parameter, the point and the time together. -/
def IsSmoothStageFamily (V : Set P) (T : ℝ) (D : P → TerminalStage) : Prop :=
  ContDiffOn ℝ ∞ (fun z : P × ℝ³ × ℝ ↦ (D z.1).U z.2.1 z.2.2) (V ×ˢ univ ×ˢ Icc 0 T) ∧
    ContDiffOn ℝ ∞ (fun z : P × ℝ × ℝ ↦ ((D z.1).Γ z.2.1 z.2.2, (D z.1).e₁ z.2.1 z.2.2, (D z.1).e₂ z.2.1 z.2.2, (D z.1).β z.2.1 z.2.2)) (V ×ˢ univ ×ˢ Icc 0 T)

/-- The derivatives of `f` in the parameter up to the order `n`, at a fixed point and time and in directions of length at most one, are at most `B / ε^j` with their derivatives of order `j ≤ n` in the point. -/
def HasPhysicalJets (V : Set P) (T : ℝ) (n : ℕ) (ε B : ℝ) (f : P → ℝ³ → ℝ → ℂ) : Prop :=
  ∀ i ≤ n, ∀ p ∈ V, ∀ v : Fin i → P, (∀ l, ‖v l‖ ≤ 1) → ∀ t ∈ Icc 0 T, ∀ j ≤ n, ∀ x,
    ‖iteratedFDeriv ℝ j (fun x ↦ iteratedFDerivWithin ℝ i (fun q ↦ f q x t) V p v) x‖ ≤ B / ε ^ j

/-- Near the curves, and with the phase at the centre removed, the approximations are the vortex up to `B (1 + |y|)`, with all derivatives up to the order `n` in the point of the curve, the parameter and the variable `y` of the core together. -/
def HasProfileBound (w : ℝ → ℝ) (V : Set P) (T ϱ : ℝ) (n : ℕ) (ε B : ℝ) (D : P → TerminalStage) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ s, ∀ p ∈ V, ∀ y : ℝ², ε * ‖y‖ < ϱ → ∀ i ≤ n,
    ‖iteratedFDerivWithin ℝ i (fun z : ℝ × P × ℝ² ↦ (D z.2.1).profile ε z.1 t z.2.2 - GLSolvability.vortex w z.2.2) (univ ×ˢ V ×ˢ univ) (s, p, y)‖ ≤ B * (1 + ‖y‖)

end GPFilament

end
