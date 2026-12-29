/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.Inverse
public import GPFilament.Inner.Matching

/-!
# Symbols in the tube

The classes of functions in which section 6 of the paper is carried out: functions of parameters `v` and of the rescaled normal variable `y`, where each derivative in
`y` gains a power of `1 + ‖y‖`. All mixed derivatives are measured by one norm.
-/

@[expose] public section

open Set
open scoped ContDiff

set_option autoImplicit false

noncomputable section

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {Q E : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `f` is smooth for parameters in `K` and `y ∈ D`. In the variables `(v, η)`, at the point `y + (1 + ‖y‖) η`, its derivatives of order at most `m` are at most
`B (1 + ‖y‖)^p` for `η = 0`. So each derivative in `y` gains a factor `(1 + ‖y‖)⁻¹`, and derivatives in the parameters gain nothing. -/
structure IsSymbol (m : ℕ) (B p : ℝ) (K : Set Q) (D : Set ℝ²) (f : Q → ℝ² → E) : Prop where
  smooth : ContDiffOn ℝ ∞ (Function.uncurry f) (K ×ˢ D)
  bound : ∀ v ∈ K, ∀ y ∈ D, ∀ k ≤ m,
    ‖iteratedFDerivWithin ℝ k (fun z : Q × ℝ² ↦ f z.1 (y + (1 + ‖y‖) • z.2)) (K ×ˢ {η | y + (1 + ‖y‖) • η ∈ D}) (v, 0)‖ ≤ B * (1 + ‖y‖) ^ p

/-- The orders of a field for `‖y‖ < R`: bounded by `B` in the core, and with components of the orders `a`, `b` in phase and amplitude for `‖y‖ > 1`. -/
structure IsFieldSymbol (w : ℝ → ℝ) (m : ℕ) (B a b : ℝ) (K : Set Q) (R : ℝ) (h : Q → ℝ² → ℂ) : Prop where
  core : IsSymbol m B 0 K (Metric.ball 0 5) h
  phase : IsSymbol m B a K {y | 1 < ‖y‖ ∧ ‖y‖ < R} (fun v y ↦ (GLSolvability.psi w (h v) y).re)
  amplitude : IsSymbol m B b K {y | 1 < ‖y‖ ∧ ‖y‖ < R} (fun v y ↦ (GLSolvability.psi w (h v) y).im)

end GPFilament

end
