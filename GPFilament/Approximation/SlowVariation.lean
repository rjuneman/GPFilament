/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageData

/-! # The size of the variation of the slow state with the initial curve (A11)

The parameter is the variation of the initial curve divided by `ε`. So the curves move by `O(ε)` when the parameter moves by one, and a derivative in the parameter at a fixed point of the space costs no power of
`ε` in the variables of the core. A bound of the slow state alone does not contain this. -/

@[expose] public noncomputable section

open Set

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The derivatives of the slow state `u` in the parameter, in directions of length at most one, have the size `B`, with all their derivatives up to the order `m` in the point, the time and the parameter. -/
def HasSlowVariation {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (V : Set P) (T : ℝ) (m : ℕ) (B : ℝ) (u : ℝ → ℝ × P → ℝ² × ℝ) : Prop :=
  ∀ h : P, ‖h‖ ≤ 1 → IsBoundedFamily m (fun _ ↦ B) (Icc 0 T ×ˢ V) (fun s v ↦ fderivWithin ℝ (fun q ↦ u s (v.1, q)) V v.2 h)

end GPFilament

end
