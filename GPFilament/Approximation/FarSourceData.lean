/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Wave.Pointwise
public import GPFilament.Wave.GlobalEnergy
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian

/-! # The exterior residual and far wave source -/

@[expose] public noncomputable section

open Set Function Real InnerProductSpace
open scoped ContDiff InnerProductSpace Laplacian

namespace GPFilament

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- All derivatives through order `m`, in space and time, are at most `B` on the slab. -/
def HasSlabBound (T : ℝ) (m : ℕ) (B : ℝ) (f : ℝ³ → ℝ → ℝ) : Prop :=
  0 ≤ B ∧ ∀ k ≤ m, ∀ x, ∀ t ∈ Icc 0 T, ‖iteratedFDerivWithin ℝ k (uncurry f) (univ ×ˢ Icc 0 T) (x, t)‖ ≤ B

/-- The derivative in the direction `j` of the space. -/
def slabDeriv (f : ℝ³ → ℝ → ℝ) (j : Fin 3) (x : ℝ³) (t : ℝ) : ℝ := fderiv ℝ (f · t) x (EuclideanSpace.single j 1)

/-- The derivative in time within the slab. -/
def slabRate (T : ℝ) (f : ℝ³ → ℝ → ℝ) (x : ℝ³) (t : ℝ) : ℝ := derivWithin (f x) (Icc 0 T) t

/-- The real part of the residual outside the tube, after the wave `a`, `b` and the change `Φ` of the phase of the curve. -/
def farReal (ε T : ℝ) (V : ℝ³ → ℝ → ℝ³) (α β a b Φ : ℝ³ → ℝ → ℝ) (x : ℝ³) (t : ℝ) : ℝ :=
  -2 * ε ^ 2 * ⟪gradient (β · t) x, gradient (a · t) x⟫_ℝ - √2 * ε ^ 3 * ⟪V x t + gradient (α · t) x, gradient (slabRate T a · t) x⟫_ℝ
    - 2 * ε ^ 2 * ⟪gradient (a · t) x, gradient (b · t) x⟫_ℝ - 2 * ε ^ 2 * ⟪gradient (β · t) x + gradient (b · t) x, gradient (Φ · t) x⟫_ℝ

/-- The imaginary part of the residual outside the tube, after the wave and the change of the curve. -/
def farImag (ε T : ℝ) (V : ℝ³ → ℝ → ℝ³) (α β a b Φ : ℝ³ → ℝ → ℝ) (x : ℝ³) (t : ℝ) : ℝ :=
  -2 * (Real.exp (-2 * β x t) - 1) * b x t + ε ^ 2 * (Δ (b · t)) x - 2 * ε ^ 2 * ⟪gradient (β · t) x, gradient (b · t) x⟫_ℝ
    + 2 * ε ^ 2 * ⟪V x t + gradient (α · t) x, gradient (a · t) x⟫_ℝ + ε ^ 2 * (‖gradient (a · t) x‖ ^ 2 - ‖gradient (b · t) x‖ ^ 2)
    - Real.exp (-2 * β x t) * (1 - Real.exp (-2 * b x t) - 2 * b x t)
    + √2 * ε * slabRate T Φ x t + 2 * ε ^ 2 * ⟪V x t + gradient (α · t) x + gradient (a · t) x, gradient (Φ · t) x⟫_ℝ + ε ^ 2 * ‖gradient (Φ · t) x‖ ^ 2

/-- The source of the next wave outside the tube. -/
def farSource (ε T : ℝ) (V : ℝ³ → ℝ → ℝ³) (α β a b Φ : ℝ³ → ℝ → ℝ) (x : ℝ³) (t : ℝ) : ℝ :=
  slabRate T (farImag ε T V α β a b Φ) x t / (√2 * ε)
    + ⟪V x t + gradient (α · t) x + gradient (a · t) x + gradient (Φ · t) x, gradient (farImag ε T V α β a b Φ · t) x⟫_ℝ - farReal ε T V α β a b Φ x t / ε ^ 2

end GPFilament
