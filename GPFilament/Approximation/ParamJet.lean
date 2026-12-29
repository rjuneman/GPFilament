/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.OuterWave

/-! # Families of functions of the point and the time: derivatives in the parameter (A11)

The parameter is the initial curve. Bounds are asked for the derivatives in the parameter in fixed directions, each as a function of the point and the time. So the estimates for one
source and one wave apply to every derivative. -/

@[expose] public noncomputable section

open Set
open scoped ContDiff

namespace GPFilament

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The derivative of order `j` of a family of functions in the parameter, at `p` in the directions `v`, as a function of the point and the time. -/
def paramJet {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (V : Set P) (f : P → ℝ³ → ℝ → ℝ) (j : ℕ) (v : Fin j → P) (p : P) (x : ℝ³) (t : ℝ) : ℝ :=
  iteratedFDerivWithin ℝ j (fun q ↦ f q x t) V p v

/-- All derivatives in the parameter up to the order `q`, in directions of length at most one, have the property `Q`. -/
def OnJets {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (V : Set P) (q : ℕ) (f : P → ℝ³ → ℝ → ℝ) (Q : (ℝ³ → ℝ → ℝ) → Prop) : Prop :=
  ∀ j ≤ q, ∀ p ∈ V, ∀ v : Fin j → P, (∀ i, ‖v i‖ ≤ 1) → Q (paramJet V f j v p)

/-- A family of functions that is smooth in the parameter, the point and the time together. -/
def IsSmoothSlabFamily {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (V : Set P) (T : ℝ) (f : P → ℝ³ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ (fun z : P × ℝ³ × ℝ ↦ f z.1 z.2.1 z.2.2) (V ×ˢ univ ×ˢ Icc 0 T)

/-- A family of outer waves: every derivative in the parameter up to the order `q` is the wave of the differentiated source, with the same bounds. -/
def IsOuterWaveFamily {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (V : Set P) (q : ℕ) (ε T : ℝ) (m : ℕ) (A B B' : ℝ) (F H a b : P → ℝ³ → ℝ → ℝ) : Prop :=
  ∀ j ≤ q, ∀ p ∈ V, ∀ v : Fin j → P, (∀ i, ‖v i‖ ≤ 1) → IsOuterWave ε T m A B B' (paramJet V F j v p) (paramJet V H j v p) (paramJet V a j v p) (paramJet V b j v p)

end GPFilament

end
