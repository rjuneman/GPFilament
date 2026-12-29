/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.NashMoser.Defs
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Derivatives of all orders in graded spaces

The variations of the initial curve (node A11) need solutions of the curve equation that are smooth in a parameter. The spaces of the Nash–Moser theorem have a sequence of seminorms and no
single norm, so a derivative of order `j` is given as a multilinear map, and its bounds are stated in each seminorm.

## Main definitions

* `JetSeq P X`: candidates for the derivatives of all orders of a map from `P` to `X`.
* `GradeJetOn N V f J`: the map `f` is smooth on `V` in every seminorm, with the derivatives `J`.
* `JetBudget N V J l k B`: a common bound of the derivatives up to order `k` in the grades up to `l`.
* `HasHigherTameJets K r N M Φ D Q A`: the map of a tame problem has derivatives of all orders on the low ball.
-/

@[expose] public section

namespace GPFilament.NashMoser

/-- Candidates for the derivatives of all orders of a map between vector spaces: `J j a` is the derivative of order `j` at `a`, a multilinear map. -/
abbrev JetSeq (P X : Type*) [AddCommGroup P] [Module ℝ P] [AddCommGroup X] [Module ℝ X] : Type _ :=
  (j : ℕ) → P → MultilinearMap (RingHom.id ℝ) (fun _ : Fin j ↦ P) X

/-- `f` is smooth on `V` in every seminorm `N n`, with the derivatives `J`: each `J j` is bounded in the operator norm and has the derivative `J (j + 1)` in the operator norm. -/
def GradeJetOn {P X : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [AddCommGroup X] [Module ℝ X] (N : ℕ → Seminorm ℝ X) (V : Set P) (f : P → X) (J : JetSeq P X) : Prop :=
  (∀ a ∈ V, J 0 a ![] = f a) ∧ ∀ n j, ∀ a ∈ V, (∃ B ≥ 0, ∀ v, N n (J j a v) ≤ B * ∏ i, ‖v i‖) ∧
    ∀ e > 0, ∃ t > 0, ∀ h : P, ‖h‖ < t → a + h ∈ V → ∀ v, N n (J j (a + h) v - J j a v - J (j + 1) a (Fin.cons h v)) ≤ e * ‖h‖ * ∏ i, ‖v i‖

/-- The derivatives `J` up to order `k` are at most `B` in the operator norm, on `V` and in the grades up to `l`. -/
def JetBudget {P X : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [AddCommGroup X] [Module ℝ X] (N : ℕ → Seminorm ℝ X) (V : Set P) (J : JetSeq P X) (l k : ℕ) (B : ℝ) : Prop :=
  ∀ n ≤ l, ∀ j ≤ k, ∀ a ∈ V, ∀ v, N n (J j a v) ≤ B * ∏ i, ‖v i‖

/-- The map `Φ` of a smooth tame problem has derivatives `A j` of all orders on the low ball, with `A 1 = D` and `A 2 = Q`. Each derivative and each remainder of first order loses one grade;
the constants `K n j B` depend on the grade, the order and a bound `B` of the base points one grade higher. -/
structure HasHigherTameJets {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] (K : ℕ → ℕ → ℝ → ℝ) (r : ℝ) (N : ℕ → Seminorm ℝ X) (M : ℕ → Seminorm ℝ Y)
    (Φ : X → Y) (D : X → X → Y) (Q : X → X → X → Y) (A : JetSeq X Y) : Prop where
  zero : ∀ u, N 0 u ≤ r → A 0 u ![] = Φ u
  one : ∀ u v, N 0 u ≤ r → A 1 u ![v] = D u v
  two : ∀ u v w, N 0 u ≤ r → A 2 u ![v, w] = Q u v w
  bound : ∀ n j B u, N 0 u ≤ r → N (n + 1) u ≤ B → ∀ v, M n (A j u v) ≤ K n j B * ∏ i, N (n + 1) (v i)
  remainder : ∀ n j B u h, N 0 u ≤ r → N 0 (u + h) ≤ r → N (n + 1) u ≤ B → N (n + 1) (u + h) ≤ B →
    ∀ v, M n (A j (u + h) v - A j u v - A (j + 1) u (Fin.cons h v)) ≤ K n j B * N (n + 1) h ^ 2 * ∏ i, N (n + 1) (v i)

end GPFilament.NashMoser
