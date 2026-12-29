/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Topology.Algebra.Order.Field

/-!
# The hypotheses of the Nash–Moser theorem

Nodes N1–N3 of `BLUEPRINT.md`. Everything is stated for abstract graded spaces. One
grade stands for a fixed number of derivatives that exceeds every loss in the application, so each estimate loses one
grade. The constants `C n` and the radius `r` are fixed before the spaces and the maps, which makes the conclusions
uniform in any further parameter.

## Main definitions

* `IsGraded N`: the seminorms `N n` increase with `n`, and the lowest one separates points.
* `IsGradedComplete N`: a sequence that is Cauchy in every seminorm converges in every seminorm.
* `IsTameProblem C r N M Φ D Ψ S`: the map `Φ` has first and second difference bounds on the ball `N 0 u ≤ r`, its
  linearisation `D u` has the exact inverse `Ψ u` there, and `S θ` are smoothing operators.
-/

@[expose] public section

open Filter
open scoped Topology

namespace GPFilament.NashMoser

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- An increasing sequence of seminorms whose lowest member separates points. -/
structure IsGraded (N : ℕ → Seminorm ℝ X) : Prop where
  mono : ∀ ⦃a b : ℕ⦄, a ≤ b → ∀ x, N a x ≤ N b x
  separated : ∀ x, N 0 x = 0 → x = 0

/-- A sequence that is Cauchy in every seminorm converges in every seminorm. -/
def IsGradedComplete (N : ℕ → Seminorm ℝ X) : Prop :=
  ∀ u : ℕ → X, (∀ n, ∀ ε > 0, ∃ k₀, ∀ j ≥ k₀, ∀ k ≥ k₀, N n (u j - u k) < ε) →
    ∃ x, ∀ n, Tendsto (fun k ↦ N n (u k - x)) atTop (𝓝 0)

/-- The hypotheses of the Nash–Moser theorem, with constants `C n` for the grades and radius `r` of the low ball. -/
structure IsTameProblem (C : ℕ → ℝ) (r : ℝ) (N : ℕ → Seminorm ℝ X) (M : ℕ → Seminorm ℝ Y) (Φ : X → Y)
    (D : X → X → Y) (Ψ : X → Y → X) (S : ℝ → X → X) : Prop where
  one_le : ∀ n, 1 ≤ C n
  mono : Monotone C
  first : ∀ n u w, N 0 u ≤ r → N 0 (u + w) ≤ r →
    M n (Φ (u + w) - Φ u) ≤ C n * (N (n + 1) w + (1 + N (n + 1) u + N (n + 1) w) * N 0 w)
  second : ∀ n u w, N 0 u ≤ r → N 0 (u + w) ≤ r →
    M n (Φ (u + w) - Φ u - D u w) ≤
      C n * (N (n + 1) w * N 0 w + (1 + N (n + 1) u + N (n + 1) w) * N 0 w ^ 2)
  right_inv : ∀ u h, N 0 u ≤ r → D u (Ψ u h) = h
  left_inv : ∀ u w, N 0 u ≤ r → Ψ u (D u w) = w
  inv : ∀ n u h, N 0 u ≤ r → N n (Ψ u h) ≤ C n * (M (n + 1) h + (1 + N (n + 1) u) * M 1 h)
  smooth : ∀ θ a b v, 1 ≤ θ → a ≤ b → b ≤ a + 23 → N b (S θ v) ≤ C b * (θ ^ (b - a) * N a v)
  approx : ∀ θ a b v, 1 ≤ θ → a ≤ b → b ≤ a + 23 → θ ^ (b - a) * N a (S θ v - v) ≤ C b * N b v

end GPFilament.NashMoser
