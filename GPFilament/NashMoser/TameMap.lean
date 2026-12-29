/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.NashMoser.Derivative

/-! # The part of a smooth tame problem that does not concern the inverse

`IsTameMap` collects the estimates of `IsSmoothTameProblem` for a map and its two derivatives. With a tame inverse of the derivative and with
smoothing operators it gives the full set of hypotheses of the Nash–Moser theorem. -/

public section

namespace GPFilament.NashMoser

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- `Φ` has the derivative `D` and the second derivative `Q` on the ball of radius `r` in the lowest grade, with tame estimates that lose one grade. -/
structure IsTameMap (C : ℕ → ℝ) (r : ℝ) (N : ℕ → Seminorm ℝ X) (M : ℕ → Seminorm ℝ Y) (Φ : X → Y) (D : X → X → Y) (Q : X → X → X → Y) : Prop where
  one_le : ∀ n, 1 ≤ C n
  mono : Monotone C
  first : ∀ n u w, N 0 u ≤ r → N 0 (u + w) ≤ r →
    M n (Φ (u + w) - Φ u) ≤ C n * (N (n + 1) w + (1 + N (n + 1) u + N (n + 1) w) * N 0 w)
  second : ∀ n u w, N 0 u ≤ r → N 0 (u + w) ≤ r →
    M n (Φ (u + w) - Φ u - D u w) ≤ C n * (N (n + 1) w * N 0 w + (1 + N (n + 1) u + N (n + 1) w) * N 0 w ^ 2)
  deriv_linear : ∀ u, N 0 u ≤ r → IsLinearMap ℝ (D u)
  quad_linear_left : ∀ u w, N 0 u ≤ r → IsLinearMap ℝ fun h ↦ Q u h w
  quad_linear_right : ∀ u w, N 0 u ≤ r → IsLinearMap ℝ (Q u w)
  quad_le : ∀ n u w h, N 0 u ≤ r → M n (Q u w h) ≤ C n * ((1 + N (n + 1) u) * (N (n + 1) w * N (n + 1) h))
  quad_first : ∀ n u w h k, N 0 u ≤ r → N 0 (u + w) ≤ r →
    M n (Q (u + w) h k - Q u h k) ≤ C n * ((1 + N (n + 1) u + N (n + 1) w) * (N (n + 1) w * (N (n + 1) h * N (n + 1) k)))
  deriv_second : ∀ n u w h, N 0 u ≤ r → N 0 (u + w) ≤ r →
    M n (D (u + w) h - D u h - Q u w h) ≤ C n * ((1 + N (n + 1) u + N (n + 1) w) * (N (n + 1) w ^ 2 * N (n + 1) h))

/-- A tame map, a tame inverse of its derivative and smoothing operators form a smooth tame problem, on a smaller ball and with larger constants. -/
theorem IsTameMap.smoothTameProblem {C C' : ℕ → ℝ} {r r' : ℝ} {N : ℕ → Seminorm ℝ X} {M : ℕ → Seminorm ℝ Y} {Φ : X → Y} {D : X → X → Y}
    {Q : X → X → X → Y} (H : IsTameMap C r N M Φ D Q) (hC : ∀ n, C n ≤ C' n) (hm : Monotone C') (hr : r' ≤ r) {Ψ : X → Y → X} {S : ℝ → X → X}
    (right_inv : ∀ u h, N 0 u ≤ r' → D u (Ψ u h) = h) (left_inv : ∀ u w, N 0 u ≤ r' → Ψ u (D u w) = w)
    (inv : ∀ n u h, N 0 u ≤ r' → N n (Ψ u h) ≤ C' n * (M (n + 1) h + (1 + N (n + 1) u) * M 1 h))
    (smooth : ∀ θ a b v, 1 ≤ θ → a ≤ b → b ≤ a + 23 → N b (S θ v) ≤ C' b * (θ ^ (b - a) * N a v))
    (approx : ∀ θ a b v, 1 ≤ θ → a ≤ b → b ≤ a + 23 → θ ^ (b - a) * N a (S θ v - v) ≤ C' b * N b v) :
    IsSmoothTameProblem C' r' N M Φ D Q Ψ S where
  one_le n := (H.one_le n).trans (hC n)
  mono := hm
  first n u w hu hw := (H.first n u w (hu.trans hr) (hw.trans hr)).trans (mul_le_mul_of_nonneg_right (hC n) (by positivity))
  second n u w hu hw := (H.second n u w (hu.trans hr) (hw.trans hr)).trans (mul_le_mul_of_nonneg_right (hC n) (by positivity))
  right_inv := right_inv
  left_inv := left_inv
  inv := inv
  smooth := smooth
  approx := approx
  deriv_linear u hu := H.deriv_linear u (hu.trans hr)
  quad_linear_left u w hu := H.quad_linear_left u w (hu.trans hr)
  quad_linear_right u w hu := H.quad_linear_right u w (hu.trans hr)
  quad_le n u w h hu := (H.quad_le n u w h (hu.trans hr)).trans (mul_le_mul_of_nonneg_right (hC n) (by positivity))
  quad_first n u w h k hu hw := (H.quad_first n u w h k (hu.trans hr) (hw.trans hr)).trans
    (mul_le_mul_of_nonneg_right (hC n) (by positivity))
  deriv_second n u w h hu hw := (H.deriv_second n u w h (hu.trans hr) (hw.trans hr)).trans
    (mul_le_mul_of_nonneg_right (hC n) (by positivity))

end GPFilament.NashMoser

end
