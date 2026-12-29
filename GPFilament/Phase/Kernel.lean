/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.Loop

/-! # Bounds for families of phase kernels in tube coordinates -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace Matrix Interval

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A smooth family of functions of `s` with parameters in `K`, whose derivatives up to the order `N` have the bounds `M`. -/
structure IsBoundedFamily (N : ℕ) (M : ℕ → ℝ) (K : Set P) (g : ℝ → P → E) : Prop where
  smooth : ContDiffOn ℝ ∞ (uncurry g) (univ ×ˢ K)
  bound : ∀ n ≤ N, ∀ p ∈ univ ×ˢ K, ‖iteratedFDerivWithin ℝ n (uncurry g) (univ ×ˢ K) p‖ ≤ M n

/-- A bounded family of closed curves of constant speed with periodic normal frames and the chord–arc constant `m`. -/
structure IsTubeFamily (L : ℝ) (N : ℕ) (M : ℕ → ℝ) (m : ℝ) (K : Set P) (lam : P → ℝ) (γ e₁ e₂ : ℝ → P → ℝ³) : Prop where
  framed : ∀ v ∈ K, IsFramedCurve (lam v) (γ · v) (e₁ · v) (e₂ · v)
  periodic : ∀ v ∈ K, Periodic (γ · v) L ∧ Periodic (e₁ · v) L ∧ Periodic (e₂ · v) L
  chord : ∀ v ∈ K, ∀ s h, |h| ≤ L / 2 → m * |h| ≤ ‖γ (s + h) v - γ s v‖
  curve : IsBoundedFamily N M K γ
  fst : IsBoundedFamily N M K e₁
  snd : IsBoundedFamily N M K e₂

/-- `f` is smooth on the punctured tube, and its derivatives of total order at most `N`, with `k` of them in `z`, are at most
`C |z|^(a - k) (1 + |log |z||)^b`. -/
structure IsTubeSymbol (N : ℕ) (C ρ₀ : ℝ) (a : ℤ) (b : ℕ) (K : Set P) (f : ℝ → P → ℝ² → E) : Prop where
  smooth : ContDiffOn ℝ ∞ (fun p : (ℝ × P) × ℝ² ↦ f p.1.1 p.1.2 p.2) ((univ ×ˢ K) ×ˢ {z | 0 < ‖z‖ ∧ ‖z‖ < ρ₀})
  bound : ∀ n k, n + k ≤ N → ∀ s, ∀ v ∈ K, ∀ z : ℝ², 0 < ‖z‖ → ‖z‖ < ρ₀ →
    ‖iteratedFDerivWithin ℝ n (fun p : ℝ × P ↦ iteratedFDeriv ℝ k (f p.1 p.2) z) (univ ×ˢ K) (s, v)‖ ≤
      C * ‖z‖ ^ (a - k) * (1 + |Real.log ‖z‖|) ^ b

end GPFilament

end
