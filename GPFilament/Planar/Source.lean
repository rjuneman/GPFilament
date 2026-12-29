/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Basic.Profile
public import GLSolvability.Proof.ModeSystem.Basic
public import GLSolvability.Statements.Psi

/-!
# Radial sources and regular modes

The two predicates that the estimates of the angular modes share (nodes M1–M4 of `BLUEPRINT.md`).
-/

@[expose] public section

open Filter Set Asymptotics
open scoped Topology

set_option autoImplicit false

noncomputable section

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- A radial source for one angular mode. In the source `h = iW(h₁ + ih₂)` the first component has the order `p - 2` at infinity and the second the order `q`;
near the origin `h` is bounded, so `h / (iW)` is `O(1/r)`. -/
structure IsModeSource (p q A : ℝ) (f : ℝ → ℝ²) : Prop where
  continuousOn : ContinuousOn f (Ioi 0)
  inner : ∀ r ∈ Ioc (0 : ℝ) 1, ‖f r‖ ≤ A / r
  outer : ∀ r, 1 ≤ r → |f r 0| ≤ A * r ^ (p - 2) ∧ |f r 1| ≤ A * r ^ q
  support : ∃ R, ∀ r, R ≤ r → f r = 0

/-- A solution of the system of mode `k` that comes from a function `φ = iWψ` which is regular at the origin and of at most linear growth. -/
structure IsRegularMode (w : ℝ → ℝ) (k : ℕ) (σ : ℝ) (f u u' : ℝ → ℝ²) : Prop where
  solution : GLSolvability.IsModeSolution w k σ (Ioi 0) f u u'
  origin : u =O[𝓝[>] 0] fun r ↦ r⁻¹
  infinity : u =O[atTop] fun r ↦ r

/-- Weighted derivative bounds for the field on the core and its phase and amplitude outside it.
Each exterior derivative gains a power of the radius, with a possible logarithmic loss. -/
structure HasOrder (w : ℝ → ℝ) (n : ℕ) (A a b : ℝ) (L : ℕ) (h : ℝ² → ℂ) : Prop where
  core : ∀ k ≤ n, ∀ y, ‖y‖ ≤ 5 → ‖iteratedFDeriv ℝ k h y‖ ≤ A
  phase : ∀ k ≤ n, ∀ y, 1 ≤ ‖y‖ →
    ‖iteratedFDeriv ℝ k (fun y ↦ (GLSolvability.psi w h y).re) y‖ ≤
      A * ‖y‖ ^ (a - k) * (1 + Real.log ‖y‖) ^ L
  amplitude : ∀ k ≤ n, ∀ y, 1 ≤ ‖y‖ →
    ‖iteratedFDeriv ℝ k (fun y ↦ (GLSolvability.psi w h y).im) y‖ ≤
      A * ‖y‖ ^ (b - k) * (1 + Real.log ‖y‖) ^ L

theorem HasOrder.mono {w : ℝ → ℝ} {n m : ℕ} {A B a b : ℝ} {L : ℕ} {h : ℝ² → ℂ}
    (hh : HasOrder w n A a b L h) (hm : m ≤ n) (hAB : A ≤ B) : HasOrder w m B a b L h := by
  refine ⟨fun j hj y hy => (hh.core j (hj.trans hm) y hy).trans hAB, ?_, ?_⟩
  · intro j hj y hy
    have hlog := Real.log_nonneg hy
    exact (hh.phase j (hj.trans hm) y hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hAB (Real.rpow_nonneg (norm_nonneg _) _)) (by positivity))
  · intro j hj y hy
    have hlog := Real.log_nonneg hy
    exact (hh.amplitude j (hj.trans hm) y hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hAB (Real.rpow_nonneg (norm_nonneg _) _)) (by positivity))

/-- The phase has at most linear growth and the amplitude stays bounded. -/
def HasLowGrowth (w : ℝ → ℝ) (φ : ℝ² → ℂ) : Prop :=
  ∃ M : ℝ, ∀ y, 1 ≤ ‖y‖ →
    |(GLSolvability.psi w φ y).re| ≤ M * ‖y‖ ∧ |(GLSolvability.psi w φ y).im| ≤ M

/-- A real linear combination of the phase and translation fields. -/
def kernelField (w : ℝ → ℝ) (a : ℝ) (b : ℝ²) (y : ℝ²) : ℂ :=
  a * (Complex.I * GLSolvability.vortex w y) + fderiv ℝ (GLSolvability.vortex w) y b

end GPFilament
