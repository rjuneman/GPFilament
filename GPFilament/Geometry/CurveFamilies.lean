/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import Mathlib

/-!
# Families of closed curves

A closed curve is a function on `ℝ` of period `L`. Here a moving curve is written `γ t s`, with the time first.
-/

@[expose] public section

open MeasureTheory Filter Set Function
open scoped Topology InnerProductSpace Matrix Real

noncomputable section

namespace GPFilament.Prelim

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
/-- The smoothness exponent of `C^∞`. -/
local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- The cross product `a × b` on Euclidean `ℝ³`, right-handed: `e₁ × e₂ = e₃`. -/
def cross (a b : ℝ³) : ℝ³ :=
  WithLp.toLp 2 (a.ofLp ⨯₃ b.ofLp)

/-- The unit tangent `T = γ' / |γ'|`. -/
def unitTangent (γ : ℝ → ℝ³) (s : ℝ) : ℝ³ := ‖deriv γ s‖⁻¹ • deriv γ s

/-- `γ` is a smooth family on `[0, T]` of smoothly embedded closed curves, each parametrised with
period `L` (not necessarily by arclength). The definition is meant for `L > 0` and `T > 0`, which
the main statements assume. -/
structure IsEmbeddedFamily (L T : ℝ) (γ : ℝ → ℝ → ℝ³) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ (uncurry γ) (Icc 0 T ×ˢ univ)
  periodic : ∀ t ∈ Icc 0 T, Periodic (γ t) L
  deriv_ne_zero : ∀ t ∈ Icc 0 T, ∀ s, deriv (γ t) s ≠ 0
  injOn : ∀ t ∈ Icc 0 T, InjOn (γ t) (Ico 0 L)

/-- `e₁, e₂` is a smooth frame of the normal planes of the moving curve `γ`, periodic along it, with
`(e₁, e₂, T)` orthonormal and `e₁ × e₂ = T`. -/
structure IsNormalFrame (L T : ℝ) (γ e₁ e₂ : ℝ → ℝ → ℝ³) : Prop where
  contDiffOn_fst : ContDiffOn ℝ ∞ (uncurry e₁) (Icc 0 T ×ˢ univ)
  contDiffOn_snd : ContDiffOn ℝ ∞ (uncurry e₂) (Icc 0 T ×ˢ univ)
  periodic_fst : ∀ t ∈ Icc 0 T, Periodic (e₁ t) L
  periodic_snd : ∀ t ∈ Icc 0 T, Periodic (e₂ t) L
  norm_fst : ∀ t ∈ Icc 0 T, ∀ s, ‖e₁ t s‖ = 1
  norm_snd : ∀ t ∈ Icc 0 T, ∀ s, ‖e₂ t s‖ = 1
  inner_eq_zero : ∀ t ∈ Icc 0 T, ∀ s, ⟪e₁ t s, e₂ t s⟫_ℝ = 0
  cross_eq : ∀ t ∈ Icc 0 T, ∀ s, cross (e₁ t s) (e₂ t s) = unitTangent (γ t) s

/-- The vector `γ' × γ''`; for a curve parametrised by arclength it is the curvature times the binormal. -/
def binormal (γ : ℝ → ℝ³) (s : ℝ) : ℝ³ := cross (deriv γ s) (deriv (deriv γ) s)

end GPFilament.Prelim

end
