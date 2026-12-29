/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FarSourceData
public import GPFilament.Phase.SolidAnglePhase

/-! # Outer waves and the exterior data of a cycle -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff InnerProductSpace Laplacian

namespace GPFilament

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The wave of one step: `a` solves the wave equation with the source `F` and zero initial data, and `b = ½ (H + √2 ε a_τ)` is its amplitude. The phase has the size `A`, its derivatives also in
the square integrable norm; the amplitude has the size `B`, its derivative in time the size `B'`. -/
structure IsOuterWave (ε T : ℝ) (m : ℕ) (A B B' : ℝ) (F H a b : ℝ³ → ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ (uncurry a) (univ ×ˢ Icc 0 T) ∧ ContDiffOn ℝ ∞ (uncurry b) (univ ×ˢ Icc 0 T)
  initial : ∀ x, a x 0 = 0 ∧ slabRate T a x 0 = 0
  wave : ∀ x, ∀ t ∈ Icc 0 T, -slabRate T (slabRate T a) x t + (Δ (a · t)) x = F x t
  amplitude : ∀ x, ∀ t ∈ Icc 0 T, b x t = (H x t + √2 * ε * slabRate T a x t) / 2
  value : HasSlabBound T m A a
  gradient : ∀ j, HasSlabBound T m A (slabDeriv a j) ∧ HasSobolevBound T m A (slabDeriv a j)
  rate : HasSlabBound T m A (slabRate T a) ∧ HasSobolevBound T m A (slabRate T a)
  size : HasSlabBound T m B b ∧ HasSobolevBound T m B b
  size_rate : HasSlabBound T m B' (slabRate T b) ∧ HasSobolevBound T m B' (slabRate T b)

/-- The field `U` outside the tube of radius `r` around the curve `Γ`: the phase of the curve `γ` with the outer factor `exp (iα - β)`. The time of `U` and `Γ` is `t = c τ`, that of the other
functions is `τ`. The core cutoff `χ` vanishes there. -/
def IsExteriorField (L T c r : ℝ) (Γ γ : ℝ → ℝ → ℝ³) (α β χ : ℝ³ → ℝ → ℝ) (U : ℝ³ → ℝ → ℂ) : Prop :=
  ∀ x, ∀ τ ∈ Icc 0 T, (∀ s, r ≤ ‖x - Γ s (c * τ)‖) → χ x (c * τ) = 0 ∧ U x (c * τ) = loopPhase L (γ · τ) x * Complex.exp (Complex.I * α x τ - β x τ)

/-- The residual `H₁ + iH₂` of the field outside the tube, and the wave `a` that removes it. -/
def IsExteriorWave (L T ε r : ℝ) (Γ γ : ℝ → ℝ → ℝ³) (α β H₁ H₂ a : ℝ³ → ℝ → ℝ) : Prop :=
  let c : ℝ := ε * |Real.log ε| / √2
  let U : ℝ³ → ℝ → ℂ := fun x t ↦ loopPhase L (γ · (t / c)) x * Complex.exp (Complex.I * α x (t / c) - β x (t / c))
  ∀ x, ∀ τ ∈ Icc 0 T, (∀ s, r ≤ ‖x - Γ s (c * τ)‖) →
    gpResidual ε (c * T) U x (c * τ) = Complex.I * U x (c * τ) * (H₁ x τ + Complex.I * H₂ x τ) ∧
    -slabRate T (slabRate T a) x τ + (Δ (a · τ)) x =
      slabRate T H₂ x τ / (√2 * ε) + ⟪loopBiotSavart L (γ · τ) x + gradient (α · τ) x, gradient (H₂ · τ) x⟫_ℝ - H₁ x τ / ε ^ 2

end GPFilament

end
