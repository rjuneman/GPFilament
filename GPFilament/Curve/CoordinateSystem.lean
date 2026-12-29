/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.Coordinates
public import GPFilament.Curve.LinearEnergy

/-! # The linear equation in the coordinates of the loop -/

@[expose] public noncomputable section

open scoped Matrix

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)

/-- The multiplier of the principal operator, with `p = 2πn + ϑ`. -/
def principalSymbol (ℓ ϑ δ 𝔠 : ℝ) (n : ℤ) : ℝ :=
  -((1 + δ * (Real.log ℓ + 𝔠)) * ((2 * Real.pi * n + ϑ) / ℓ) ^ 2) + δ * flatSymbol ℓ ϑ n

/-- Opposite frequencies exchange the two shifts of the principal symbol. -/
theorem principalSymbol_neg_index (ℓ ϑ δ 𝔠 : ℝ) (n : ℤ) :
    principalSymbol ℓ ϑ δ 𝔠 (-n) = principalSymbol ℓ (-ϑ) δ 𝔠 n := by
  have h : 2 * Real.pi * ((-n : ℤ) : ℝ) + ϑ = -(2 * Real.pi * n + -ϑ) := by
    push_cast
    ring
  simp only [principalSymbol,flatSymbol,h,neg_div,neg_sq,abs_neg]

/-- The coefficients of the linear equation in the coordinates of the loop, with bounded part `Q`. -/
def chartSystem (L δ 𝔠 : ℝ) [Fact (0 < L)] (b : ℝ → Background) (f : ℝ → ℝ → ℝ²) (g : ℝ → ℝ → ℝ)
    (lam : ℝ → ℝ) (Q : ℝ → OpMatrix ℂ³) : CurveSystem ℂ³ where
  P t n :=
    let ϑ := L * frameConnection ((b t).loopFrame L (lam t) (f · t) (g · t)).1 ((b t).loopFrame L (lam t) (f · t) (g · t)).2 0
    normalIncl ∘L rotSymbol (principalSymbol (L * lam t) ϑ δ 𝔠 n) (principalSymbol (L * lam t) (-ϑ) δ 𝔠 n) ∘L normalProj
  A t j :=
    let Γ := (b t).graph (f · t) (g · t)
    AddCircle.fourierCoeff (toCircle L fun s ↦ (((liftComponent L (lam t) Γ (loopVelocity L δ 𝔠 (lam t) Γ) s
      - δ * tangentialField L (lam t) Γ s) / (L * lam t) : ℝ) : ℂ)) j • (normalIncl ∘L normalProj)
  M t j :=
    let Γ := (b t).graph (f · t) (g · t)
    let e := (b t).loopFrame L (lam t) (f · t) (g · t)
    normalIncl ∘L (AddCircle.fourierCoeff (toCircle L fun s ↦ curvatureLog (normalCurvature (lam t) Γ e.1 e.2 s)) j) ∘L normalProj
  Q t j k := Q t j k

end GPFilament
