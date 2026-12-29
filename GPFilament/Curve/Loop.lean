/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.Circle
public import GPFilament.Analysis.CircleMaps
public import GPFilament.Curve.DividedDifference
public import GPFilament.Geometry.Chart

/-! # Framed loops of constant speed, their finite-part field and its variation

These definitions are used by C6 (the logarithmic term) and C7 (the reduced field).
-/

@[expose] public section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace Matrix

noncomputable section

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- A closed curve of period `L` and constant speed `lam`, with a periodic oriented normal frame of constant connection `𝔞`. -/
structure IsFramedLoop (L lam 𝔞 : ℝ) (Γ e₁ e₂ : ℝ → ℝ³) : Prop where
  framed : IsFramedCurve lam Γ e₁ e₂
  periodic : Periodic Γ L
  periodic_fst : Periodic e₁ L
  periodic_snd : Periodic e₂ L
  connection : ∀ s, frameConnection e₁ e₂ s = 𝔞

/-- The normal field with the components `y` in the frame. -/
def frameField (e₁ e₂ : ℝ → ℝ³) (y : ℝ → ℝ²) (s : ℝ) : ℝ³ := y s 0 • e₁ s + y s 1 • e₂ s

/-- The tangential component `φ_Y` of the lift that keeps the speed constant: it has mean zero and `φ_Y' = ⟨Γ'', Y⟩ / lam - mean`. -/
def liftComponent (L lam : ℝ) (Γ Y : ℝ → ℝ³) : ℝ → ℝ := meanPrimitive L fun s ↦ ⟪deriv (deriv Γ) s, Y s⟫_ℝ / lam

/-- The constant-speed lift `X_Y = Y + φ_Y t` of a normal field. -/
def constantSpeedLift (L lam : ℝ) (Γ Y : ℝ → ℝ³) (s : ℝ) : ℝ³ := Y s + (liftComponent L lam Γ Y s / lam) • deriv Γ s

/-- The finite part of the Biot–Savart field of a loop, in divided differences. -/
def loopField (L : ℝ) (Γ : ℝ → ℝ³) (s : ℝ) : ℝ³ :=
  ∫ h in (-(L / 2))..(L / 2), |h|⁻¹ • (fieldNumerator Γ s h - fieldNumerator Γ s 0)

/-- Its variation in the direction `X`. -/
def loopFieldVariation (L : ℝ) (Γ X : ℝ → ℝ³) (s : ℝ) : ℝ³ :=
  ∫ h in (-(L / 2))..(L / 2), |h|⁻¹ • (fieldVariation Γ X s h - fieldVariation Γ X s 0)

/-- The tangential component `n_Γ` of the field. -/
def tangentialField (L lam : ℝ) (Γ : ℝ → ℝ³) (s : ℝ) : ℝ := ⟪loopField L Γ s, lam⁻¹ • deriv Γ s⟫_ℝ

/-- The variation `Π^⊥ DF(Γ)[X]` of the normal field, before the projection to the normal plane: `D𝒩[X] - n_Γ δt`. -/
def normalFieldVariation (L lam : ℝ) (Γ X : ℝ → ℝ³) (s : ℝ) : ℝ³ :=
  loopFieldVariation L Γ X s - tangentialField L lam Γ s • lam⁻¹ • (deriv X s - ⟪deriv X s, lam⁻¹ • deriv Γ s⟫_ℝ • lam⁻¹ • deriv Γ s)

end GPFilament
