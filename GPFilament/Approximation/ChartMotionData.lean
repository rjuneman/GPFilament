/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateGeometry
public import GPFilament.Curve.CurveExistenceLaw
public import GPFilament.Curve.CurveExistenceGeometry
public import GPFilament.Phase.Kernel

/-! # Chart families and the reduced constant-speed forcing -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff InnerProductSpace Matrix

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The part of the velocity in the chart that a normal field `Y` along the curve `Γ` produces: the reduced constant-speed lift of `Y` (paper, the map `𝒱` of section 6.7). -/
def chartForcing (L lam : ℝ) (b : Background) (Γ Y : ℝ → ℝ³) (s : ℝ) : ℝ² × ℝ :=
  (!₂[⟪constantSpeedLift L lam Γ Y s, b.e₁ s⟫_ℝ, ⟪constantSpeedLift L lam Γ Y s, b.e₂ s⟫_ℝ],
    circleMean L fun σ ↦ ⟪constantSpeedLift L lam Γ Y σ, deriv b.c σ⟫_ℝ)

/-- A family of backgrounds with bounds for the jets and for the curve itself. -/
structure IsBackgroundFamily (L R 𝔞 δ 𝔠 : ℝ) (n : ℕ) (N : ℝ) (K : Set P) (b : P → Background) : Prop where
  slice : ∀ v ∈ K, (b v).IsSmooth L 𝔞 ∧ (b v).IsBounded L R δ 𝔠
  jet : IsBoundedFamily n (fun _ ↦ N) K fun s v ↦ backgroundJet (b v) δ 𝔠 s
  curve : IsBoundedFamily n (fun _ ↦ N) K fun s v ↦ (b v).c s

/-- A family of states `(f, β)`: periodic, with constant last component, and less than `r` in the first three derivatives. -/
def IsGraphFamily (L r : ℝ) (K : Set P) (u : ℝ → P → ℝ² × ℝ) : Prop :=
  ∀ v ∈ K, Periodic (u · v) L ∧ (∀ s, (u s v).2 = (u 0 v).2) ∧ ∀ s, ∀ i ≤ 3, ‖iteratedDeriv i (u · v) s‖ < r

/-- The tangential components `g` and the speeds `lam` that belong to a family of states. -/
def IsChartFamily (L ρ₁ : ℝ) (K : Set P) (b : P → Background) (u : ℝ → P → ℝ² × ℝ) (g : ℝ → P → ℝ) (lam : P → ℝ) : Prop :=
  ∀ v ∈ K, (b v).IsChart L ρ₁ (fun s ↦ (u s v).1) (u 0 v).2 (g · v) (lam v)

/-- The curve, the two vectors of its periodic frame and its speed. -/
def chartGeometry (L : ℝ) (b : P → Background) (u : ℝ → P → ℝ² × ℝ) (g : ℝ → P → ℝ) (lam : P → ℝ) (s : ℝ) (v : P) : ℝ³ × (ℝ³ × ℝ³) × ℝ :=
  let F := (b v).loopFrame L (lam v) (fun s ↦ (u s v).1) (g · v)
  ((b v).graph (fun s ↦ (u s v).1) (g · v) s, (F.1 s, F.2 s), lam v)

end GPFilament
