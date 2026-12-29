/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.Stage
public import GPFilament.Approximation.CalculusJets
public import GPFilament.Phase.ResidualTube
public import GPFilament.Phase.Geometry
public import GPFilament.Phase.Quantitative

@[expose] public noncomputable section

open Set Function Metric
open scoped ContDiff InnerProductSpace Matrix Real

namespace GPFilament.TubeOperator

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

abbrev Data := ℝ³ × ℝ³ × ℝ³ × ℝ³ × ℝ³ × ℝ³ × ℝ³ × ℝ³ × ℝ³ × ℝ³ × ℝ³

def tangent (u : Data) : ℝ³ := u.1
def acceleration (u : Data) : ℝ³ := u.2.1
def third (u : Data) : ℝ³ := u.2.2.1
def firstFrame (u : Data) : ℝ³ := u.2.2.2.1
def secondFrame (u : Data) : ℝ³ := u.2.2.2.2.1
def firstSlope (u : Data) : ℝ³ := u.2.2.2.2.2.1
def secondSlope (u : Data) : ℝ³ := u.2.2.2.2.2.2.1
def firstAccel (u : Data) : ℝ³ := u.2.2.2.2.2.2.2.1
def velocity (u : Data) : ℝ³ := u.2.2.2.2.2.2.2.2.1
def firstVelocity (u : Data) : ℝ³ := u.2.2.2.2.2.2.2.2.2.1
def secondVelocity (u : Data) : ℝ³ := u.2.2.2.2.2.2.2.2.2.2

def rotate (z : ℝ²) : ℝ² := !₂[-z 1,z 0]

def curvature (u : Data) (j : Fin 2) : ℝ :=
  ⟪acceleration u, ![firstFrame u,secondFrame u] j⟫_ℝ / ‖tangent u‖^2

def curvatureSlope (u : Data) (j : Fin 2) : ℝ :=
  (⟪third u, ![firstFrame u,secondFrame u] j⟫_ℝ +
    ⟪acceleration u, ![firstSlope u,secondSlope u] j⟫_ℝ) / ‖tangent u‖^2

def omega (u : Data) : ℝ := ⟪firstSlope u, secondFrame u⟫_ℝ

def omegaSlope (u : Data) : ℝ :=
  ⟪firstAccel u, secondFrame u⟫_ℝ + ⟪firstSlope u, secondSlope u⟫_ℝ

def omegaTime (u : Data) : ℝ := ⟪firstVelocity u, secondFrame u⟫_ℝ

def factor (u : Data) (z : ℝ²) : ℝ := 1 - ∑ j : Fin 2, curvature u j * z j

def invMetric (u : Data) (z : ℝ²) : ℝ := (‖tangent u‖ * factor u z)⁻¹

def invMetricHorizontal (u : Data) (z : ℝ²) : ℝ :=
  invMetric u z ^ 2 * ‖tangent u‖ *
    (∑ j : Fin 2, (curvatureSlope u j * z j - omega u * curvature u j * rotate z j))

def axialVelocity (u : Data) (z : ℝ²) : ℝ :=
  invMetric u z *
    ⟪velocity u + z 0 • firstVelocity u + z 1 • secondVelocity u,
      ‖tangent u‖⁻¹ • tangent u⟫_ℝ

def driftReal (u : Data) (z : ℝ²) (j : Fin 2) : ℝ :=
  -‖tangent u‖ * invMetric u z * curvature u j -
    invMetric u z * invMetricHorizontal u z * omega u * rotate z j +
    invMetric u z ^ 2 * (-omegaSlope u * rotate z j - omega u ^ 2 * z j)

def driftImag (u : Data) (z : ℝ²) (j : Fin 2) : ℝ :=
  -⟪velocity u, ![firstFrame u,secondFrame u] j⟫_ℝ +
    (axialVelocity u z * omega u - omegaTime u) * rotate z j

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

def timeVelocity (a : ℝ) (K : Set (ℝ × P)) (f : ℝ → ℝ × P → ℝ³)
    (s : ℝ) (v : ℝ × P) : ℝ³ :=
  a⁻¹ • fderivWithin ℝ (f s) K v (1,0)

def sample (a : ℝ) (K : Set (ℝ × P)) (γ e₁ e₂ : ℝ → ℝ × P → ℝ³)
    (p : ℝ × (ℝ × P)) : Data :=
  let c := (γ · p.2)
  let n₁ := (e₁ · p.2)
  let n₂ := (e₂ · p.2)
  (deriv c p.1, deriv (deriv c) p.1, deriv (deriv (deriv c)) p.1, n₁ p.1, n₂ p.1,
    deriv n₁ p.1, deriv n₂ p.1, deriv (deriv n₁) p.1, timeVelocity a K γ p.1 p.2,
    timeVelocity a K e₁ p.1 p.2, timeVelocity a K e₂ p.1 p.2)

def coefficients (ε a : ℝ) (u : ℝ × (ℝ × P) → Data) : TubeCoefficients (ℝ × P) where
  σ := if a = 1 then 0 else √2 * ε
  τ := (1,0)
  a p y := ε^2 * invMetric (u p) (ε • y)^2
  a₁ j p y := -2 * ε^2 * invMetric (u p) (ε • y)^2 * omega (u p) * rotate y j
  a₂ j l p y := ε^2 * invMetric (u p) (ε • y)^2 * omega (u p)^2 * rotate y j * rotate y l
  b i p y := if i = 0 then
    (ε^2 * invMetric (u p) (ε • y) * invMetricHorizontal (u p) (ε • y) : ℝ) -
      Complex.I * (ε^2 * |Real.log ε| * axialVelocity (u p) (ε • y) : ℝ)
    else if a = 1 then Complex.I * (ε^2 * |Real.log ε| : ℝ) else 0
  b₁ j p y := (ε * driftReal (u p) (ε • y) j : ℝ) +
    Complex.I * (ε * |Real.log ε| * driftImag (u p) (ε • y) j : ℝ)

end GPFilament.TubeOperator
