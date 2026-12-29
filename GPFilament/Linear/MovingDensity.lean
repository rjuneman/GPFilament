/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.SchrodingerJets

/-! # The Eulerian densities of the moving form -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace Laplacian

namespace GPFilament

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e" => fun i : Fin 3 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ³)

/-- The divergence of a vector field. -/
def fieldDivergence (Y : ℝ³ → ℝ³) (x : ℝ³) : ℝ := ∑ i, fderiv ℝ Y x (e i) i

/-- The density of the moving form (`linear-eq-eulerianform`), polarised. The current `Im (h̄ ∂h)` is written as `⟪i h, ∂h⟫`. -/
def movingDensity (c : ℝ) (V : ℝ³ → ℂ) (Y : ℝ³ → ℝ³) (θ : ℝ³ → ℝ) (h k : ℝ³ → ℂ) (x : ℝ³) : ℝ :=
  ∑ i, ⟪fderiv ℝ h x (e i), fderiv ℝ k x (e i)⟫_ℝ + (‖V x‖ ^ 2 - 1) * ⟪h x, k x⟫_ℝ + 2 * (⟪V x, h x⟫_ℝ * ⟪V x, k x⟫_ℝ)
    - c / 2 * (⟪Complex.I * h x, fderiv ℝ k x (Y x)⟫_ℝ + ⟪Complex.I * k x, fderiv ℝ h x (Y x)⟫_ℝ) + c * θ x * ⟪h x, k x⟫_ℝ

/-- The moving form `𝔟[h, k]`. -/
def movingForm (c : ℝ) (V : ℝ³ → ℂ) (Y : ℝ³ → ℝ³) (θ : ℝ³ → ℝ) (h k : ℝ³ → ℂ) : ℝ := ∫ x, movingDensity c V Y θ h k x

/-- The skew-adjoint transport `Y · ∇h + ½ (div Y) h - i θ h`. -/
def transport (Y : ℝ³ → ℝ³) (θ : ℝ³ → ℝ) (h : ℝ³ → ℂ) (x : ℝ³) : ℂ :=
  fderiv ℝ h x (Y x) + ((fieldDivergence Y x / 2 : ℝ) : ℂ) * h x - Complex.I * θ x * h x

/-- The operator of the moving form: the linearised operator and `i c` times the transport. -/
def movingOperator (c : ℝ) (V : ℝ³ → ℂ) (Y : ℝ³ → ℝ³) (θ : ℝ³ → ℝ) (h : ℝ³ → ℂ) (x : ℝ³) : ℂ :=
  -(Δ h) x + ((‖V x‖ ^ 2 - 1 : ℝ) : ℂ) * h x + ((2 * ⟪V x, h x⟫_ℝ : ℝ) : ℂ) * V x + Complex.I * c * transport Y θ h x

/-- The derivative in time along the motion: `h_t` plus the transport. -/
def movingDeriv (T : ℝ) (Y : ℝ³ → ℝ → ℝ³) (θ : ℝ³ → ℝ → ℝ) (h : ℝ³ → ℝ → ℂ) (x : ℝ³) (t : ℝ) : ℂ :=
  derivWithin (h x) (Icc 0 T) t + transport (Y · t) (θ · t) (h · t) x

/-- The background defect `𝒱 = V_t + Y · ∇V - i θ V` of (`linear-eq-defects`). -/
def backgroundDefect (T : ℝ) (V : ℝ³ → ℝ → ℂ) (Y : ℝ³ → ℝ → ℝ³) (θ : ℝ³ → ℝ → ℝ) (x : ℝ³) (t : ℝ) : ℂ :=
  derivWithin (V x) (Icc 0 T) t + fderiv ℝ (V · t) x (Y x t) - Complex.I * θ x t * V x t

/-- The density of the coefficient derivative (`linear-eq-exactderivative`), before the last integration by parts. -/
def rateDensity (c T : ℝ) (V : ℝ³ → ℝ → ℂ) (Y : ℝ³ → ℝ → ℝ³) (θ : ℝ³ → ℝ → ℝ) (t : ℝ) (h : ℝ³ → ℂ) (x : ℝ³) : ℝ :=
  -2 * ∑ i, ∑ j, fderiv ℝ (Y · t) x (e i) j * ⟪fderiv ℝ h x (e i), fderiv ℝ h x (e j)⟫_ℝ
    - ∑ i, fderiv ℝ (fieldDivergence (Y · t)) x (e i) * ⟪h x, fderiv ℝ h x (e i)⟫_ℝ
    + (c * derivWithin (θ x) (Icc 0 T) t + 2 * ⟪V x t, backgroundDefect T V Y θ x t⟫_ℝ) * ‖h x‖ ^ 2
    + (2 * ∑ i, fderiv ℝ (θ · t) x (e i) * ⟪Complex.I * h x, fderiv ℝ h x (e i)⟫_ℝ
      - c * ⟪Complex.I * h x, fderiv ℝ h x (derivWithin (Y x) (Icc 0 T) t)⟫_ℝ)
    + 4 * (⟪V x t, h x⟫_ℝ * ⟪backgroundDefect T V Y θ x t, h x⟫_ℝ)

/-- The coefficient derivative of the moving form at a fixed field. -/
def formRate (c T : ℝ) (V : ℝ³ → ℝ → ℂ) (Y : ℝ³ → ℝ → ℝ³) (θ : ℝ³ → ℝ → ℝ) (t : ℝ) (h : ℝ³ → ℂ) : ℝ := ∫ x, rateDensity c T V Y θ t h x

/-- Smooth and bounded coefficients of a moving form on `[0, T]`. -/
structure IsMovingData (T : ℝ) (V : ℝ³ → ℝ → ℂ) (Y : ℝ³ → ℝ → ℝ³) (θ : ℝ³ → ℝ → ℝ) : Prop where
  field : IsSlabBounded T V
  velocity (i : Fin 3) : IsSlabBounded T fun x t ↦ ((Y x t i : ℝ) : ℂ)
  phase : IsSlabBounded T fun x t ↦ ((θ x t : ℝ) : ℂ)

end GPFilament
