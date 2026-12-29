/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerField

/-! # Exact splitting of the scaled phase into its leading part and remainder -/

@[expose] public noncomputable section

open Set Function
open scoped InnerProductSpace

namespace GPFilament.InnerField

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} {L ε R : ℝ} {w : ℝ → ℝ} {lam : P → ℝ}
variable {γ e₁ e₂ : ℝ → P → ℝ³}
variable {Φ : ℝ → P → ℝ² → ℝ} {β : ℝ → P → ℝ}

theorem phaseJet_unscaled (v : ℝ × P) (hℓ : L * lam v.2 ≠ 0) {z : ℝ²} (hz : z ≠ 0) :
    phaseJet L (lam v.2) (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 z =
      (1/2:ℝ) * (⟪frameDrift L 1 lam γ e₁ e₂ v,z⟫_ℝ -
        ⟪rotPlane (frameCurvature lam γ e₁ e₂ v),z⟫_ℝ * Real.log ‖z‖) := by
  rw [phaseJet,frameDrift,inner_add_left,real_inner_smul_left,div_one,
    Real.log_div hℓ (norm_ne_zero_iff.mpr hz),frameCurvature,
    inner_add_right,real_inner_smul_right,real_inner_smul_right,innerPlane]
  simp only [normalComponents,innerPlane,Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

theorem phaseJet_scaled (hε : 0 < ε) (v : ℝ × P) (hℓ : L * lam v.2 ≠ 0) (y : ℝ²) :
    phaseCutoff y * phaseJet L (lam v.2) (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 (ε • y) =
      ε * leadingPhase (frameCurvature lam γ e₁ e₂ v) (frameDrift L ε lam γ e₁ e₂ v) y := by
  by_cases hy : ‖y‖ ≤ 1
  · simp [leadingPhase,LeadingProfile.cutoff_zero hy]
  have hy₀ : 0 < ‖y‖ := zero_lt_one.trans (lt_of_not_ge hy)
  have he (z : ℝ²) :
      ⟪loopField L (γ · v.2) v.1, z 0 • e₁ v.1 v.2 + z 1 • e₂ v.1 v.2⟫_ℝ =
      ⟪normalComponents (e₁ · v.2) (e₂ · v.2) v.1 (loopField L (γ · v.2) v.1), z⟫_ℝ := by
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,
      innerPlane]
    simp only [normalComponents,Matrix.cons_val_zero,Matrix.cons_val_one]
    ring
  rw [phaseJet,he,leadingPhase,frameDrift,inner_add_left,real_inner_smul_left,
    real_inner_smul_right,real_inner_smul_right,norm_smul,Real.norm_of_nonneg hε.le,← div_div,
    Real.log_div (div_ne_zero hℓ hε.ne') hy₀.ne',frameCurvature]
  ring

theorem exponent_split (hε : 0 < ε) (v : ℝ × P) (hℓ : L * lam v.2 ≠ 0) (y : ℝ²) :
    innerExponent w ε R Φ β v y =
      Complex.I * ((β v.1 v.2 + ε * leadingPhase (frameCurvature lam γ e₁ e₂ v)
        (frameDrift L ε lam γ e₁ e₂ v) y +
        phaseCutoff y * (Φ v.1 v.2 (ε • y) - β v.1 v.2 -
          phaseJet L (lam v.2) (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 (ε • y)) : ℝ) : ℂ) -
        (((1 - matchingCutoff (R / 2) y) * Real.log (w ‖y‖) : ℝ) : ℂ) := by
  unfold innerExponent
  rw [← phaseJet_scaled hε v hℓ y]
  push_cast
  ring

end GPFilament.InnerField
