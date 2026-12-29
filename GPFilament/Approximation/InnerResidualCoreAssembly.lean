/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerResidualLeading
public import GPFilament.Approximation.InnerResidualCoreBounds
public import GPFilament.Approximation.InnerResidualTime
public import GPFilament.Inner.LeadingProfileLinear

/-! # Assembly of the projected correction and the core residual -/

@[expose] public noncomputable section

open Set Metric Function
open scoped InnerProductSpace ContDiff

namespace GPFilament.InnerField

open LeadingProfile ProfileUpdate SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem corrected_core_assembly {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {w : ℝ → ℝ} (hw : IsVortexProfile w) {K : Set P} {ε L R R₁ : ℝ} {n : ℕ}
    {lam : P → ℝ} {γ e₁ e₂ X : ℝ → P → ℝ³} {T : TubeCoefficients P} {κ : Family P}
    {A B C : ℝ} (hK : UniqueDiffOn ℝ K) (hR : 20 ≤ R) (hRR₁ : R ≤ R₁) :
    let V := ball (0:ℝ²) 5
    let k := frameCurvature lam γ e₁ e₂
    let b := frameDrift L ε lam γ e₁ e₂
    let Ξ := cutProfile R (innerCorrection hw L ε R₁ lam γ e₁ e₂)
    let p (v : ℝ × P) (y : ℝ²) := ε * leadingPhase (k v) (b v) y
    let drift (v : ℝ × P) (y : ℝ²) :=
      -(ε : ℂ)*fderiv ℝ (vortex w) y (k v) - Complex.I*ε*fderiv ℝ (vortex w) y
        (|Real.log ε| • normalComponents (e₁ · v.2) (e₂ · v.2) v.1 (X v.1 v.2))
    let defect (v : ℝ × P) (y : ℝ²) :=
      Complex.I * ε * fderiv ℝ (vortex w) y
        (curveDefect w L (lam v.2) ε R₁ (γ · v.2) (e₁ · v.2) (e₂ · v.2) (X · v.2) v.1)
    IsSymbol n A 0 (uSet K) V (fun v y ↦ stageResidual w T K κ 0 v y -
      GLSolvability.linearizedOp w (fun z ↦ Complex.I * (p v z : ℂ) * vortex w z) y - drift v y) →
    IsSymbol n B 0 (uSet K) V (fun v y ↦ stageResidual w T K κ Ξ v y -
      stageResidual w T K κ 0 v y - GLSolvability.linearizedOp w (Ξ v) y) →
    IsSymbol n C 0 (uSet K) V (fun v y ↦ (ε : ℂ) * dualCutoff y *
      fderiv ℝ (vortex w) y (dualCoefficients w R₁ (leadingSource w R₁ (k v) (b v)))) →
    IsSymbol n (A+B+C) 0 (uSet K) V (fun v y ↦ stageResidual w T K κ Ξ v y-defect v y) := by
  dsimp only
  intro h₁ h₂ h₃
  have hS : UniqueDiffOn ℝ (uSet K) := uniqueDiffOn_univ.prod hK
  refine symbol_congr ((h₁.add hS isOpen_ball h₂).add hS isOpen_ball h₃) ?_
  intro z hz
  have hy := mem_ball_zero_iff.mp hz.2
  have H := leading_residual_cancel (L := L) (ε := ε) (lam := lam) (γ := γ) (e₁ := e₁) (e₂ := e₂) hw
    (by linarith : 0 < R) (by linarith : 8 ≤ R₁) hRR₁ (X · z.1.2) z.1
    (show ‖z.2‖ < 7/16*R by linarith)
  dsimp only at H
  have hP : (fun y ↦ Complex.I * ((ε * leadingPhase (frameCurvature lam γ e₁ e₂ z.1)
        (frameDrift L ε lam γ e₁ e₂ z.1) y : ℝ) : ℂ) * vortex w y) =
      ε • (fun y ↦ Complex.I * (leadingPhase (frameCurvature lam γ e₁ e₂ z.1)
        (frameDrift L ε lam γ e₁ e₂ z.1) y : ℂ) * vortex w y) := by
    funext y
    simp only [Pi.smul_apply,Complex.real_smul,Complex.ofReal_mul]
    ring
  have hsm : ContDiff ℝ ∞ (fun y ↦ Complex.I * (leadingPhase (frameCurvature lam γ e₁ e₂ z.1)
      (frameDrift L ε lam γ e₁ e₂ z.1) y : ℂ) * vortex w y) :=
    field_smooth hw _ _
  simp only [uncurry]
  rw [hP,GLSolvability.linearizedOp_smul (hsm.contDiffAt.of_le (by simp)) ε,
    Complex.real_smul,map_smul,Complex.real_smul] at *
  linear_combination -H

end GPFilament.InnerField
