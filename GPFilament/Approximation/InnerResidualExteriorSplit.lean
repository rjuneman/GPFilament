/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerResidualCutCorrection
public import GPFilament.Approximation.InnerResidualExterior

/-! # Cancellation of the exterior leading source after the planar correction -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace Laplacian

namespace GPFilament.InnerField

open LeadingProfile

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem exterior_leading_cancel {w : ℝ → ℝ} (hw : IsVortexProfile w)
    {L lam ε R R₁ : ℝ} (hL : 0 < L) (hε : 0 < ε) (hR : 0 < R)
    (hR₁ : 8 ≤ R₁) (hRR₁ : R ≤ R₁) {c e₁ e₂ X : ℝ → ℝ³}
    (hf : IsFramedCurve lam c e₁ e₂) (s : ℝ) (b : ℝ²) {y : ℝ²} (hy : 2 < ‖y‖) :
    let k := normalCurvature lam c e₁ e₂ s
    let χ := matchingCutoff (R/2)
    let u := fun z ↦ (χ z : ℂ)
    let F := fun z ↦ (ε : ℂ)*firstCorrection hw R₁ k b z
    let z := ε • y
    let f := curveDefect w L lam ε R₁ c e₁ e₂ X s
    let E := (2:ℝ) • normalComponents e₁ e₂ s
      (loopBiotSavart L c (tubePoint c e₁ e₂ s z) - biotSavartMain L lam c e₁ e₂ s z)
    (ε : ℂ)*firstSource w L lam ε c e₁ e₂ X s y +
      GLSolvability.linearizedOp w (fun z ↦ u z*F z) y -
      Complex.I * ε * fderiv ℝ (vortex w) y f =
        (ε : ℂ)*(1-u y)*leadingSource w R₁ k b y +
        Complex.I * ε * fderiv ℝ (vortex w) y E +
        (Δ u) y * F y +
        2*∑ j : Fin 2, fderiv ℝ u y (EuclideanSpace.single j 1) * fderiv ℝ F y (EuclideanSpace.single j 1) := by
  dsimp only
  rw [firstSource_split (R₁ := R₁) hw hL hε hf s hy b,
    cutCorrection_commutator hw hR hR₁ hRR₁]
  simp only [solvableSource,dual_zero hy.le,Complex.ofReal_zero,zero_mul,sub_zero]
  ring

end GPFilament.InnerField
