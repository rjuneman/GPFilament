/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerResidualLeading
public import GPFilament.Inner.LeadingProfileLinear

/-! # The planar equation and the matching-cutoff commutator -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace Laplacian

namespace GPFilament.InnerField

open LeadingProfile

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem linearizedOp_real_mul {f : ℝ² → ℂ} {χ : ℝ² → ℝ} {w : ℝ → ℝ}
    {y : ℝ²} (hf : ContDiffAt ℝ 2 f y) (hχ : ContDiffAt ℝ 2 χ y) :
    GLSolvability.linearizedOp w (fun z ↦ (χ z : ℂ)*f z) y =
      (χ y : ℂ)*GLSolvability.linearizedOp w f y +
        (Δ (fun z ↦ (χ z : ℂ))) y * f y +
          2 * ∑ j : Fin 2, fderiv ℝ (fun z ↦ (χ z : ℂ)) y (EuclideanSpace.single j 1) *
            fderiv ℝ f y (EuclideanSpace.single j 1) := by
  let c := Complex.ofRealCLM ∘ χ
  have hc : ContDiffAt ℝ 2 c y := Complex.ofRealCLM.contDiff.contDiffAt.comp y hχ
  change GLSolvability.linearizedOp w (fun z ↦ c z * f z) y = _
  unfold GLSolvability.linearizedOp
  rw [laplacian_mul hc hf (EuclideanSpace.basisFun (Fin 2) ℝ)]
  have he : ⟪GLSolvability.vortex w y,c y * f y⟫_ℝ =
      χ y * ⟪GLSolvability.vortex w y,f y⟫_ℝ := by
    change ⟪GLSolvability.vortex w y,(χ y : ℂ) * f y⟫_ℝ = _
    rw [← Complex.real_smul,real_inner_smul_right]
  rw [he,Complex.ofReal_mul]
  simp only [EuclideanSpace.basisFun_apply]
  change ((Δ c) y * f y + c y * (Δ f) y +
    2 * ∑ j : Fin 2, fderiv ℝ c y (EuclideanSpace.single j 1) * fderiv ℝ f y (EuclideanSpace.single j 1)) + _ - _ =
    c y * _ + (Δ c) y * f y +
    2 * ∑ j : Fin 2, fderiv ℝ c y (EuclideanSpace.single j 1) * fderiv ℝ f y (EuclideanSpace.single j 1)
  dsimp only [c,Function.comp_apply,Complex.ofRealCLM_apply]
  ring

theorem cutCorrection_commutator {w : ℝ → ℝ} (hw : IsVortexProfile w)
    {R R₁ ε : ℝ} (hR : 0 < R) (hR₁ : 8 ≤ R₁) (hRR₁ : R ≤ R₁)
    (k b : ℝ²) (y : ℝ²) :
    let χ := matchingCutoff (R/2)
    let f := fun z ↦ (ε : ℂ) * firstCorrection hw R₁ k b z
    let u := fun z ↦ (χ z : ℂ)
    GLSolvability.linearizedOp w (fun z ↦ u z * f z) y =
      -((χ y : ℂ)*ε) * solvableSource w R₁ (leadingSource w R₁ k b) y +
        (Δ u) y * f y +
          2 * ∑ j : Fin 2, fderiv ℝ u y (EuclideanSpace.single j 1) *
            fderiv ℝ f y (EuclideanSpace.single j 1) := by
  dsimp only
  let χ := matchingCutoff (R/2)
  let f := fun z ↦ (ε : ℂ) * firstCorrection hw R₁ k b z
  have hf : ContDiff ℝ ∞ (firstCorrection hw R₁ k b) := by
    change ContDiff ℝ ∞ ((fun p : (ℝ² × ℝ²) × ℝ² ↦
      firstCorrection hw R₁ p.1.1 p.1.2 p.2) ∘ fun z ↦ ((k,b),z))
    exact (firstCorrection_equation hw hR₁).1.comp (contDiff_const.prodMk contDiff_id)
  have hfc : ContDiff ℝ ∞ f := contDiff_const.mul hf
  rw [linearizedOp_real_mul (hfc.contDiffAt.of_le (by simp))
    ((Matching.cutoff_smooth (R/2)).contDiffAt.of_le (by simp))]
  change (χ y : ℂ) * GLSolvability.linearizedOp w f y + _ + _ =
    -((χ y : ℂ)*ε) * solvableSource w R₁ (leadingSource w R₁ k b) y + _ + _
  have H (h : ‖y‖ ≤ 7/8*R₁) : GLSolvability.linearizedOp w f y =
      -(ε : ℂ)*solvableSource w R₁ (leadingSource w R₁ k b) y := by
    have he : f = ε • firstCorrection hw R₁ k b := funext (fun z ↦ Complex.real_smul.symm)
    rw [he,GLSolvability.linearizedOp_smul (hf.contDiffAt.of_le (by simp)) ε,
      (firstCorrection_equation hw hR₁).2.2.2 k b y h,Complex.real_smul]
    ring
  by_cases hy : ‖y‖ ≤ 7/8*R₁
  · rw [H hy]
    simp only [f]
    ring
  · have hχ : χ y = 0 := Matching.cutoff_zero (by positivity) (by linarith [lt_of_not_ge hy])
    rw [hχ]
    simp [f]

end GPFilament.InnerField
