/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Conclusion.ProfileFrame

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace Matrix Topology

namespace GPFilament.TrueProfile

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def normalLinear (a b : ℝ³) : ℝ² →L[ℝ] ℝ³ :=
  (ContinuousLinearMap.smulRight (EuclideanSpace.proj 0) a) +
    (ContinuousLinearMap.smulRight (EuclideanSpace.proj 1) b)

theorem normalLinear_apply (a b : ℝ³) (y : ℝ²) : normalLinear a b y = y 0 • a + y 1 • b := rfl

theorem normalLinear_le (a b : ℝ³) : ‖normalLinear a b‖ ≤ ‖a‖+‖b‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro y
  rw [normalLinear_apply]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul]
  calc
    _ ≤ ‖y‖*‖a‖ + ‖y‖*‖b‖ := add_le_add
      (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le y 0) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le y 1) (norm_nonneg _))
    _ = _ := by ring

theorem normalLinear_sub (a b c d : ℝ³) :
    normalLinear a b - normalLinear c d = normalLinear (a-c) (b-d) := by
  apply ContinuousLinearMap.ext
  intro y
  change normalLinear a b y - normalLinear c d y = _
  simp only [normalLinear_apply,smul_sub]
  abel

theorem compare_compositions {f : ℝ³ → ℂ} (hf : ContDiff ℝ ∞ f)
    {K₁ K₂ : ℝ} (h₁ : ∀ x, ‖fderiv ℝ f x‖ ≤ K₁)
    (h₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ K₂)
    (c c' : ℝ³) (A A' : ℝ² →L[ℝ] ℝ³) (y : ℝ²) :
    let x := c + A y
    let x' := c' + A' y
    let e := fun z ↦ f (c' + A' z) - f (c + A z)
    ‖e y‖ + ‖fderiv ℝ e y‖ ≤ K₁*‖x'-x‖ + K₂*‖x'-x‖*‖A'‖ + K₁*‖A'-A‖ := by
  dsimp only
  let x := c + A y
  let x' := c' + A' y
  have H := hf.differentiable (by simp)
  have HD := (hf.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).differentiable (by simp)
  have hv : ‖f x' - f x‖ ≤ K₁*‖x'-x‖ :=
    (convex_univ : Convex ℝ (univ : Set ℝ³)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ H z) (fun z _ ↦ h₁ z) (mem_univ _) (mem_univ _)
  have hD : ‖fderiv ℝ f x' - fderiv ℝ f x‖ ≤ K₂*‖x'-x‖ :=
    (convex_univ : Convex ℝ (univ : Set ℝ³)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ HD z) (fun z _ ↦ h₂ z) (mem_univ _) (mem_univ _)
  have ha := A.hasFDerivAt.const_add c (x := y)
  have ha' := A'.hasFDerivAt.const_add c' (x := y)
  have he := ((H x').hasFDerivAt.comp y ha').sub ((H x).hasFDerivAt.comp y ha)
  have heq : (fderiv ℝ f x').comp A' - (fderiv ℝ f x).comp A =
      (fderiv ℝ f x' - fderiv ℝ f x).comp A' + (fderiv ℝ f x).comp (A'-A) := by
    apply ContinuousLinearMap.ext
    intro z
    change fderiv ℝ f x' (A' z) - fderiv ℝ f x (A z) =
      (fderiv ℝ f x' (A' z) - fderiv ℝ f x (A' z)) + fderiv ℝ f x (A' z-A z)
    rw [map_sub]
    abel
  have hE : ‖(fderiv ℝ f x').comp A' - (fderiv ℝ f x).comp A‖ ≤
      K₂*‖x'-x‖*‖A'‖ + K₁*‖A'-A‖ := by
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _)))
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (h₁ x) (norm_nonneg _))))
  have he' : HasFDerivAt (fun z ↦ f (c' + A' z) - f (c + A z)) _ y := he
  rw [he'.fderiv]
  linarith only [hv,hE]

theorem affine_perturbation {e : ℝ³ → ℂ} (he : ContDiff ℝ ∞ e)
    {K : ℝ} (h₀ : ∀ x, ‖e x‖ ≤ K) (h₁ : ∀ x, ‖fderiv ℝ e x‖ ≤ K)
    (c : ℝ³) (A : ℝ² →L[ℝ] ℝ³) (y : ℝ²) :
    ‖e (c+A y)‖ + ‖fderiv ℝ (fun z ↦ e (c+A z)) y‖ ≤ K + K*‖A‖ := by
  have HD : HasFDerivAt (fun z ↦ e (c+A z)) ((fderiv ℝ e (c+A y)).comp A) y :=
    ((he.differentiable (by simp) _).hasFDerivAt.comp y (A.hasFDerivAt.const_add c))
  rw [HD.fderiv]
  exact add_le_add (h₀ _) ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (h₁ _) (norm_nonneg _)))

theorem derivative_norm_one {f : ℝ³ → ℂ} (x : ℝ³) :
    ‖iteratedFDeriv ℝ 1 f x‖ = ‖fderiv ℝ f x‖ := by
  rw [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_zero]

theorem derivative_norm_two {f : ℝ³ → ℂ} (x : ℝ³) :
    ‖iteratedFDeriv ℝ 2 f x‖ = ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  rw [← norm_iteratedFDeriv_fderiv,← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_zero]

end GPFilament.TrueProfile
