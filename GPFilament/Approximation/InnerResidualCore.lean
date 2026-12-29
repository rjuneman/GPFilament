/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerResidualBase
public import GPFilament.Inner.LeadingProfileLinear

/-! # The pure imaginary phase term in the core linearization -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace Laplacian Topology

namespace GPFilament.InnerField

open ProfileUpdate LeadingProfile

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
variable {w : ℝ → ℝ}

theorem imaginary_linearized (hw : IsVortexProfile w) {p : ℝ² → ℝ} {y : ℝ²}
    (hp : ContDiffAt ℝ 2 p y) :
    let b := fun z ↦ Complex.I * (p z : ℂ)
    let W := vortex w
    GLSolvability.linearizedOp w (fun z ↦ b z * W z) y =
      (Δ b) y * W y +
        2 * ∑ j : Fin 2, fderiv ℝ b y (EuclideanSpace.single j 1) *
          fderiv ℝ W y (EuclideanSpace.single j 1) := by
  dsimp only
  let L : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
  let b := L ∘ p
  let W := vortex w
  have hb : ContDiffAt ℝ 2 b y := L.contDiff.contDiffAt.comp y hp
  have hW : ContDiffAt ℝ 2 W y := hw.toGL.contDiff_vortex.contDiffAt.of_le (by simp)
  have he : ⟪W y,b y * W y⟫_ℝ = 0 := by
    change ⟪W y,(Complex.I * (p y : ℂ)) * W y⟫_ℝ = 0
    simp [Complex.inner,Complex.mul_re,Complex.mul_im]
    ring
  change GLSolvability.linearizedOp w (fun z ↦ b z * W z) y = _
  unfold GLSolvability.linearizedOp
  rw [laplacian_mul hb hW (EuclideanSpace.basisFun (Fin 2) ℝ)]
  change _ + ((1-‖W y‖^2 : ℝ) : ℂ) * (b y*W y) -
    2 * (⟪W y,b y*W y⟫_ℝ : ℂ)*W y = _
  rw [he]
  simp only [EuclideanSpace.basisFun_apply,Complex.ofReal_zero,mul_zero,zero_mul,sub_zero]
  change (Δ b) y * W y + b y * (Δ W) y +
    2 * ∑ j : Fin 2, fderiv ℝ b y (EuclideanSpace.single j 1) *
      fderiv ℝ W y (EuclideanSpace.single j 1) + _ =
    (Δ b) y * W y + 2 * ∑ j : Fin 2, fderiv ℝ b y (EuclideanSpace.single j 1) *
      fderiv ℝ W y (EuclideanSpace.single j 1)
  have hV : (Δ W) y + ((1-‖W y‖^2 : ℝ) : ℂ) * W y = 0 := hw.laplacian_vortex y
  linear_combination b y * hV

theorem core_residual_split {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : Set P} {V : Set ℝ²} {𝒯 : TubeCoefficients P} (hw : IsVortexProfile w)
    (hK : UniqueDiffOn ℝ K) (hV : IsOpen V) {κ : Family P}
    {p : ℝ × P → ℝ² → ℝ} (hκ : Smooth K V κ)
    (hp : Smooth K V (fun v y ↦ Complex.I * (p v y : ℂ))) (v : ℝ × P) (hv : v ∈ uSet K)
    (y : ℝ²) (hy : y ∈ V) (hp₂ : ContDiffAt ℝ 2 (p v) y)
    (hκ₀ : (κ v y).re = 0) :
    let W := vortexFamily (P := P) w
    let l : Family P := fun v y ↦ Complex.I * (p v y : ℂ)
    let r : Family P := κ - l
    stageResidual w 𝒯 K κ 0 v y -
      GLSolvability.linearizedOp w (fun z ↦ l v z * W v z) y =
      opError 𝒯 K W v y + symGammaError 𝒯 K κ W v y + symGamma flat K r W v y +
        (opError 𝒯 K κ v y + op flat K r v y + gamma 𝒯 K κ κ v y) * W v y := by
  dsimp only
  let l : Family P := fun v y ↦ Complex.I * (p v y : ℂ)
  let r : Family P := κ-l
  let W := vortexFamily (P := P) w
  have hl : Smooth K V l := hp
  have hr : Smooth K V r := hκ.sub hl
  have hW : Smooth K V W := (hw.toGL.contDiff_vortex.comp contDiff_snd).contDiffOn
  have ha : l+r = κ := by unfold r; abel
  have hOp : op flat K κ v y = op flat K l v y + op flat K r v y := by
    rw [← ha,op_add hK hV hl hr hv hy]
  have hGamma : symGamma flat K κ W v y = symGamma flat K l W v y + symGamma flat K r W v y := by
    rw [← ha]
    unfold symGamma
    rw [gamma_add_left hK hV hl hr hv hy,gamma_add_right hK hV hl hr hv hy]
    ring
  have hLin : GLSolvability.linearizedOp w (fun z ↦ l v z*W v z) y =
      op flat K l v y * W v y + symGamma flat K l W v y := by
    have H := imaginary_linearized hw hp₂
    change GLSolvability.linearizedOp w (fun z ↦ l v z * W v z) y =
      (Δ (l v)) y * W v y + 2 * ∑ i : Fin 2, normalDeriv i l v y * normalDeriv i W v y at H
    rw [H,op_flat hV hl hv hy]
    unfold symGamma gamma secondSum flat
    simp only [Pi.zero_apply,zero_mul,add_zero,Finset.sum_const_zero,Complex.ofReal_zero,D]
    simp only [Fin.sum_univ_two]
    ring
  rw [residual_base hw hK hV hκ hv hy,hκ₀,hLin,symGammaError_eq]
  unfold opError
  simp only [mul_zero,Real.exp_zero,sub_self,Complex.ofReal_zero,zero_mul,sub_zero,Pi.sub_apply]
  rw [hOp,hGamma]
  ring

end GPFilament.InnerField
