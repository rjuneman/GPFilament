/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerResidualOperator
public import GPFilament.Approximation.UpdateOperatorBounds

/-! # Exact algebra for the residual before the planar correction -/

@[expose] public noncomputable section

open Set Function Metric
open scoped ContDiff Laplacian

namespace GPFilament.InnerField

open ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {K : Set P}
variable {w : ℝ → ℝ} {D : Set ℝ²}

theorem residual_base (hw : IsVortexProfile w) (hK : UniqueDiffOn ℝ K) (hD : IsOpen D)
    {𝒯 : TubeCoefficients P} {κ : Family P} (hκ : Smooth K D κ)
    {v : ℝ × P} (hv : v ∈ uSet K) {y : ℝ²} (hy : y ∈ D) :
    let W := vortexFamily (P := P) w
    stageResidual w 𝒯 K κ 0 v y =
      opError 𝒯 K W v y + symGamma 𝒯 K κ W v y +
        (op 𝒯 K κ v y + gamma 𝒯 K κ κ v y) * W v y -
        ((Real.exp (2*(κ v y).re) - 1 : ℝ) : ℂ) * (‖W v y‖^2 : ℝ) * W v y := by
  dsimp only
  let W := vortexFamily (P := P) w
  have hW : Smooth K D W := (hw.toGL.contDiff_vortex.comp contDiff_snd).contDiffOn
  have hlog : logFamily w (0 : Family P) = 0 := by
    funext x z
    simp [logFamily,logPart]
  have hcut : cutPart (0 : Family P) = 0 := by
    funext x z
    simp [cutPart]
  rw [stageResidual_eq hw hK hD hκ contDiffOn_const hv hy,hlog,hcut,add_zero,add_zero]
  unfold residualForm opError potential
  simp only [Pi.sub_apply]
  rw [op_flat hD hW hv hy]
  have hV : (Δ (vortex w)) y + ((1-‖vortex w y‖^2 : ℝ) : ℂ) * vortex w y = 0 :=
    hw.laplacian_vortex y
  have hV' : (Δ (vortexFamily (P := P) w v)) y =
      -((1-‖vortexFamily (P := P) w v y‖^2 : ℝ) : ℂ) * vortexFamily (P := P) w v y := by
    change (Δ (vortex w)) y = -((1-‖vortex w y‖^2 : ℝ) : ℂ) * vortex w y
    linear_combination hV
  rw [hV']
  push_cast
  ring

end GPFilament.InnerField
