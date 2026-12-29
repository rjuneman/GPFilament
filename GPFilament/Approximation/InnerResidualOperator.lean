/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerField
public import GPFilament.Approximation.UpdateResidual

/-! # The stage residual is determined by the underlying tube operator -/

@[expose] public noncomputable section

open Set Function Metric
open scoped ContDiff

namespace GPFilament.InnerField

open ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {w : ℝ → ℝ} {ε a R T : ℝ} {K : Set P}
variable {γ e₁ e₂ : ℝ → ℝ × P → ℝ³}
variable {𝒯 𝒯' : TubeCoefficients (ℝ × P)}

theorem residual_eq_of_curveOperator (hw : IsVortexProfile w)
    (h𝒯 : IsCurveOperator ε a R T K γ e₁ e₂ 𝒯)
    (h𝒯' : IsCurveOperator ε a R T K γ e₁ e₂ 𝒯')
    {κ Ξ : ℝ × (ℝ × P) → ℝ² → ℂ}
    (hκ : Smooth (Icc 0 T ×ˢ K) (ball 0 R) κ)
    (hΞ : Smooth (Icc 0 T ×ˢ K) (ball 0 R) Ξ)
    (s : ℝ) {v : ℝ × P} (hv : v ∈ Icc 0 T ×ˢ K) {y : ℝ²} (hy : y ∈ ball 0 R) :
    stageResidual w 𝒯 (Icc 0 T ×ˢ K) κ Ξ (s,v) y =
      stageResidual w 𝒯' (Icc 0 T ×ˢ K) κ Ξ (s,v) y := by
  let g (v : ℝ × (ℝ × P)) (y : ℝ²) := Complex.exp (κ v y) * innerFactor w (Ξ v) y
  have hW : Smooth (Icc 0 T ×ˢ K) (ball 0 R) (vortexFamily w) :=
    (hw.toGL.contDiff_vortex.comp contDiff_snd).contDiffOn
  have hg : Smooth (Icc 0 T ×ˢ K) (ball 0 R) g := by
    unfold g innerFactor
    exact hκ.cexp.mul ((hW.add (cutPart_smooth hΞ)).mul (logFamily_smooth hw isOpen_ball hΞ).cexp)
  have he := (h𝒯 g hg s v.1 hv.1 v.2 hv.2 y hy).symm.trans (h𝒯' g hg s v.1 hv.1 v.2 hv.2 y hy)
  exact congrArg (fun z : ℂ ↦ z / Complex.exp (κ (s,v) y + logPart w (Ξ (s,v)) y)) he

end GPFilament.InnerField
