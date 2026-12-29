/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TerminalTubeStageFields
public import GPFilament.Linear.TerminalTubeGeometry
import GPFilament.Approximation.UpdateResidual

/-! # The real and imaginary parts of the terminal exponent -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.TerminalTube

open PhaseKernel ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {w : ℝ → ℝ} {L T₀ ϱ : ℝ} {b : ℝ → Background} {S : StageSetting} {X : StageData}
variable {Φ : ℝ → ℝ → ℝ² → ℝ} {βₐ : ℝ → ℝ → ℝ}

theorem stageExp_re (s t : ℝ) (y : ℝ²) :
    (stageExponent w L b S X Φ βₐ (s,t) y).re =
      -(1-matchingCutoff (S.R/2) y)*Real.log (w ‖y‖) - X.β (stagePoint L b S X (s,t) y) t := by
  simp only [stageExponent,innerExponent,Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.I_re,
    Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,one_mul,sub_self,zero_sub]
  ring

theorem stageExp_im (s t : ℝ) (y : ℝ²) :
    (stageExponent w L b S X Φ βₐ (s,t) y).im =
      (βₐ s t + phaseCutoff y*(Φ s t (S.ε • y) - βₐ s t)) + X.α (stagePoint L b S X (s,t) y) t := by
  simp only [stageExponent,innerExponent,Complex.add_im,Complex.sub_im,Complex.mul_im,Complex.I_re,
    Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,one_mul,zero_add,sub_zero]

theorem slow_log_eq (hw : IsVortexProfile w) (s t : ℝ) (y : ℝ²) (hy : 2 < ‖y‖) :
    slowLog hw L b S X Φ βₐ s y t =
      ((-(1-matchingCutoff (S.R/2) y)*Real.log (w ‖y‖) -
        X.β (stagePoint L b S X (s,t/S.c) y) (t/S.c) : ℝ) : ℂ) +
        stageCorrection hw L b S X (s,t/S.c) y / GLSolvability.vortex w y := by
  unfold slowLog
  rw [stageExp_re,logPart,coreCut_zero hy.le,sub_zero,Complex.ofReal_one,one_mul]

theorem slow_core_eq (hw : IsVortexProfile w) (Y : ℝ³ → ℝ → ℝ³) (θ : ℝ³ → ℝ → ℝ)
    (hR : 24 ≤ S.R) (s t : ℝ) (y : ℝ²) (hy : ‖y‖ < 9) :
    (slowTube hw L T₀ ϱ b S X Φ βₐ Y θ).v s y t =
      Complex.exp (-(X.β (stagePoint L b S X (s,t/S.c) y) (t/S.c) : ℂ)) *
        innerFactor w (stageCorrection hw L b S X (s,t/S.c)) y := by
  change Complex.exp (↑(stageExponent w L b S X Φ βₐ (s,t/S.c) y).re : ℂ) *
    innerFactor w (stageCorrection hw L b S X (s,t/S.c)) y = _
  rw [stageExp_re,Matching.cutoff_one (by linarith : 0 < S.R/2)
    (by linarith : ‖y‖ ≤ 7/8*(S.R/2)),sub_self,neg_zero,zero_mul,zero_sub,Complex.ofReal_neg]

theorem controlled_tube_mono {K K' L r ell : ℝ} {γ e₁ e₂ : ℝ → ℝ³}
    (h : IsControlledTube K L r ell γ e₁ e₂) (hle : K ≤ K') :
    IsControlledTube K' L r ell γ e₁ e₂ :=
  ⟨h.period,h.framed,h.periodic,h.radius,h.curvature,fun s ↦
    (h.connection s).trans (mul_le_mul_of_nonneg_right hle h.framed.pos.le)⟩

end GPFilament.TerminalTube
