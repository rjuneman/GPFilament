/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Conclusion.ParameterArclength
public import GPFilament.Curve.CurveExistenceVelocity
public import GPFilament.Phase.ResidualTube

/-! # The refined velocity in a normal frame -/

@[expose] public noncomputable section

open MeasureTheory Set Function
open scoped ContDiff InnerProductSpace Interval Matrix

namespace GPFilament

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation:74 v:74 " ×ₑ " v':75 => WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp v')

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

-- The F11 statement assumes positive duration. The velocity identity holds at every given time in the interval.
set_option linter.unusedVariables false in
/-- F11: a solution of the refined law solves the curve equation (3.39) in every oriented normal frame, with the same profile and the same matching radius. -/
theorem corrected_in_parameter {L T δ ε : ℝ} (hL : 0 < L) (hT : 0 < T) (hε : 0 < ε) (hε₁ : ε < 1) {w : ℝ → ℝ} {γ₀ γ : ℝ → ℝ → ℝ³} {a : ℝ → ℝ → ℝ}
    (h : SolvesRefinedLaw L T δ ε w γ₀ γ a) {e₁ e₂ : ℝ → ℝ → ℝ³} (he : IsOrientedNormalFrame L T γ e₁ e₂) {t : ℝ} (ht : t ∈ Icc 0 T) (s : ℝ) :
    curveDefect w L (speed γ t) ε (δ / ε) (γ · t) (e₁ · t) (e₂ · t) (fun s ↦ derivWithin (γ s) (Icc 0 T) t) s = 0 := by
  let : Fact (0 < L) := ⟨hL⟩
  let lam := speed γ t
  let N := normalComponents (e₁ · t) (e₂ · t) s
  let B := unitTangent γ s t ×ₑ curvature γ s t
  let F := finitePart L γ s t
  let K := rotPlane (normalCurvature lam (γ · t) (e₁ · t) (e₂ · t) s)
  let j := |Real.log ε|
  let b := Real.log (L * lam) + coreConstant w (δ / ε)
  have hf := residual_framedSlice h.constant_speed he ht
  have hT₁ := hf.inner_tangent_fst s
  have hT₂ := hf.inner_tangent_snd s
  have hN : N (unitTangent γ s t) = 0 := by
    change normalComponents (e₁ · t) (e₂ · t) s (framedTangent lam (γ · t) s) = 0
    ext i
    fin_cases i
    · simpa [normalComponents,lam] using hT₁
    · simpa [normalComponents,lam] using hT₂
  have hK : N B = K := by
    have hcurv : N (curvature γ s t) = normalCurvature lam (γ · t) (e₁ · t) (e₂ · t) s := by
      ext i
      fin_cases i <;> simp [N,normalComponents,normalCurvature,curvature,lam,real_inner_smul_left,div_eq_inv_mul]
    have hcross : Field.cross (e₁ s t) (e₂ s t) = unitTangent γ s t := hf.cross_eq s
    have heq : B = K 0 • e₁ s t + K 1 • e₂ s t := by
      change Field.cross (unitTangent γ s t) (curvature γ s t) = _
      rw [← hcross,Area.cross_cross]
      simp only [K,← hcurv,N,rotPlane,normalComponents,
        Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,neg_smul,sub_eq_add_neg]
      rw [real_inner_comm (e₁ s t),real_inner_comm (e₂ s t),add_comm]
    rw [heq]
    exact normalComponents_frame hf s K
  have hp : N (F - ⟪unitTangent γ s t,F⟫_ℝ • unitTangent γ s t) = N F := by
    unfold N
    rw [normalComponents_sub,normalComponents_smul]
    change N F - ⟪unitTangent γ s t,F⟫_ℝ • N (unitTangent γ s t) = N F
    rw [hN,smul_zero,sub_zero]
  have hF : loopField L (γ · t) s = F := (CurveExistence.finitePart_eq_loopField h.constant_speed ht s).symm
  have hj : 0 < j := abs_pos.mpr (Real.log_neg hε hε₁).ne
  have hlog : Real.log (L * lam / ε) + coreConstant w (δ / ε) = b + j := by
    rw [Real.log_div (mul_pos hL hf.pos).ne' hε.ne',show j = -Real.log ε from abs_of_neg (Real.log_neg hε hε₁)]
    dsimp [b]
    ring
  have hv : N (derivWithin (γ s) (Icc 0 T) t) = K + j⁻¹ • (b • K + N F) := by
    rw [h.velocity t ht s]
    change N (a s t • unitTangent γ s t + (B + j⁻¹ • (b • B +
      (F - ⟪unitTangent γ s t,F⟫_ℝ • unitTangent γ s t)))) = _
    simp only [N,normalComponents_add,normalComponents_smul]
    change a s t • N (unitTangent γ s t) + (N B + j⁻¹ • (b • N B +
      N (F - ⟪unitTangent γ s t,F⟫_ℝ • unitTangent γ s t))) = _
    rw [hN,hK,hp,smul_zero,zero_add]
  unfold curveDefect
  change -j • N (derivWithin (γ s) (Icc 0 T) t) +
    (Real.log (L * lam / ε) + coreConstant w (δ / ε)) • K + N (loopField L (γ · t) s) = 0
  rw [hv,hlog,hF,smul_add,smul_smul,neg_mul,mul_inv_cancel₀ hj.ne',neg_one_smul,
    neg_smul,add_smul b j K]
  abel

end GPFilament
