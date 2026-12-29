/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerResidualTime
public import GPFilament.Approximation.InnerFieldMatchingTrade
public import GPFilament.Approximation.InnerFieldExteriorSymbol

/-! # The correction's contribution to the radiative time derivative -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.InnerField

open ProfileUpdate WaveResidual SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {w : ℝ → ℝ} {K : Set P} {D : Set ℝ²}

def correctionTimeError (w : ℝ → ℝ) (T : TubeCoefficients P) (K : Set P) (κ Ξ : Family P) : Family P :=
  fun v y ↦ (stageResidual w T K κ Ξ v y-stageResidual w T K κ 0 v y) -
    (stageResidual w (withoutTime T) K κ Ξ v y-stageResidual w (withoutTime T) K κ 0 v y)

theorem exterior_correction_time_identity (hw : IsVortexProfile w) (hK : UniqueDiffOn ℝ K)
    (hD : IsOpen D) (hOuter : ∀ y ∈ D, 2 ≤ ‖y‖) {T : TubeCoefficients P} {κ Ξ Ξdot : Family P}
    (hκ : Smooth K D κ) (hΞ : Smooth K D Ξ)
    {a Λ : ℝ} (ha : 0 < a) {ε : ℝ} (hTime : T.σ*a = ε^2*Λ)
    (hΞdot : ∀ v ∈ uSet K, ∀ y ∈ D, paramDeriv K T.τ Ξ v y = a • Ξdot v y)
    {v : ℝ × P} (hv : v ∈ uSet K) {y : ℝ²} (hy : y ∈ D) :
    correctionTimeError w T K κ Ξ v y = Complex.I * ((ε^2*Λ : ℝ) : ℂ) * Ξdot v y := by
  let W := GLSolvability.vortex w y
  have hW : W ≠ 0 := hw.toGL.vortex_ne_zero (norm_pos_iff.mp ((by norm_num : (0:ℝ) < 2).trans_le (hOuter y hy)))
  have hEq : EqOn (fun q ↦ logFamily w Ξ (v.1,q) y) (fun q ↦ Ξ (v.1,q) y / W) K := by
    intro q hq
    simp [logFamily,logPart,coreCut_zero (hOuter y hy),W]
  have hΞf : DifferentiableWithinAt ℝ (fun q ↦ Ξ (v.1,q) y) K v.2 :=
    ((hΞ.comp (show ContDiffOn ℝ ∞ (fun q : P ↦ ((v.1,q),y)) K from by fun_prop)
      (fun q hq ↦ ⟨⟨mem_univ _,hq⟩,hy⟩)) v.2 hv.2).differentiableWithinAt (by simp)
  have hD₁ := (hΞf.hasFDerivWithinAt.mul_const W⁻¹).fderivWithin (hK v.2 hv.2)
  have hL : paramDeriv K T.τ (logFamily w Ξ) v y = (a • Ξdot v y) / W := by
    unfold paramDeriv
    rw [fderivWithin_congr hEq (hEq hv.2)]
    simp_rw [div_eq_mul_inv]
    rw [hD₁]
    simp only [FunLike.coe_smul,Pi.smul_apply,smul_eq_mul]
    rw [mul_comm,← div_eq_mul_inv]
    change paramDeriv K T.τ Ξ v y / W = _
    rw [hΞdot v hv y hy]
    simp [div_eq_mul_inv]
  have hC : ∀ v y, y ∈ D → cutPart Ξ v y = 0 := by
    intro v y hy
    simp [cutPart,coreCut_zero (hOuter y hy)]
  have he : paramDeriv K T.τ (cutPart Ξ) v y = 0 := by
    have H : (fun q ↦ cutPart Ξ (v.1,q) y) = fun _ ↦ 0 := funext (fun q ↦ hC (v.1,q) y hy)
    unfold paramDeriv
    simp [H]
  unfold correctionTimeError
  rw [corrected_time_difference hw hK hD T hκ hΞ hv hy,hC v y hy,he,hL]
  simp only [zero_mul,zero_add,add_zero,Complex.real_smul]
  change Complex.I * ↑T.σ * (W * (↑a * Ξdot v y / W)) = _
  have H := congrArg Complex.ofReal hTime
  rw [← H,Complex.ofReal_mul]
  field_simp [hW]

theorem exterior_correction_time_bound (hw : IsVortexProfile w) (hK : UniqueDiffOn ℝ K)
    (hD : IsOpen D) (hOuter : ∀ y ∈ D, 2 ≤ ‖y‖) {T : TubeCoefficients P} {κ Ξ Ξdot : Family P}
    (hκ : Smooth K D κ) (hΞ : Smooth K D Ξ)
    {a Λ ε A : ℝ} {n : ℕ} (ha : 0 < a) (hε : 0 < ε) (hε' : ε ≤ 1) (hΛ : 0 ≤ Λ) (hA : 0 ≤ A)
    (hTime : T.σ*a = ε^2*Λ) (hr : ∀ y ∈ D, ε * scale y ≤ 2)
    (hΞdot : ∀ v ∈ uSet K, ∀ y ∈ D, paramDeriv K T.τ Ξ v y = a • Ξdot v y)
    (hPhase : IsSymbol n (ε*A) (-1) (uSet K) D (fun v y ↦ (GLSolvability.psi w (Ξdot v) y).re))
    (hAmp : IsSymbol n (ε*A) (-1) (uSet K) D (fun v y ↦ (GLSolvability.psi w (Ξdot v) y).im)) :
    IsSymbol n (2*ε^2*Λ*A) (-2) (uSet K) D
      (fun v y ↦ (GLSolvability.psi w (correctionTimeError w T K κ Ξ v) y).re) ∧
    IsSymbol n (2*ε^2*Λ*A) 0 (uSet K) D
      (fun v y ↦ (GLSolvability.psi w (correctionTimeError w T K κ Ξ v) y).im) := by
  let S := uSet K
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hK
  have he (v : ℝ × P) (hv : v ∈ S) (y : ℝ²) (hy : y ∈ D) :
      GLSolvability.psi w (correctionTimeError w T K κ Ξ v) y =
      Complex.I * ((ε^2*Λ : ℝ) : ℂ) * GLSolvability.psi w (Ξdot v) y := by
    change correctionTimeError w T K κ Ξ v y / _ = _
    rw [exterior_correction_time_identity hw hK hD hOuter hκ hΞ ha hTime hΞdot hv hy]
    exact mul_div_assoc _ _ _
  let M (x : ℝ) : ℝ →L[ℝ] ℝ := x • ContinuousLinearMap.id ℝ ℝ
  have hM (x : ℝ) : ‖M x‖ = |x| := by simp [M,norm_smul,Real.norm_eq_abs]
  have hδ : 0 ≤ ε^2*Λ := by positivity
  have hRe := SymbolCalculus.linear (M (-(ε^2*Λ))) hS hD hAmp
  have hIm := SymbolCalculus.linear (M (ε^2*Λ)) hS hD hPhase
  have hRe' : IsSymbol n (ε^3*Λ*A) (-1) S D
      (fun v y ↦ (GLSolvability.psi w (correctionTimeError w T K κ Ξ v) y).re) := by
    refine symbol_congr (hRe.mono le_rfl ?_) ?_
    · rw [hM,abs_neg,abs_of_nonneg hδ]
      ring_nf
      rfl
    · intro z hz
      simp only [uncurry,he _ hz.1 _ hz.2]
      simp only [M,FunLike.coe_smul,Pi.smul_apply,ContinuousLinearMap.id_apply,smul_eq_mul,
        Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
      ring
  have hIm' : IsSymbol n (ε^3*Λ*A) (-1) S D
      (fun v y ↦ (GLSolvability.psi w (correctionTimeError w T K κ Ξ v) y).im) := by
    refine symbol_congr (hIm.mono le_rfl ?_) ?_
    · rw [hM,abs_of_nonneg hδ]
      ring_nf
      rfl
    · intro z hz
      simp only [uncurry,he _ hz.1 _ hz.2]
      simp only [M,FunLike.coe_smul,Pi.smul_apply,ContinuousLinearMap.id_apply,smul_eq_mul,
        Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
      ring
  refine ⟨(lower_symbol_order (by positivity) (by norm_num : (-2:ℝ) ≤ -1) hε hr hRe').mono le_rfl ?_,
    Envelope.toSymbol ((Envelope.ofSymbol hIm').mono ?_)⟩
  · rw [show (-1:ℝ)- -2 = 1 by norm_num,Real.rpow_one]
    apply le_of_eq
    field_simp [hε.ne']
  · intro y hy
    rw [Real.rpow_zero,mul_one]
    calc
      _ ≤ ε^3*Λ*A*1 := mul_le_mul_of_nonneg_left
        (by rw [Real.rpow_neg_one]; exact inv_le_one_of_one_le₀ (one_le_scale y)) (by positivity)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hε' (show 0 ≤ ε^2*Λ*A by positivity)]

end GPFilament.InnerField
