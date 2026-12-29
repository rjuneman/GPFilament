/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerResidualOperator
public import GPFilament.Approximation.UpdateTime
public import GPFilament.Inner.PhaseRate
public import GPFilament.Approximation.TubeOperatorSmall

/-! # Exact separation of the time term in the inner residual -/

@[expose] public noncomputable section

open Set Function Metric
open scoped ContDiff

namespace GPFilament.InnerField

open ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {K : Set P}
variable {w : ℝ → ℝ} {D : Set ℝ²}

def withoutTime (T : TubeCoefficients P) : TubeCoefficients P :=
  { T with σ := 0 }

theorem residual_time_difference (T : TubeCoefficients P) (κ Ξ : Family P)
    (v : ℝ × P) (y : ℝ²) :
    let g (v : ℝ × P) (y : ℝ²) := Complex.exp (κ v y) * innerFactor w (Ξ v) y
    stageResidual w T K κ Ξ v y - stageResidual w (withoutTime T) K κ Ξ v y =
      Complex.I * T.σ * paramDeriv K T.τ g v y /
        Complex.exp (κ v y + logPart w (Ξ v) y) := by
  dsimp only
  unfold stageResidual
  dsimp only
  rw [← sub_div]
  unfold TubeCoefficients.apply withoutTime
  simp only [Complex.ofReal_zero,mul_zero,zero_mul,add_zero]
  ring

theorem residual_time_outer (T : TubeCoefficients P) {κ Ξ : Family P}
    (hw : IsVortexProfile w) (hK : UniqueDiffOn ℝ K) (hD : IsOpen D) (hOuter : ∀ y ∈ D, 2 ≤ ‖y‖)
    (hκ : Smooth K D κ) (hΞ : Smooth K D Ξ)
    {v : ℝ × P} (hv : v ∈ uSet K) {y : ℝ²} (hy : y ∈ D) :
    stageResidual w T K κ Ξ v y - stageResidual w (withoutTime T) K κ Ξ v y =
      Complex.I * (T.σ : ℂ) * GLSolvability.vortex w y * paramDeriv K T.τ (κ + logFamily w Ξ) v y := by
  let μ := κ+logFamily w Ξ
  let g (q : P) := Complex.exp (κ (v.1,q) y) * innerFactor w (Ξ (v.1,q)) y
  let H (q : P) := μ (v.1,q) y
  let W := GLSolvability.vortex w y
  have he : EqOn g (fun q ↦ Complex.exp (H q) * W) K := by
    intro q _
    dsimp only [g,H,μ,Pi.add_apply,logFamily,W]
    rw [Complex.exp_add]
    simp only [innerFactor,coreCut_zero (hOuter y hy),Complex.ofReal_zero,zero_mul,add_zero]
    ring
  have hμ : Smooth K D μ := hκ.add (logFamily_smooth hw hD hΞ)
  have hH : ContDiffOn ℝ ∞ H K := by
    let A (q : P) := ((v.1,q),y)
    exact hμ.comp (by fun_prop : ContDiffOn ℝ ∞ A K) (fun q hq ↦ ⟨⟨mem_univ _,hq⟩,hy⟩)
  have hD₀ := ((hH v.2 hv.2).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hder := hD₀.cexp
  have he' := (hder.mul_const W).fderivWithin (hK v.2 hv.2)
  rw [residual_time_difference]
  change Complex.I * ↑T.σ * fderivWithin ℝ g K v.2 T.τ / Complex.exp (H v.2) = _
  rw [fderivWithin_congr he (he hv.2),he']
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  change Complex.I * ↑T.σ * (W * (Complex.exp (H v.2) * fderivWithin ℝ H K v.2 T.τ)) /
    Complex.exp (H v.2) = Complex.I * ↑T.σ * W * fderivWithin ℝ H K v.2 T.τ
  field_simp [Complex.exp_ne_zero (H v.2)]

theorem residual_time_full (hw : IsVortexProfile w) (hK : UniqueDiffOn ℝ K)
    (hD : IsOpen D) (T : TubeCoefficients P) {κ Ξ : Family P}
    (hκ : Smooth K D κ) (hΞ : Smooth K D Ξ)
    {v : ℝ × P} (hv : v ∈ uSet K) {y : ℝ²} (hy : y ∈ D) :
    let A := vortexFamily w + cutPart Ξ
    let H := κ + logFamily w Ξ
    stageResidual w T K κ Ξ v y - stageResidual w (withoutTime T) K κ Ξ v y =
      Complex.I * T.σ * (paramDeriv K T.τ A v y + A v y * paramDeriv K T.τ H v y) := by
  dsimp only
  let A : Family P := vortexFamily w + cutPart Ξ
  let H : Family P := κ + logFamily w Ξ
  let g (q : P) := Complex.exp (κ (v.1,q) y) * innerFactor w (Ξ (v.1,q)) y
  let f (q : P) := Complex.exp (H (v.1,q) y) * A (v.1,q) y
  have he : g = f := by
    funext q
    simp [g,f,H,A,innerFactor,logFamily,cutPart,vortexFamily,Complex.exp_add]
    ring
  have hW : Smooth K D (vortexFamily w) := (hw.toGL.contDiff_vortex.comp contDiff_snd).contDiffOn
  have hA : Smooth K D A := hW.add (cutPart_smooth hΞ)
  have hH : Smooth K D H := hκ.add (logFamily_smooth hw hD hΞ)
  let L (q : P) := ((v.1,q),y)
  have hAf : ContDiffOn ℝ ∞ (fun q ↦ A (v.1,q) y) K :=
    hA.comp (show ContDiffOn ℝ ∞ L K by fun_prop) (fun q hq ↦ ⟨⟨mem_univ _,hq⟩,hy⟩)
  have hHf : ContDiffOn ℝ ∞ (fun q ↦ H (v.1,q) y) K :=
    hH.comp (show ContDiffOn ℝ ∞ L K by fun_prop) (fun q hq ↦ ⟨⟨mem_univ _,hq⟩,hy⟩)
  have dA := ((hAf v.2 hv.2).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have dH := ((hHf v.2 hv.2).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hF := (dH.cexp.mul dA).fderivWithin (hK v.2 hv.2)
  change fderivWithin ℝ f K v.2 = _ at hF
  rw [residual_time_difference]
  change Complex.I * ↑T.σ * fderivWithin ℝ g K v.2 T.τ / Complex.exp (H v y) = _
  rw [he,hF]
  simp only [add_apply,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul]
  change Complex.I * ↑T.σ * (_ : ℂ) / Complex.exp (H v y) =
    Complex.I * ↑T.σ * (fderivWithin ℝ (fun q ↦ A (v.1,q) y) K v.2 T.τ +
      A v y * fderivWithin ℝ (fun q ↦ H (v.1,q) y) K v.2 T.τ)
  field_simp [Complex.exp_ne_zero (H v y)]

theorem time_scale_inverse_bound {ε a : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/2)
    (ha : a = 1 ∨ a = ε*|Real.log ε|/√2) : ε*a⁻¹ ≤ 4 := by
  rcases ha with rfl | rfl
  · simp
    linarith
  have hl₂ : (1/2:ℝ) ≤ Real.log 2 := by
    have H := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1/2 by norm_num)
    rw [one_div,Real.log_inv] at H
    linarith
  have hΛ := hl₂.trans (TubeOperator.log_lower hε hε')
  have hΛ₀ : 0 < |Real.log ε| := by linarith
  have h₂ : (Real.sqrt 2) ≤ 2 := by rw [Real.sqrt_le_left (by positivity)]; norm_num
  have hEq : ε*(ε*|Real.log ε|/√2)⁻¹ = √2/|Real.log ε| := by
    field_simp [hε.ne',hΛ₀.ne']
  rw [hEq,div_le_iff₀ hΛ₀]
  linarith

theorem corrected_time_difference (hw : IsVortexProfile w) (hK : UniqueDiffOn ℝ K)
    (hD : IsOpen D) (T : TubeCoefficients P) {κ Ξ : Family P}
    (hκ : Smooth K D κ) (hΞ : Smooth K D Ξ)
    {v : ℝ × P} (hv : v ∈ uSet K) {y : ℝ²} (hy : y ∈ D) :
    let A := cutPart Ξ
    let l := logFamily w Ξ
    let W := vortexFamily w
    (stageResidual w T K κ Ξ v y - stageResidual w T K κ 0 v y) -
      (stageResidual w (withoutTime T) K κ Ξ v y - stageResidual w (withoutTime T) K κ 0 v y) =
      Complex.I * T.σ * (paramDeriv K T.τ A v y + A v y * paramDeriv K T.τ κ v y +
        (W v y + A v y) * paramDeriv K T.τ l v y) := by
  dsimp only
  rw [show ∀ x y z u : ℂ, x-y-(z-u) = (x-z)-(y-u) from fun _ _ _ _ ↦ by ring,
    residual_time_full hw hK hD T hκ hΞ hv hy,residual_time_full hw hK hD T hκ contDiffOn_const hv hy]
  have hZ : (cutPart (0 : Family P)) = 0 := by funext x z; simp [cutPart]
  have hL : logFamily w (0 : Family P) = 0 := by funext x z; simp [logFamily,logPart]
  have hW : Smooth K D (vortexFamily w) := (hw.toGL.contDiff_vortex.comp contDiff_snd).contDiffOn
  have hA := cutPart_smooth hΞ
  have hLm := logFamily_smooth hw hD hΞ
  have heA := D_add hK hD hW hA hv hy T.τ .time
  have heL := D_add hK hD hκ hLm hv hy T.τ .time
  change paramDeriv K T.τ _ v y = _ at heA heL
  simp only [hZ,hL,add_zero,heA,heL,Pi.add_apply,ProfileUpdate.D]
  simp only [Pi.zero_apply]
  ring

end GPFilament.InnerField
