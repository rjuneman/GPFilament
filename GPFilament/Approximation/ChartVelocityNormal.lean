/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.ProjectionBase
public import GPFilament.Approximation.ModulationForcing
public import GPFilament.Curve.FieldData

/-! # Normal components of the chart motion and its curvature term -/

@[expose] public noncomputable section

open scoped InnerProductSpace Matrix ContDiff

namespace GPFilament.ChartVelocityData

open ModulationTime

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {L lam ε R₁ : ℝ} {Γ e₁ e₂ : ℝ → ℝ³}

private theorem inner_eq_dot (u v : ℝ³) : ⟪u,v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  simp only [PiLp.inner_apply,Real.inner_apply,dotProduct]

private theorem inner_cross (u v w : ℝ³) : ⟪Field.cross u v,w⟫_ℝ = ⟪v,Field.cross w u⟫_ℝ := by
  rw [real_inner_comm w (Field.cross u v),inner_eq_dot,inner_eq_dot]
  exact ((triple_product_permutation w.ofLp u.ofLp v.ofLp).trans
    (triple_product_permutation u.ofLp v.ofLp w.ofLp))

theorem normal_tangent (h : IsFramedCurve lam Γ e₁ e₂) (s a : ℝ) :
    normalComponents e₁ e₂ s (a • deriv Γ s) = 0 := by
  rw [← h.tangentB s,smul_smul]
  ext i
  fin_cases i <;> simp [normalComponents,real_inner_smul_left,h.inner_tangent_fst s,h.inner_tangent_snd s]

theorem normal_projection (h : IsFramedCurve lam Γ e₁ e₂) (s : ℝ) (u : ℝ³) :
    normalComponents e₁ e₂ s (u - ⟪u,framedTangent lam Γ s⟫_ℝ • framedTangent lam Γ s) =
      normalComponents e₁ e₂ s u := by
  rw [normalComponents_sub]
  change _ - normalComponents e₁ e₂ s (⟪u,framedTangent lam Γ s⟫_ℝ •
    (lam⁻¹ • deriv Γ s)) = _
  rw [smul_smul,normal_tangent h,sub_zero]

theorem normalGradient_orthogonal (h : IsFramedCurve lam Γ e₁ e₂) (A : ℝ³ → ℝ) (s : ℝ) :
    ⟪deriv Γ s,normalGradient lam Γ A s⟫_ℝ = 0 := by
  let t := framedTangent lam Γ s
  rw [← h.tangentB s,real_inner_smul_left]
  change lam*⟪t,gradient A (Γ s)-⟪gradient A (Γ s),t⟫_ℝ • t⟫_ℝ = 0
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    h.norm_tangent s,one_pow,mul_one,real_inner_comm t,sub_self,mul_zero]

private theorem binormal (h : IsFramedCurve lam Γ e₁ e₂) (s : ℝ) :
    normalComponents e₁ e₂ s ((lam^3)⁻¹ • Field.cross (deriv Γ s) (deriv (deriv Γ) s)) =
      rotPlane (normalCurvature lam Γ e₁ e₂ s) := by
  let t := framedTangent lam Γ s
  let u := e₁ s
  let v := e₂ s
  have ht : Field.cross u v = t := h.cross_eq s
  have hu : ⟪u,u⟫_ℝ = 1 := (orthonormal_iff_ite.mp (h.orthonormal s) 0 0)
  have hv : ⟪v,v⟫_ℝ = 1 := (orthonormal_iff_ite.mp (h.orthonormal s) 1 1)
  have huv : ⟪u,v⟫_ℝ = 0 := (orthonormal_iff_ite.mp (h.orthonormal s) 0 1)
  have hc₁ : Field.cross u t = -v := by
    rw [← ht]
    apply WithLp.ofLp_injective 2
    simpa only [Field.cross_apply,WithLp.ofLp_toLp,WithLp.ofLp_neg,
      ← inner_eq_dot,hu,huv,zero_smul,one_smul,zero_sub] using
      (cross_cross_eq_smul_sub_smul' u.ofLp u.ofLp v.ofLp)
  have hc₂ : Field.cross v t = u := by
    rw [← ht]
    apply WithLp.ofLp_injective 2
    simpa only [Field.cross_apply,WithLp.ofLp_toLp,
      ← inner_eq_dot,hv,huv,zero_smul,one_smul,sub_zero] using
      (cross_cross_eq_smul_sub_smul' v.ofLp u.ofLp v.ofLp)
  have hi₁ : ⟪Field.cross t (deriv (deriv Γ) s),u⟫_ℝ = -⟪deriv (deriv Γ) s,v⟫_ℝ := by
    rw [inner_cross,hc₁,inner_neg_right]
  have hi₂ : ⟪Field.cross t (deriv (deriv Γ) s),v⟫_ℝ = ⟪deriv (deriv Γ) s,u⟫_ℝ := by
    rw [inner_cross,hc₂]
  rw [← h.tangentB s,map_smul,smul_apply,smul_smul]
  have H (a : ℝ) : ((lam^3)⁻¹*lam)*a = a/lam^2 := by
    field_simp [h.pos.ne']
  ext i
  fin_cases i <;>
    simp [normalComponents,rotPlane,normalCurvature,real_inner_smul_left,
      ← show t = framedTangent lam Γ s from rfl,← show u = e₁ s from rfl,← show v = e₂ s from rfl,
      Field.cross_apply t (deriv (deriv Γ) s) ▸ hi₁,
      Field.cross_apply t (deriv (deriv Γ) s) ▸ hi₂,H,neg_div]

theorem defect_of_motion (hL : 0 < L) (hε : 0 < ε) (hε₁ : ε < 1)
    (h : IsFramedCurve lam Γ e₁ e₂) (w : ℝ → ℝ) (A : ℝ³ → ℝ) (hA : ContDiff ℝ ∞ A)
    (s : ℝ) (X : ℝ → ℝ³) (V : ℝ³)
    (hX : X s = constantSpeedLift L lam Γ
      (fun x ↦ loopVelocity L |Real.log ε|⁻¹ (coreConstant w R₁) lam Γ x +
        normalGradient lam Γ (fun y ↦ 2*|Real.log ε|⁻¹*A y) x) s + V) :
    curveDefect w L lam ε R₁ Γ e₁ e₂ X s =
      -(2 : ℝ) • normalComponents e₁ e₂ s (gradient A (Γ s)) -
        |Real.log ε| • normalComponents e₁ e₂ s V := by
  let p := |Real.log ε|
  let d := coreConstant w R₁
  let b := 1+p⁻¹*(Real.log (L*lam)+d)
  let N := normalComponents e₁ e₂ s
  let k := rotPlane (normalCurvature lam Γ e₁ e₂ s)
  have hp : 0 < p := abs_pos.mpr (Real.log_neg hε hε₁).ne
  have hpc : p*b = Real.log (L*lam/ε)+d := by
    dsimp [b]
    rw [Real.log_div (mul_pos hL h.pos).ne' hε.ne',show Real.log ε = -p by
      dsimp [p]; rw [abs_of_neg (Real.log_neg hε hε₁),neg_neg]]
    field_simp [hp.ne']
    ring
  have hv : N (loopVelocity L p⁻¹ d lam Γ s) = b • k + p⁻¹ • N (loopField L Γ s) := by
    change normalComponents e₁ e₂ s (loopVelocity L p⁻¹ d lam Γ s) = _
    rw [loopVelocity,normalComponents_add,normalComponents_smul,normalComponents_smul,
      normalComponents_sub,normal_tangent h,sub_zero]
    have H := (normalComponents_smul e₁ e₂ s (lam^3)⁻¹
      (Field.cross (deriv Γ s) (deriv (deriv Γ) s))).symm.trans (binormal h s)
    change (b*(lam^3)⁻¹) • normalComponents e₁ e₂ s (Field.cross (deriv Γ s) (deriv (deriv Γ) s)) +
      p⁻¹ • N (loopField L Γ s) = _
    rw [← smul_smul,H]
  have hy : N (normalGradient lam Γ (fun y ↦ 2*p⁻¹*A y) s) =
      (2*p⁻¹) • N (gradient A (Γ s)) :=
    (normal_projection h s _).trans (by rw [gradient_mul_of_smooth hA,normalComponents_smul])
  have nx : N (X s) = b • k + p⁻¹ • N (loopField L Γ s) +
      (2*p⁻¹) • N (gradient A (Γ s)) + N V := by
    rw [hX]
    change normalComponents e₁ e₂ s (_ + V) = _
    rw [normalComponents_add,constantSpeedLift,normalComponents_add,normal_tangent h,add_zero,
      normalComponents_add]
    change N (loopVelocity L p⁻¹ d lam Γ s) +
      N (normalGradient lam Γ (fun y ↦ 2*p⁻¹*A y) s) + N V = _
    rw [hv,hy]
  change -p • N (X s) + (Real.log (L*lam/ε)+d) • k + N (loopField L Γ s) = -(2:ℝ) • N (gradient A (Γ s)) - p • N V
  rw [nx,← hpc]
  have hCancel : p*p⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
  have H₁ : -p * p⁻¹ = -1 := by rw [neg_mul,hCancel]
  have H₂ : -p * (2*p⁻¹) = -2 := by rw [mul_left_comm (-p),H₁,mul_neg_one]
  simp only [smul_add,smul_smul,H₁,H₂,neg_mul,neg_smul,one_smul,sub_eq_add_neg]
  abel

end GPFilament.ChartVelocityData
