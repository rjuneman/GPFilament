/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateFieldDerivative

/-! # The normal projection of the local binormal variation -/

@[expose] public noncomputable section

open Function MeasureTheory
open scoped ContDiff InnerProductSpace Matrix

namespace GPFilament.NormalKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {L lam a : ℝ} {Γ e₁ e₂ : ℝ → ℝ³}

theorem fieldNumerator_zero_readComponents (F : IsFramedCurve lam Γ e₁ e₂) (s : ℝ) :
    readComponents (e₁ s) (e₂ s) (fieldNumerator Γ s 0) =
      (1 / 2 : ℝ) • rotR (normalCurvature lam Γ e₁ e₂ s) := by
  have h := F.tangentB s
  rw [fieldNumerator, Field.diff_zero, Field.diffDeriv_zero, ← Field.cross_apply, F.speed,
    ← h, accel_eq F]
  simp only [map_smul, smul_apply, smul_smul, cross_tangent_columns F,
    readComponents_columns F]
  match_scalars
  field_simp [F.pos.ne']

theorem constantSpeedLift_deriv_readComponents (F : IsFramedLoop L lam a Γ e₁ e₂)
    {y : ℝ → ℝ²} (hy : ContDiff ℝ ∞ y) (s : ℝ) :
    let Y := frameField e₁ e₂ y
    let X := constantSpeedLift L lam Γ Y
    let k := normalCurvature lam Γ e₁ e₂
    readComponents (e₁ s) (e₂ s) (deriv X s) =
      covariantDeriv a y s + (lam * liftComponent L lam Γ Y s) • k s := by
  dsimp only
  rw [(hasDerivAt_constantSpeedLift F hy s).deriv, map_sub, map_smul, readComponents_tangent F.framed,
    smul_zero, sub_zero, readComponents_columns F.framed]

/-- The normal local terms beyond the covariant second derivative and first-order transport. -/
def localVelocityRemainder (lam a c δ aZ speedRate : ℝ) (k y dk : ℝ²) (lift : ℝ) : ℝ² :=
  c • (⟪k,y⟫_ℝ • rotR k + (lift / lam) • rotR dk) +
    (δ * speedRate / lam) • rotR k + (aZ * a / lam) • rotR y + (aZ * lift) • k

/-- The projected local variation and transport split in the coordinates of the loop. -/
theorem projectedVelocityVariation_lift [Fact (0 < L)] (F : IsFramedLoop L lam a Γ e₁ e₂)
    {y : ℝ → ℝ²} (hy : IsSmoothPeriodic L y) (c δ aZ speedRate s : ℝ) :
    let Y := frameField e₁ e₂ y
    let X := constantSpeedLift L lam Γ Y
    let k := normalCurvature lam Γ e₁ e₂
    let p := readComponents (e₁ s) (e₂ s)
    p ((2 * c) • fieldVariation Γ X s 0 + (2 * δ * speedRate / lam) • fieldNumerator Γ s 0 +
      δ • normalFieldVariation L lam Γ X s + (aZ / lam) • deriv X s) =
      (c / lam^2) • rotR (covariantDeriv a (covariantDeriv a y) s) +
      (aZ / lam) • deriv y s + δ • p (normalFieldVariation L lam Γ X s) +
      localVelocityRemainder lam a c δ aZ speedRate (k s) (y s) (covariantDeriv a k s) (liftComponent L lam Γ Y s) := by
  dsimp only
  simp only [map_add, map_smul, fieldVariation_lift_zero F hy s, fieldNumerator_zero_readComponents F.framed,
    constantSpeedLift_deriv_readComponents F hy.smooth s, localVelocityRemainder, covariantDeriv, smul_add, smul_smul]
  match_scalars <;> field_simp [F.framed.pos.ne']

end GPFilament.NormalKernel

namespace GPFilament.Coordinate

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {L lam : ℝ} [Fact (0 < L)]

omit [Fact (0 < L)] in
/-- The lift of a normal velocity has constant tangential derivative along the curve. -/
theorem lifted_speed_constraint {Γ Y : ℝ → ℝ³}
    (hΓ : IsSmoothPeriodic L Γ) (hY : Differentiable ℝ Y) (hl : 0 < lam)
    (hlam : ∀ s, ‖deriv Γ s‖ = lam) (hN : ∀ s, ⟪deriv Γ s,Y s⟫_ℝ = 0) :
    ∀ s, ⟪deriv Γ s,deriv (constantSpeedLift L lam Γ Y) s⟫_ℝ =
      -lam * circleMean L (fun x ↦ ⟪deriv (deriv Γ) x,Y x⟫_ℝ / lam) := by
  intro s
  let g (x : ℝ) := ⟪deriv (deriv Γ) x,Y x⟫_ℝ / lam
  let φ := meanPrimitive L g
  have hg : Continuous g := (hΓ.deriv.deriv.smooth.continuous.inner hY.continuous).div_const _
  have hφ := ChartPrimitive.primitive_hasDerivAt (L := L) hg s
  have hΓ' := ((hΓ.deriv.smooth.differentiable (by simp) s).hasDerivAt)
  have hV : HasDerivAt (constantSpeedLift L lam Γ Y)
      (deriv Y s + ((g s - circleMean L g) / lam) • deriv Γ s + (φ s / lam) • deriv (deriv Γ) s) s := by
    have h := (hY s).hasDerivAt.add ((hφ.div_const lam).smul hΓ')
    exact h.congr_deriv (by abel)
  have ho : ⟪deriv Γ s,deriv (deriv Γ) s⟫_ℝ = 0 := by
    have h := deriv_inner_of_const (hΓ.deriv.smooth.differentiable (by simp))
      (hΓ.deriv.smooth.differentiable (by simp)) (fun u ↦ by
        rw [real_inner_self_eq_norm_sq,hlam]) s
    linarith [real_inner_comm (deriv Γ s) (deriv (deriv Γ) s)]
  have hn : ⟪deriv Γ s,deriv Y s⟫_ℝ = -⟪deriv (deriv Γ) s,Y s⟫_ℝ := by
    have h := deriv_inner_of_const (hΓ.deriv.smooth.differentiable (by simp)) hY hN s
    linarith
  rw [hV.deriv,inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    hn,ho,mul_zero,add_zero,real_inner_self_eq_norm_sq,hlam]
  dsimp only [g]
  field_simp [hl.ne']
  ring

omit [Fact (0 < L)] in
theorem circleMean_inner_deriv_swap {V X : ℝ → ℝ³} (hV : IsSmoothPeriodic L V)
    (hX : IsSmoothPeriodic L X) :
    circleMean L (fun s ↦ ⟪V s,deriv X s⟫_ℝ) = -circleMean L (fun s ↦ ⟪deriv V s,X s⟫_ℝ) := by
  let f (s : ℝ) := ⟪V s,X s⟫_ℝ
  let a (s : ℝ) := ⟪V s,deriv X s⟫_ℝ
  let b (s : ℝ) := ⟪deriv V s,X s⟫_ℝ
  have ha : Continuous a := hV.smooth.continuous.inner hX.deriv.smooth.continuous
  have hb : Continuous b := hV.deriv.smooth.continuous.inner hX.smooth.continuous
  have hd (s : ℝ) : HasDerivAt f (a s + b s) s := by
    simpa [f,a,b,add_comm] using ((hV.smooth.differentiable (by simp) s).hasDerivAt).inner ℝ
      ((hX.smooth.differentiable (by simp) s).hasDerivAt)
  have hp : f L = f 0 := by
    dsimp only [f]
    rw [show V L = V 0 by simpa using hV.periodic 0,show X L = X 0 by simpa using hX.periodic 0]
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s) ((ha.add hb).intervalIntegrable 0 L)
  rw [hp,sub_self] at hi
  have hz : circleMean L (fun s ↦ a s + b s) = 0 := by simp [circleMean,hi]
  rw [ChartPrimitive.mean_add ha hb] at hz
  exact eq_neg_of_add_eq_zero_left hz

end GPFilament.Coordinate
