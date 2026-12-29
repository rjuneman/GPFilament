/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.NormalTaylor

/-! # The constant-speed lift in the parallel frame -/

@[expose] public section

open Set Filter Function
open scoped Topology ContDiff InnerProductSpace Interval Matrix

set_option autoImplicit false

noncomputable section

namespace GPFilament.NormalKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {L lam a : ℝ} {Γ e₁ e₂ : ℝ → ℝ³}

theorem frameField_smooth (F : IsFramedCurve lam Γ e₁ e₂) {y : ℝ → ℝ²}
    (hy : ContDiff ℝ ∞ y) : ContDiff ℝ ∞ (frameField e₁ e₂ y) := by
  have h₁ := F.smooth_fst
  have h₂ := F.smooth_snd
  unfold frameField
  fun_prop

theorem liftSource_smooth_periodic (F : IsFramedLoop L lam a Γ e₁ e₂) {y : ℝ → ℝ²}
    (hy : IsSmoothPeriodic L y) : IsSmoothPeriodic L (fun s => ⟪deriv (deriv Γ) s, frameField e₁ e₂ y s⟫_ℝ / lam) := by
  have hΓ : IsSmoothPeriodic L Γ := ⟨F.framed.smooth, F.periodic⟩
  have hΓ₂ := (hΓ.iteratedDeriv 2).smooth
  have he : iteratedDeriv 2 Γ = deriv (deriv Γ) :=
    (iteratedDeriv_succ (n := 1) (f := Γ)).trans (congrArg deriv iteratedDeriv_one)
  constructor
  · rw [he] at hΓ₂
    exact (hΓ₂.inner ℝ (frameField_smooth F.framed hy.smooth)).div_const lam
  · intro s
    have hp := (hΓ.iteratedDeriv 2).periodic
    rw [he] at hp
    change ⟪deriv (deriv Γ) (s + L), frameField e₁ e₂ y (s + L)⟫_ℝ / lam = _
    rw [hp s, frameField, F.periodic_fst s, F.periodic_snd s, hy.periodic s]
    rfl

theorem liftComponent_smooth_periodic {L : ℝ} [Fact (0 < L)]
    {lam a : ℝ} (F : IsFramedLoop L lam a Γ e₁ e₂) {y : ℝ → ℝ²}
    (hy : IsSmoothPeriodic L y) : IsSmoothPeriodic L (liftComponent L lam Γ (frameField e₁ e₂ y)) := by
  have hg := liftSource_smooth_periodic F hy
  constructor
  · apply contDiff_infty_iff_deriv.mpr
    have hd := ChartPrimitive.primitive_hasDerivAt (L := L) hg.smooth.continuous
    refine ⟨fun s => (hd s).differentiableAt, ?_⟩
    rw [show deriv (liftComponent L lam Γ (frameField e₁ e₂ y)) = _ from funext fun s => (hd s).deriv]
    exact hg.smooth.sub contDiff_const
  · exact ChartPrimitive.primitive_periodic hg.smooth.continuous hg.periodic

/-- Components of a periodic normal field in the parallel frame based at `s`. -/
def parallelComponents (a s : ℝ) (y : ℝ → ℝ²) (h : ℝ) : ℝ² := rotate (a * h) (y (s + h))

theorem parallelComponents_zero (a s : ℝ) (y : ℝ → ℝ²) : parallelComponents a s y 0 = y s := by
  simp [parallelComponents, rotate_zero]

theorem parallelFrame_components (a s h : ℝ) (e₁ e₂ : ℝ → ℝ³) (y : ℝ → ℝ²) :
    parallelFrame e₁ e₂ a s h (parallelComponents a s y h) = frameField e₁ e₂ y (s + h) := by
  change columns (e₁ (s + h)) (e₂ (s + h)) (rotate (-a * h) (rotate (a * h) (y (s + h)))) = _
  rw [neg_mul, rotate_inverse]
  rfl

theorem hasDerivAt_parallelComponents (a s h : ℝ) {y : ℝ → ℝ²} (hy : Differentiable ℝ y) :
    HasDerivAt (parallelComponents a s y) (parallelComponents a s (covariantDeriv a y) h) h := by
  have hl : HasDerivAt (fun t => s + t) 1 h := (hasDerivAt_id h).const_add s
  have ha : HasDerivAt (fun t => a * t) a h := by simpa using (hasDerivAt_id h).const_mul a
  have hy₀ : HasDerivAt (fun t => y (s + t)) (deriv y (s + h)) h := by
    have hh := (hy (s + h)).hasDerivAt.scomp h hl
    simpa only [Function.comp_def, one_smul] using hh
  have hy₁ := rotR.hasFDerivAt.comp_hasDerivAt h hy₀
  have hc := (((Real.hasDerivAt_cos (a * h)).comp h ha).smul hy₀)
  have hs := (((Real.hasDerivAt_sin (a * h)).comp h ha).smul hy₁)
  have hd := hc.add hs
  change HasDerivAt (parallelComponents a s y) _ h at hd
  convert hd using 1
  simp only [parallelComponents, covariantDeriv, rotate_apply, Function.comp_def, map_add, map_smul,
    rotR_sq, smul_add, smul_smul]
  module

theorem covariantDeriv_smooth (a : ℝ) {y : ℝ → ℝ²} (hy : ContDiff ℝ ∞ y) :
    ContDiff ℝ ∞ (covariantDeriv a y) := by
  exact (hy.deriv' (n := ∞)).add ((rotR.contDiff.comp hy).const_smul a)

theorem parallelCurvature_deriv_zero (F : IsFramedLoop L lam a Γ e₁ e₂) (s : ℝ) :
    deriv (parallelCurvature lam a s Γ e₁ e₂) 0 = covariantDeriv a (normalCurvature lam Γ e₁ e₂) s := by
  have hd := (hasDerivAt_parallelComponents a s 0 ((normalCurvature_smooth F).differentiable (by simp))).deriv
  rw [parallelComponents_zero] at hd
  exact hd

theorem parallelComponents_iteratedDeriv_two (a s : ℝ) {y : ℝ → ℝ²} (hy : ContDiff ℝ ∞ y) :
    iteratedDeriv 2 (parallelComponents a s y) 0 = covariantDeriv a (covariantDeriv a y) s := by
  have he : deriv (parallelComponents a s y) = parallelComponents a s (covariantDeriv a y) :=
    funext fun h => (hasDerivAt_parallelComponents a s h (hy.differentiable (by simp))).deriv
  rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one, he,
    (hasDerivAt_parallelComponents a s 0 ((covariantDeriv_smooth a hy).differentiable (by simp))).deriv,
    parallelComponents_zero]

theorem liftComponent_hasDerivAt (F : IsFramedLoop L lam a Γ e₁ e₂) {y : ℝ → ℝ²}
    (hy : IsSmoothPeriodic L y) (s : ℝ) :
    let Y := frameField e₁ e₂ y
    let g (t : ℝ) := ⟪deriv (deriv Γ) t, Y t⟫_ℝ / lam
    let k := normalCurvature lam Γ e₁ e₂
    HasDerivAt (liftComponent L lam Γ Y) (lam * ⟪k s, y s⟫_ℝ - circleMean L g) s := by
  dsimp only
  have hg := ChartPrimitive.primitive_hasDerivAt (L := L) (liftSource_smooth_periodic F hy).smooth.continuous s
  convert hg using 1
  congr 1
  simp only [frameField, inner_add_right, real_inner_smul_right, innerPlane, normalCurvature,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [F.framed.pos.ne']

theorem liftSource_eq_curvature (F : IsFramedCurve lam Γ e₁ e₂) (y : ℝ → ℝ²) (s : ℝ) :
    ⟪deriv (deriv Γ) s, frameField e₁ e₂ y s⟫_ℝ / lam =
      lam * ⟪normalCurvature lam Γ e₁ e₂ s, y s⟫_ℝ := by
  have hl := F.pos.ne'
  simp only [frameField, inner_add_right, real_inner_smul_right, innerPlane, normalCurvature,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp

theorem constantSpeedLift_smooth {L : ℝ} [Fact (0 < L)] {lam a : ℝ}
    (F : IsFramedLoop L lam a Γ e₁ e₂) {y : ℝ → ℝ²} (hy : IsSmoothPeriodic L y) :
    ContDiff ℝ ∞ (constantSpeedLift L lam Γ (frameField e₁ e₂ y)) := by
  have hΓ := Field.smooth_deriv F.framed.smooth
  have hφ := (liftComponent_smooth_periodic F hy).smooth
  have hY := frameField_smooth F.framed hy.smooth
  unfold constantSpeedLift
  fun_prop

theorem liftDerivative_parallelFrame (F : IsFramedLoop L lam a Γ e₁ e₂) {y : ℝ → ℝ²}
    (hy : ContDiff ℝ ∞ y) (s h : ℝ) :
    let Y := frameField e₁ e₂ y
    let X := constantSpeedLift L lam Γ Y
    let d := framedData lam a s Γ e₁ e₂ h
    let v := parallelComponents a s y
    let η := circleMean L (fun t => ⟪deriv (deriv Γ) t, Y t⟫_ℝ / lam)
    lam⁻¹ • deriv X (s + h) = d.frameShift (lam⁻¹ • deriv v h +
      liftComponent L lam Γ Y (s + h) • d.curvatureShift) - (η / lam) • d.tangentShift := by
  dsimp only
  have hd := (hasDerivAt_constantSpeedLift F hy (s + h)).deriv
  have hv := (hasDerivAt_parallelComponents a s h (hy.differentiable (by simp))).deriv
  rw [hd, hv]
  change _ = (parallelFrame e₁ e₂ a s h)
    (lam⁻¹ • parallelComponents a s (covariantDeriv a y) h +
      liftComponent L lam Γ (frameField e₁ e₂ y) (s + h) • parallelCurvature lam a s Γ e₁ e₂ h) - _
  simp only [map_add, map_smul, parallelFrame_components, parallelFrame_parallelCurvature, frameField,
    columns_apply, smul_sub, smul_add, smul_smul, framedData]
  match_scalars <;> field_simp [F.framed.pos.ne']

/-- The projected Biot–Savart variation as a sum of the six coefficient terms. -/
theorem fieldVariation_eq_six {L : ℝ} [Fact (0 < L)] {lam a : ℝ}
    (F : IsFramedLoop L lam a Γ e₁ e₂) {y : ℝ → ℝ²} (hy : IsSmoothPeriodic L y) (s h : ℝ) :
    let Y := frameField e₁ e₂ y
    let X := constantSpeedLift L lam Γ Y
    let d := framedData lam a s Γ e₁ e₂ h
    let v := parallelComponents a s y
    let φ := liftComponent L lam Γ Y
    let η := circleMean L (fun t => ⟪deriv (deriv Γ) t, Y t⟫_ℝ / lam)
    (lam * h)^2 • d.projectBase (fieldVariation Γ X s h) =
      coeffA d (lam⁻¹ • deriv v h) + coeffB d (v h) + coeffC d (y s) +
        φ (s + h) • coeffD d + φ s • coeffE d + (η / lam) • coeffF d := by
  dsimp only
  let d := framedData lam a s Γ e₁ e₂ h
  let Y := frameField e₁ e₂ y
  let X := constantSpeedLift L lam Γ Y
  let v := parallelComponents a s y
  let φ := liftComponent L lam Γ Y
  let η := circleMean L (fun t => ⟪deriv (deriv Γ) t, Y t⟫_ℝ / lam)
  have he (t : ℝ) : X t = Y t + φ t • framedTangent lam Γ t := by
    simp [X, constantSpeedLift, φ, framedTangent, smul_smul, div_eq_mul_inv]
  have hj : X s - X (s + h) =
      d.frameBase (y s) + φ s • d.tangentBase - (d.frameShift (v h) + φ (s + h) • d.tangentShift) := by
    rw [he, he]
    change Y s + φ s • framedTangent lam Γ s - (Y (s + h) + φ (s + h) • framedTangent lam Γ (s + h)) =
      columns (e₁ s) (e₂ s) (y s) + φ s • framedTangent lam Γ s -
        (parallelFrame e₁ e₂ a s h (v h) + φ (s + h) • framedTangent lam Γ (s + h))
    rw [parallelFrame_components]
    rfl
  rw [← variationNumerator_eq_fieldVariation d F.framed.pos F.framed.smooth (constantSpeedLift_smooth F hy)
    s rfl rfl rfl, liftDerivative_parallelFrame F hy.smooth, hj, variationNumerator_eq_six]

private theorem covariantDeriv_add_smul (a s : ℝ) {v w : ℝ → ℝ²} {g : ℝ → ℝ}
    (hv : Differentiable ℝ v) (hw : Differentiable ℝ w) (hg : Differentiable ℝ g) :
    covariantDeriv a (fun t => v t + g t • w t) s = covariantDeriv a v s + deriv g s • w s +
      g s • covariantDeriv a w s := by
  have hd := ((hv s).hasDerivAt.add ((hg s).hasDerivAt.smul (hw s).hasDerivAt)).deriv
  change deriv (fun t => v t + g t • w t) s = _ at hd
  simp only [covariantDeriv, hd, map_add, map_smul, smul_add, smul_smul]
  module

theorem fieldVariation_lift_zero {L : ℝ} [Fact (0 < L)] {lam a : ℝ}
    (F : IsFramedLoop L lam a Γ e₁ e₂) {y : ℝ → ℝ²} (hy : IsSmoothPeriodic L y) (s : ℝ) :
    let Y := frameField e₁ e₂ y
    let φ := liftComponent L lam Γ Y
    let k := normalCurvature lam Γ e₁ e₂
    readComponents (e₁ s) (e₂ s) (fieldVariation Γ (constantSpeedLift L lam Γ Y) s 0) =
      (1 / (2 * lam^2)) • rotR (covariantDeriv a (covariantDeriv a y) s) +
        (⟪k s, y s⟫_ℝ / 2) • rotR (k s) + (φ s / (2 * lam)) • rotR (covariantDeriv a k s) := by
  dsimp only
  let Y := frameField e₁ e₂ y
  let X := constantSpeedLift L lam Γ Y
  let k := normalCurvature lam Γ e₁ e₂
  let φ := liftComponent L lam Γ Y
  let η := circleMean L (fun t => ⟪deriv (deriv Γ) t, Y t⟫_ℝ / lam)
  let W (t : ℝ) := covariantDeriv a y t + (lam * φ t) • k t
  have hk : ContDiff ℝ ∞ k := normalCurvature_smooth F
  have hφ : ContDiff ℝ ∞ φ := (liftComponent_smooth_periodic F hy).smooth
  have hdφ : HasDerivAt φ (lam * ⟪k s, y s⟫_ℝ - η) s := liftComponent_hasDerivAt F hy s
  have hD := covariantDeriv_smooth a hy.smooth
  have hW : ContDiff ℝ ∞ W := by unfold W; fun_prop
  have hX' : deriv X = fun t => frameField e₁ e₂ W t - η • framedTangent lam Γ t :=
    funext fun t => (hasDerivAt_constantSpeedLift F hy.smooth t).deriv
  have hX : deriv X s = columns (e₁ s) (e₂ s) (W s) - η • framedTangent lam Γ s := congrFun hX' s
  have hXX : deriv (deriv X) s = columns (e₁ s) (e₂ s) (covariantDeriv a W s) -
      (η * lam) • columns (e₁ s) (e₂ s) (k s) + (-(lam * ⟪k s, W s⟫_ℝ)) • framedTangent lam Γ s := by
    have hd := ((hasDerivAt_frameField F (hW.differentiable (by simp)) s).sub
      ((hasDerivAt_framedTangent F.framed s).const_smul η)).deriv
    change deriv (fun t => frameField e₁ e₂ W t - η • framedTangent lam Γ t) s = _ at hd
    rw [hX', hd, smul_smul]
    module
  have hW' : covariantDeriv a W s = covariantDeriv a (covariantDeriv a y) s +
      (lam * (lam * ⟪k s, y s⟫_ℝ - η)) • k s + (lam * φ s) • covariantDeriv a k s := by
    have hg : Differentiable ℝ (fun t => lam * φ t) := (hφ.differentiable (by simp)).const_mul lam
    change covariantDeriv a (fun t => covariantDeriv a y t + (lam * φ t) • k t) s = _
    rw [covariantDeriv_add_smul a s (hD.differentiable (by simp)) (hk.differentiable (by simp)) hg,
      (hdφ.const_mul lam).deriv]
  change readComponents (e₁ s) (e₂ s) (fieldVariation Γ X s 0) =
    (1 / (2 * lam^2)) • rotR (covariantDeriv a (covariantDeriv a y) s) +
      (⟪k s, y s⟫_ℝ / 2) • rotR (k s) + (φ s / (2 * lam)) • rotR (covariantDeriv a k s)
  rw [fieldVariation_zero_normal F.framed s X η _ _ _ hX hXX, hW']
  simp only [map_add, map_smul, smul_add, smul_smul]
  match_scalars <;> field_simp [F.framed.pos.ne']
  ring

theorem normalFieldVariation_lift_projection (F : IsFramedLoop L lam a Γ e₁ e₂) {y : ℝ → ℝ²}
    (hy : ContDiff ℝ ∞ y) (s : ℝ) :
    let Y := frameField e₁ e₂ y
    let X := constantSpeedLift L lam Γ Y
    let p := readComponents (e₁ s) (e₂ s)
    let k := normalCurvature lam Γ e₁ e₂ s
    let nΓ := tangentialField L lam Γ s
    p (normalFieldVariation L lam Γ X s) = p (loopFieldVariation L Γ X s) -
      (nΓ / lam) • deriv y s - (nΓ * a / lam) • rotR (y s) -
      (nΓ * liftComponent L lam Γ Y s) • k := by
  dsimp only
  let Y := frameField e₁ e₂ y
  let X := constantSpeedLift L lam Γ Y
  let p := readComponents (e₁ s) (e₂ s)
  let k := normalCurvature lam Γ e₁ e₂ s
  let nΓ := tangentialField L lam Γ s
  have hd := (hasDerivAt_constantSpeedLift F hy s).deriv
  change p (normalFieldVariation L lam Γ X s) = _
  rw [normalFieldVariation, map_sub, map_smul, map_smul, map_sub, map_smul]
  have hT : p (lam⁻¹ • deriv Γ s) = 0 := readComponents_tangent F.framed s
  rw [hT, smul_zero, sub_zero, hd]
  simp only [p, map_sub, map_smul, readComponents_columns F.framed, readComponents_tangent F.framed,
    smul_zero, sub_zero, covariantDeriv, smul_add, smul_smul]
  match_scalars <;> field_simp [F.framed.pos.ne']

end GPFilament.NormalKernel
