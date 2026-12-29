/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateAmbientDirections
public import GPFilament.Curve.CoordinateAmbientSplit

/-! # The ambient derivative in the constant-speed loop frame -/

@[expose] public noncomputable section

open Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.Coordinate

open _root_.GPFilament.Field NormalKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {L lam a δ 𝔠 μ : ℝ} [Fact (0 < L)]
variable {Γ X Y e₁ e₂ : ℝ → ℝ³}

/-- The ambient normal derivative is the normal lift variation plus the reparametrization direction. -/
theorem AmbientLinearization.normal_split (h : AmbientLinearization L δ 𝔠 lam Γ e₁ e₂ X Y μ)
    (F : IsFramedLoop L lam a Γ e₁ e₂) (hX : IsSmoothPeriodic L X)
    (hne : ∀ s h, h ∈ HalfPeriod L → dividedDiff Γ s h ≠ 0) (s : ℝ) :
    let V := constantSpeedLift L lam Γ (loopVelocity L δ 𝔠 lam Γ)
    let w := variationNormal e₁ e₂ X
    let W := frameField e₁ e₂ w
    let b := circleMean L fun s ↦ ⟪X s,framedTangent lam Γ s⟫_ℝ
    let c := 1 + δ*(Real.log (L*lam)+𝔠)
    let k := normalCurvature lam Γ e₁ e₂
    let A := liftComponent L lam Γ (loopVelocity L δ 𝔠 lam Γ) s
    let p := readComponents (e₁ s) (e₂ s)
    variationNormal e₁ e₂ Y s =
      (c / lam^2) • rotR (covariantDeriv a (covariantDeriv a w) s) +
      (A / lam) • deriv w s + δ • p (normalFieldVariation L lam Γ (constantSpeedLift L lam Γ W) s) +
      localVelocityRemainder lam a c δ A μ (k s) (w s) (covariantDeriv a k s) (liftComponent L lam Γ W s) +
      (b / lam) • p (deriv V s) := by
  intro V w W b c k A p
  let Z := constantSpeedLift L lam Γ W
  let d := b / lam
  have hΓ : IsSmoothPeriodic L Γ := ⟨F.framed.smooth,F.periodic⟩
  have hw : IsSmoothPeriodic L w :=
    variationNormal_smooth_periodic ⟨F.framed.smooth_fst,F.periodic_fst⟩
      ⟨F.framed.smooth_snd,F.periodic_snd⟩ hX
  have hZ : IsSmoothPeriodic L Z := by
    refine ⟨constantSpeedLift_smooth F hw,fun x ↦ ?_⟩
    unfold Z constantSpeedLift
    rw [hΓ.deriv.periodic x,(liftComponent_smooth_periodic F hw).periodic x]
    unfold W frameField
    rw [F.periodic_fst x,F.periodic_snd x,hw.periodic x]
  have hlift : X = Z + d • deriv Γ := by
    rw [F.variation_eq_lift hX h.speed]
    funext x
    change Z x + b • (lam⁻¹ • deriv Γ x) = Z x + d • deriv Γ x
    rw [smul_smul,show d = b * lam⁻¹ from div_eq_mul_inv _ _]
  have hd : deriv X s = deriv Z s + d • deriv (deriv Γ) s := by
    rw [hlift]
    exact (((hZ.smooth.differentiable (by simp) s).hasDerivAt).add
      ((hΓ.deriv.smooth.differentiable (by simp) s).hasDerivAt.const_smul d)).deriv
  have hz := projectedVelocityVariation_lift F hw c δ A μ s
  have ht := ambient_translation_normal F hne δ 𝔠 s
  change p (deriv V s) = p ((2*c) • fieldVariation Γ (deriv Γ) s 0 +
    δ • normalFieldVariation L lam Γ (deriv Γ) s + (A/lam) • deriv (deriv Γ) s) at ht
  change p (Y s) = _
  have hY : p (Y s) = p ((2*c) • fieldVariation Γ X s 0 + (2*δ*μ/lam) • fieldNumerator Γ s 0 +
      δ • normalFieldVariation L lam Γ X s + (A/lam) • deriv X s) := h.normal s
  rw [hY,hd,hlift,fieldVariation_zero_linear hZ hΓ.deriv,normalFieldVariation_linear hΓ hZ hΓ.deriv hne,ht,← hz]
  simp only [map_add,map_smul]
  module

end GPFilament.Coordinate
