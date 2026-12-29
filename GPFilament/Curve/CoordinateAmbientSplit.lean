/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateAmbientData

/-! # The lift, constant-speed rate, and forced tangent correction of a variation -/

@[expose] public noncomputable section

open Function Filter Set
open scoped ContDiff Topology InnerProductSpace Matrix

namespace GPFilament.Coordinate

open NormalKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {L lam a : ℝ} [Fact (0 < L)]
variable {Γ e₁ e₂ X Y : ℝ → ℝ³}

/-- In the speed variation, integration by parts leaves only the lifted normal direction. -/
theorem speedRate_eq_mean (F : IsFramedLoop L lam a Γ e₁ e₂) (hX : IsSmoothPeriodic L X)
    {μ : ℝ} (hμ : ∀ s, ⟪deriv Γ s,deriv X s⟫_ℝ = lam*μ) :
    let w := variationNormal e₁ e₂ X
    μ = -circleMean L (fun s ↦ ⟪deriv (deriv Γ) s,frameField e₁ e₂ w s⟫_ℝ / lam) := by
  intro w
  let T := framedTangent lam Γ
  have hΓ : IsSmoothPeriodic L Γ := ⟨F.framed.smooth,F.periodic⟩
  have he (s : ℝ) : ⟪deriv (deriv Γ) s,X s⟫_ℝ =
      ⟪deriv (deriv Γ) s,frameField e₁ e₂ w s⟫_ℝ := by
    have hX' : X s = ⟪X s,T s⟫_ℝ • T s + frameField e₁ e₂ w s := by
      simpa [variationNormal,frameField,w,T,add_assoc] using (F.framed.expand s (X s)).symm
    have hT : ⟪deriv (deriv Γ) s,T s⟫_ℝ = 0 := by
      rw [accel_eq F.framed s,real_inner_smul_left,NormalKernel.columns_apply,inner_add_left,
        real_inner_smul_left,real_inner_smul_left,
        real_inner_comm (T s) (e₁ s),real_inner_comm (T s) (e₂ s),
        F.framed.inner_tangent_fst,F.framed.inner_tangent_snd]
      ring
    conv_lhs => rw [hX',inner_add_right,real_inner_smul_right,hT,mul_zero,zero_add]
  have h := circleMean_inner_deriv_swap hΓ.deriv hX
  simp_rw [hμ,he] at h
  rw [ChartPrimitive.mean_const] at h
  rw [show (fun s ↦ ⟪deriv (deriv Γ) s,frameField e₁ e₂ w s⟫_ℝ / lam) =
    fun s ↦ lam⁻¹ * ⟪deriv (deriv Γ) s,frameField e₁ e₂ w s⟫_ℝ from funext fun _ ↦ div_eq_inv_mul _ _,
    ChartPrimitive.mean_mul]
  field_simp [F.framed.pos.ne']
  linarith

variable {b : Background} {f : ℝ → ℝ²} {g : ℝ → ℝ} {a₀ : ℝ}

omit [Fact (0 < L)] in
/-- The chart's tangent lift of an ambient direction differs by a zero-mean background tangent. -/
theorem chartVariation_tangentCorrection (hb : b.IsSmooth L a₀) (hY : IsSmoothPeriodic L Y)
    {η : ℝ → ℝ}
    (hη : b.IsChartVariation L f g (variationNormal b.e₁ b.e₂ Y)
      (circleMean L fun s ↦ ⟪Y s,deriv b.c s⟫_ℝ) η)
    {V : ℝ → ℝ³} {c : ℝ}
    (hSpeed : ∀ s, ⟪deriv (b.graph f g) s,deriv Y s⟫_ℝ = c - ⟪deriv V s,deriv X s⟫_ℝ) :
    let ξ := fun s ↦ η s - ⟪Y s,deriv b.c s⟫_ℝ
    let Γ := b.graph f g
    let A := fun s ↦ ⟪deriv Γ s,deriv b.c s⟫_ℝ
    let B := fun s ↦ ⟪deriv Γ s,deriv (deriv b.c) s⟫_ℝ
    IsSmoothPeriodic L ξ ∧ circleMean L ξ = 0 ∧
    (∀ s, b.variation (variationNormal b.e₁ b.e₂ Y) η s = Y s + ξ s • deriv b.c s) ∧
    ∃ c' : ℝ, ∀ s, A s * deriv ξ s + B s * ξ s = c' + ⟪deriv V s,deriv X s⟫_ℝ := by
  intro ξ Γ A B
  let g (s : ℝ) := ⟪Y s,deriv b.c s⟫_ℝ
  have hb' : IsSmoothPeriodic L b.c := ⟨hb.loop.framed.smooth,hb.loop.periodic⟩
  have hg : IsSmoothPeriodic L g := ⟨hY.smooth.inner ℝ hb'.deriv.smooth,fun s ↦ by
    change ⟪Y (s+L),deriv b.c (s+L)⟫_ℝ = g s
    rw [hY.periodic s,hb'.deriv.periodic s]⟩
  have hξ : IsSmoothPeriodic L ξ := ⟨hη.1.smooth.sub hg.smooth,fun s ↦ by
    change η (s+L) - g (s+L) = ξ s
    rw [hη.1.periodic s,hg.periodic s]⟩
  have he (s : ℝ) : b.variation (variationNormal b.e₁ b.e₂ Y) η s = Y s + ξ s • deriv b.c s := by
    have hT : framedTangent 1 b.c s = deriv b.c s := by simp [framedTangent]
    have h := hb.loop.framed.expand s (Y s)
    rw [hT] at h
    conv_rhs => lhs; rw [← h]
    unfold Background.variation variationNormal ξ
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,sub_smul]
    abel
  refine ⟨hξ,?_,he,?_⟩
  · change circleMean L (fun s ↦ η s - g s) = 0
    rw [ChartPrimitive.mean_sub hη.1.smooth.continuous hg.smooth.continuous,hη.2.1,sub_self]
  · obtain ⟨c',hc'⟩ := hη.2.2
    refine ⟨c'-c,fun s ↦ ?_⟩
    have h := hc' s
    have h' := (((hY.smooth.differentiable (by simp) s).hasDerivAt).add
      (((hξ.smooth.differentiable (by simp) s).hasDerivAt).smul
        ((hb'.deriv.smooth.differentiable (by simp) s).hasDerivAt))).deriv
    rw [funext he] at h
    change ⟪deriv Γ s,deriv (Y + ξ • deriv b.c) s⟫_ℝ = c' at h
    rw [h',inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,hSpeed s] at h
    change A s * deriv ξ s + B s * ξ s = _
    change c - ⟪deriv V s,deriv X s⟫_ℝ + (ξ s * B s + deriv ξ s * A s) = c' at h
    linear_combination h

end GPFilament.Coordinate
