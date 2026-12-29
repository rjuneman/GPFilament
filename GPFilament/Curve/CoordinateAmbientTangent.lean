/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateFamilyField

/-! # The speed constraint and tangential mean of the ambient derivative -/

@[expose] public noncomputable section

open Function Filter Set
open scoped ContDiff Topology InnerProductSpace Matrix

namespace GPFilament.Coordinate

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {L lam d : ℝ} [Fact (0 < L)]
variable {Γ V : ℝ → ℝ → ℝ³} {X Y : ℝ → ℝ³}

omit [Fact (0 < L)] in
/-- The derivative of the constant-speed tangency equation has a scalar forcing term. -/
theorem ambient_speed_deriv (hd : 0 < d)
    (hΓ : ContDiffOn ℝ ∞ (fun w : ℝ × ℝ ↦ Γ w.2 w.1) (univ ×ˢ Metric.ball 0 d))
    (hV : ContDiffOn ℝ ∞ (fun w : ℝ × ℝ ↦ V w.2 w.1) (univ ×ˢ Metric.ball 0 d))
    (hΓp : ∀ τ ∈ Metric.ball 0 d, Periodic (Γ τ) L)
    (hVp : ∀ τ ∈ Metric.ball 0 d, Periodic (V τ) L)
    (hX : ∀ s, HasDerivAt (fun τ ↦ Γ τ s) (X s) 0)
    (hY : ∀ s, HasDerivAt (fun τ ↦ V τ s) (Y s) 0)
    (hs : ∀ᶠ τ in 𝓝 0, ∀ s, ⟪deriv (Γ τ) s,deriv (V τ) s⟫_ℝ =
      ⟪deriv (Γ τ) 0,deriv (V τ) 0⟫_ℝ) :
    ∃ c : ℝ, ∀ s, ⟪deriv (Γ 0) s,deriv Y s⟫_ℝ = c - ⟪deriv (V 0) s,deriv X s⟫_ℝ := by
  have hD (s : ℝ) : HasDerivAt (fun τ ↦ ⟪deriv (Γ τ) s,deriv (V τ) s⟫_ℝ)
      (⟪deriv (Γ 0) s,deriv Y s⟫_ℝ + ⟪deriv X s,deriv (V 0) s⟫_ℝ) 0 := by
    simpa only [iteratedDeriv_one] using (parameter_derivative_iterated hd hΓ hΓp hX 1 s).inner ℝ
      (parameter_derivative_iterated hd hV hVp hY 1 s)
  refine ⟨⟪deriv (Γ 0) 0,deriv Y 0⟫_ℝ + ⟪deriv X 0,deriv (V 0) 0⟫_ℝ,fun s ↦ ?_⟩
  have h := ((hD s).congr_of_eventuallyEq (hs.mono fun τ hτ ↦ (hτ s).symm)).unique (hD 0)
  rw [real_inner_comm (deriv (V 0) s) (deriv X s)] at h
  exact eq_sub_of_add_eq h

def innerCircleCLM : C(AddCircle L, ℝ³) →L[ℝ] C(AddCircle L, ℝ³) →L[ℝ] C(AddCircle L, ℝ) :=
  pointwiseApply (AddCircle L) ℝ³ ℝ ∘L
    ContinuousLinearMap.compLeftContinuous ℝ _ (innerSL ℝ : ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ)

theorem innerCircleCLM_eval (a b : C(AddCircle L, ℝ³)) (x : AddCircle L) :
    innerCircleCLM a b x = ⟪a x,b x⟫_ℝ := rfl

/-- In the derivative of the zero-mean gauge, integration by parts removes the derivative of the variation. -/
theorem ambient_tangentialMean_deriv
    (hΓ : IsSmoothPeriodic L (Γ 0)) (hV : IsSmoothPeriodic L (V 0))
    (hX : IsSmoothPeriodic L X) (hY : IsSmoothPeriodic L Y)
    (hΓ' : HasDerivAt (fun τ ↦ toCircle L (deriv (Γ τ))) (toCircle L (deriv X)) 0)
    (hV' : HasDerivAt (fun τ ↦ toCircle L (V τ)) (toCircle L Y) 0)
    (hΓs : ∀ᶠ τ in 𝓝 0, IsSmoothPeriodic L (Γ τ))
    (hVs : ∀ᶠ τ in 𝓝 0, IsSmoothPeriodic L (V τ))
    (hmean : ∀ᶠ τ in 𝓝 0, circleMean L (fun s ↦ ⟪V τ s,deriv (Γ τ) s⟫_ℝ) = 0) :
    circleMean L (fun s ↦ ⟪Y s,deriv (Γ 0) s⟫_ℝ) =
      circleMean L (fun s ↦ ⟪deriv (V 0) s,X s⟫_ℝ) := by
  let P := innerCircleCLM (L := L)
  have h := (ChartPrimitive.mean (L := L)).hasFDerivAt.comp_hasDerivAt 0
    (P.hasDerivAt_of_bilinear (fun _ ↦ hV') (fun _ ↦ hΓ'))
  have he : (fun τ ↦ ChartPrimitive.mean (P (toCircle L (V τ)) (toCircle L (deriv (Γ τ))))) =ᶠ[𝓝 0]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [hΓs,hVs,hmean] with τ hΓτ hVτ hmeanτ
    change circleMean L (fun s ↦ ⟪toCircle L (V τ) (s : AddCircle L),
      toCircle L (deriv (Γ τ)) (s : AddCircle L)⟫_ℝ) = 0
    simpa only [toCircle_apply hΓτ.deriv.smooth.continuous hΓτ.deriv.periodic,
      toCircle_apply hVτ.smooth.continuous hVτ.periodic] using hmeanτ
  have h0 := (h.congr_of_eventuallyEq he.symm).unique (hasDerivAt_const _ _)
  rw [map_add] at h0
  have hread {a b : ℝ → ℝ³} (ha : IsSmoothPeriodic L a) (hb : IsSmoothPeriodic L b) :
      ChartPrimitive.mean (P (toCircle L a) (toCircle L b)) =
        circleMean L (fun s ↦ ⟪a s,b s⟫_ℝ) := by
    change circleMean L (fun s ↦ ⟪toCircle L a (s : AddCircle L),toCircle L b (s : AddCircle L)⟫_ℝ) = _
    simp only [toCircle_apply ha.smooth.continuous ha.periodic,toCircle_apply hb.smooth.continuous hb.periodic]
  rw [hread hV hX.deriv,hread hY hΓ.deriv,circleMean_inner_deriv_swap hV hX] at h0
  linarith

end GPFilament.Coordinate
