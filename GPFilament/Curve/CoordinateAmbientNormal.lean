/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateFamilyField
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # The projected ambient derivative -/

@[expose] public noncomputable section

open Function Filter Set
open scoped ContDiff Topology InnerProductSpace Matrix

namespace GPFilament.Coordinate

open _root_.GPFilament.Field NormalKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {L lam a δ 𝔠 : ℝ} [Fact (0 < L)]
variable {Γ : ℝ → ℝ → ℝ³} {X e₁ e₂ : ℝ → ℝ³} {l : ℝ → ℝ} {μ : ℝ}

/-- Smoothness and periodicity of the normal velocity on a smooth embedded loop. -/
theorem loopVelocity_smooth_periodic {g : ℝ → ℝ³} (hg : IsSmoothPeriodic L g)
    (hne : ∀ s h, h ∈ HalfPeriod L → dividedDiff g s h ≠ 0) :
    IsSmoothPeriodic L (loopVelocity L δ 𝔠 lam g) := by
  have hN := smooth_periodic_evaluation finitePart_smooth finitePart_translate
    (fieldJet_smooth_periodic hg) (finitePart_eval hg hne).1
  have hN' : IsSmoothPeriodic L (loopField L g) := by
    rw [← funext (finitePart_eval hg hne).2]
    exact hN
  have h₁ := hg.deriv
  have h₂ := h₁.deriv
  have hc := (Field.cross.contDiff.comp h₁.smooth).clm_apply h₂.smooth
  refine ⟨?_,fun s ↦ ?_⟩
  · unfold loopVelocity tangentialField
    simp only [← Field.cross_apply]
    exact (hc.const_smul _).add ((hN'.smooth.sub
      (((hN'.smooth.inner ℝ (h₁.smooth.const_smul _)).div_const _).smul h₁.smooth)).const_smul _)
  · unfold loopVelocity tangentialField
    rw [h₁.periodic s,h₂.periodic s,hN'.periodic s]

omit [Fact (0 < L)] in
/-- In zero offset the ambient numerator derivative is the local variation. -/
theorem numeratorFamily_deriv (F : IsFramedCurve lam (Γ 0) e₁ e₂)
    (hl : HasDerivAt l μ 0) (hl₀ : l 0 = lam) {s : ℝ}
    (h₁ : HasDerivAt (fun τ ↦ deriv (Γ τ) s) (deriv X s) 0)
    (h₂ : HasDerivAt (fun τ ↦ deriv (deriv (Γ τ)) s) (deriv (deriv X) s) 0)
    (hs : ∀ᶠ τ in 𝓝 0, ‖deriv (Γ τ) s‖ = l τ)
    (hμ : ⟪deriv (Γ 0) s,deriv X s⟫_ℝ = lam*μ) :
    HasDerivAt (fun τ ↦ fieldNumerator (Γ τ) s 0) (fieldVariation (Γ 0) X s 0) 0 := by
  let u := fun τ ↦ deriv (Γ τ) s
  let v := fun τ ↦ (1/2 : ℝ) • deriv (deriv (Γ τ)) s
  have hC := Field.cross.hasDerivAt_of_bilinear (fun _ ↦ h₁) (fun _ ↦ h₂.const_smul (1/2 : ℝ))
  have hI := (hl.pow 3).inv (show l 0 ^ 3 ≠ 0 by rw [hl₀]; exact pow_ne_zero _ F.pos.ne')
  have h := hI.smul hC
  have he : (fun τ ↦ (l τ ^ 3)⁻¹ • Field.cross (u τ) (v τ)) =ᶠ[𝓝 0]
      fun τ ↦ fieldNumerator (Γ τ) s 0 := by
    filter_upwards [hs] with τ hτ
    rw [fieldNumerator,Field.diff_zero,Field.diffDeriv_zero,hτ,← Field.cross_apply]
  refine (h.congr_of_eventuallyEq he.symm).congr_deriv ?_
  rw [fieldVariation,Field.diff_zero,Field.diff_zero,Field.diffDeriv_zero,Field.diffDeriv_zero,
    F.speed,hμ,← Field.cross_apply,← Field.cross_apply,← Field.cross_apply]
  simp only [Pi.inv_apply,Pi.pow_apply,Pi.smul_apply,hl₀,map_smul]
  match_scalars
  all_goals first | rfl | (field_simp [F.pos.ne']; ring)

/-- Differentiate the lifted ambient velocity and read its normal components. -/
theorem projectedAmbient_deriv (F : IsFramedCurve lam (Γ 0) e₁ e₂) (hl : HasDerivAt l μ 0) (hl₀ : l 0 = lam)
    {s : ℝ} (h₁ : HasDerivAt (fun τ ↦ deriv (Γ τ) s) (deriv X s) 0)
    (h₂ : HasDerivAt (fun τ ↦ deriv (deriv (Γ τ)) s) (deriv (deriv X) s) 0)
    (hN : HasDerivAt (fun τ ↦ loopField L (Γ τ) s) (loopFieldVariation L (Γ 0) X s) 0)
    (hs : ∀ᶠ τ in 𝓝 0, ‖deriv (Γ τ) s‖ = l τ)
    (hμ : ⟪deriv (Γ 0) s,deriv X s⟫_ℝ = lam*μ)
    {b' : ℝ} (ha : HasDerivAt (fun τ ↦ liftComponent L (l τ) (Γ τ) (loopVelocity L δ 𝔠 (l τ) (Γ τ)) s) b' 0) :
    let c := 1 + δ*(Real.log (L*lam)+𝔠)
    let aZ := liftComponent L lam (Γ 0) (loopVelocity L δ 𝔠 lam (Γ 0)) s
    let P := readComponents (e₁ s) (e₂ s)
    HasDerivAt (fun τ ↦ P (constantSpeedLift L (l τ) (Γ τ) (loopVelocity L δ 𝔠 (l τ) (Γ τ)) s))
      (P ((2*c) • fieldVariation (Γ 0) X s 0 + (2*δ*μ/lam) • fieldNumerator (Γ 0) s 0 +
        δ • normalFieldVariation L lam (Γ 0) X s + (aZ/lam) • deriv X s)) 0 := by
  intro c aZ P
  let C (τ : ℝ) := 1 + δ*(Real.log (L*l τ)+𝔠)
  let T (τ : ℝ) := (l τ)⁻¹ • deriv (Γ τ) s
  let N (τ : ℝ) := loopField L (Γ τ) s
  let A (τ : ℝ) := liftComponent L (l τ) (Γ τ) (loopVelocity L δ 𝔠 (l τ) (Γ τ)) s
  let n (τ : ℝ) := ⟪N τ,T τ⟫_ℝ
  have hL : 0 < L := Fact.out
  have hc : HasDerivAt C (δ*μ/lam) 0 := by
    have hlog := ((hl.const_mul L).log (by rw [hl₀]; exact mul_ne_zero hL.ne' F.pos.ne')).add_const 𝔠
    refine ((hlog.const_mul δ).const_add 1).congr_deriv ?_
    rw [hl₀]
    field_simp [F.pos.ne',hL.ne']
  have ht := (hl.inv (hl₀.symm ▸ F.pos.ne')).smul h₁
  have hn := hN.inner ℝ ht
  have hLocal := ((hc.const_mul 2).smul (numeratorFamily_deriv F hl hl₀ h₁ h₂ hs hμ))
  have hNonlocal := (hN.sub (hn.smul ht)).const_smul δ
  have hA := ha.smul ht
  have hSum := (P.hasFDerivAt.comp_hasDerivAt 0 ((hLocal.add hNonlocal).add hA))
  have hEq : (fun τ ↦ P ((2*C τ) • fieldNumerator (Γ τ) s 0 + δ • (N τ - n τ • T τ) + A τ • T τ)) =ᶠ[𝓝 0]
      fun τ ↦ P (constantSpeedLift L (l τ) (Γ τ) (loopVelocity L δ 𝔠 (l τ) (Γ τ)) s) := by
    have hpos : ∀ᶠ τ in 𝓝 0, 0 < l τ :=
      hl.continuousAt.eventually (Ioi_mem_nhds (hl₀.symm ▸ F.pos))
    filter_upwards [hs,hpos] with τ hτ hτ'
    have hV : (2*C τ) • fieldNumerator (Γ τ) s 0 + δ • (N τ - n τ • T τ) =
        loopVelocity L δ 𝔠 (l τ) (Γ τ) s := by
      unfold loopVelocity
      rw [fieldNumerator,Field.diff_zero,Field.diffDeriv_zero,hτ]
      dsimp only [T,C,N,n,tangentialField]
      simp only [← Field.cross_apply,map_smul,smul_smul,div_eq_mul_inv]
      module
    rw [hV]
    unfold constantSpeedLift
    change P (loopVelocity L δ 𝔠 (l τ) (Γ τ) s + A τ • ((l τ)⁻¹ • deriv (Γ τ) s)) =
      P (loopVelocity L δ 𝔠 (l τ) (Γ τ) s + (A τ / l τ) • deriv (Γ τ) s)
    rw [smul_smul,div_eq_mul_inv]
  have hExact := hSum.congr_of_eventuallyEq hEq.symm
  refine hExact.congr_deriv ?_
  have hP : P (deriv (Γ 0) s) = 0 := by
    have h := readComponents_tangent F s
    change P (lam⁻¹ • deriv (Γ 0) s) = 0 at h
    rw [map_smul] at h
    exact (smul_eq_zero.mp h).resolve_left (inv_ne_zero F.pos.ne')
  simp only [C,Pi.inv_apply,Pi.smul_apply',hl₀,normalFieldVariation,tangentialField,c,aZ]
  simp only [map_add,map_sub,map_smul,hP,smul_zero,add_zero,sub_zero]
  module

end GPFilament.Coordinate
