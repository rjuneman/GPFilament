/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageResidualGeometry
public import GPFilament.Approximation.TubeCutoffGeometry
public import GPFilament.Approximation.StageResidualTransfer
import GPFilament.Approximation.MotionFamilyModel

/-! # The spatial Jacobian and physical velocity of the stage tube -/

@[expose] public noncomputable section

open Set Metric Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.StageResidual

open PhaseKernel TransferSymbol GPFilament.Cycle

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "H" => ℝ × ℝ²

private theorem tubeMap_jet_of_families (n : ℕ) (M : ℕ → ℝ) :
    ∃ B ≥ 0, ∀ {d T : ℝ} {γ e₁ e₂ : ℝ → ℝ → ℝ³},
      d ≤ 1 → 0 < T → IsBoundedFamily n M (Icc 0 T) γ →
      IsBoundedFamily n M (Icc 0 T) e₁ → IsBoundedFamily n M (Icc 0 T) e₂ →
      JetBound n (tubeDomain d ×ˢ Icc 0 T) (tubeMap γ e₁ e₂) B := by
  let C := CurveStep.orderBound M n
  let L : ℝ →L[ℝ] ℝ³ →L[ℝ] ℝ³ := lsmul ℝ ℝ
  have hC : 0 ≤ C := CurveStep.orderBound_nonneg _ _
  refine ⟨C + ‖L‖*(2:ℝ)^n*1*C + ‖L‖*(2:ℝ)^n*1*C,by positivity,?_⟩
  intro d T γ e₁ e₂ hd hT hγ h₁ h₂
  let S := tubeDomain d ×ˢ Icc 0 T
  have hS : UniqueDiffOn ℝ S := (isOpen_univ.prod isOpen_ball).uniqueDiffOn.prod (uniqueDiffOn_Icc hT)
  let A : H × ℝ →L[ℝ] ℝ × ℝ := ((fst ℝ ℝ ℝ²).comp (fst ℝ H ℝ)).prod (snd ℝ H ℝ)
  have hA : ‖A‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
    change ‖(x.1.1,x.2)‖ ≤ 1*‖x‖
    simp only [one_mul,Prod.norm_def]
    exact max_le_max (norm_fst_le x.1) le_rfl
  have hLift {g : ℝ → ℝ → ℝ³} (hg : IsBoundedFamily n M (Icc 0 T) g) :
      JetBound n S (fun q : H × ℝ ↦ g q.1.1 q.2) C :=
    (CurveStep.family_orderBound hg).affine A.toContinuousAffineMap
      (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)) hS (fun q hq ↦ ⟨mem_univ _,hq.2⟩) hA
  have hcoord (i : Fin 2) : JetBound n S (fun q : H × ℝ ↦ q.1.2 i) 1 := by
    let P := (EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ).comp
      ((snd ℝ ℝ ℝ²).comp (fst ℝ H ℝ))
    have hP : ‖P‖ ≤ 1 := by
      refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
      change ‖x.1.2 i‖ ≤ 1*‖x‖
      rw [one_mul]
      exact (PiLp.norm_apply_le x.1.2 i).trans ((norm_snd_le x.1).trans (norm_fst_le x))
    exact JetBound.linear P hS hP (fun q hq ↦ (PiLp.norm_apply_le q.1.2 i).trans
      ((mem_ball_zero_iff.mp hq.1.2).le.trans hd))
  exact (((hLift hγ).add ((hcoord 0).bilinear L (hLift h₁) hS) hS).add
      ((hcoord 1).bilinear L (hLift h₂) hS) hS).congr (fun _ _ ↦ rfl)

private theorem tubeRate_eq {d T c : ℝ} (hT : 0 < T) (_hc : 0 < c)
    {γ e₁ e₂ : ℝ → ℝ → ℝ³}
    (hγ : ContDiffOn ℝ ∞ (uncurry γ) (univ ×ˢ Icc 0 T))
    (h₁ : ContDiffOn ℝ ∞ (uncurry e₁) (univ ×ˢ Icc 0 T))
    (h₂ : ContDiffOn ℝ ∞ (uncurry e₂) (univ ×ˢ Icc 0 T))
    (hX : ContDiffOn ℝ ∞ (tubeMap γ e₁ e₂) (tubeDomain d ×ˢ Icc 0 T))
    {q : H × ℝ} (hq : q ∈ tubeDomain d ×ˢ Icc 0 T) :
    c⁻¹ • fderivWithin ℝ (tubeMap γ e₁ e₂) (tubeDomain d ×ˢ Icc 0 T) q (0,1) =
      tubeMap (physicalRate T c γ) (physicalRate T c e₁) (physicalRate T c e₂) q := by
  have hLine : HasDerivWithinAt (fun τ : ℝ ↦ (q.1,τ)) ((0,1) : H × ℝ) (Icc 0 T) q.2 :=
    ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)).hasDerivWithinAt
  have hm : MapsTo (fun τ : ℝ ↦ (q.1,τ)) (Icc 0 T) (tubeDomain d ×ˢ Icc 0 T) :=
    fun _ ht ↦ ⟨hq.1,ht⟩
  have hF := ((hX.differentiableOn (by simp) q hq).hasFDerivWithinAt.comp_hasDerivWithinAt
    q.2 hLine hm).derivWithin (uniqueDiffOn_Icc hT _ hq.2)
  have hSlice (g : ℝ → ℝ → ℝ³) (hg : ContDiffOn ℝ ∞ (uncurry g) (univ ×ˢ Icc 0 T)) :
      HasDerivWithinAt (g q.1.1) (derivWithin (g q.1.1) (Icc 0 T) q.2) (Icc 0 T) q.2 := by
    have hSliceSmooth : ContDiffOn ℝ ∞ (g q.1.1) (Icc 0 T) :=
      hg.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun t ht ↦ ⟨mem_univ _,ht⟩)
    exact (hSliceSmooth.differentiableOn (by simp) _ hq.2).hasDerivWithinAt
  have hsum := (((hSlice γ hγ).add ((hSlice e₁ h₁).const_smul (q.1.2 0))).add
    ((hSlice e₂ h₂).const_smul (q.1.2 1))).derivWithin (uniqueDiffOn_Icc hT _ hq.2)
  rw [← hF,show (tubeMap γ e₁ e₂ ∘ fun t ↦ (q.1,t)) =
    (fun t ↦ γ q.1.1 t + q.1.2 0 • e₁ q.1.1 t + q.1.2 1 • e₂ q.1.1 t) from rfl]
  change c⁻¹ • derivWithin (γ q.1.1 + q.1.2 0 • e₁ q.1.1 + q.1.2 1 • e₂ q.1.1) (Icc 0 T) q.2 = _
  rw [hsum]
  simp only [tubeMap,tubePoint,physicalRate,smul_add,smul_comm (c⁻¹)]

/-- Quantitative data for applying the normalized chart transfer. -/
theorem tube_geometry {L m₀ : ℝ} (hL : 0 < L) (hm₀ : 0 < m₀) (M : ℕ → ℝ) :
    ∃ d > 0, ∃ D : ℝ, ∀ n : ℕ, ∃ B ≥ 0, ∃ V ≥ 0,
    ∀ {r T c : ℝ} {lam : ℝ → ℝ} {γ e₁ e₂ : ℝ → ℝ → ℝ³},
      r ≤ d → 0 < T → 0 < c →
      IsTubeFamily L (n+1) M m₀ (Icc 0 T) lam γ e₁ e₂ →
      IsBoundedFamily n M (Icc 0 T) (physicalRate T c γ) →
      IsBoundedFamily n M (Icc 0 T) (physicalRate T c e₁) →
      IsBoundedFamily n M (Icc 0 T) (physicalRate T c e₂) →
      let X := tubeMap γ e₁ e₂
      let S := tubeDomain r ×ˢ Icc 0 T
      ContDiffOn ℝ ∞ X S ∧
      JetBound n S (fun q ↦ fiberDeriv X (tubeDomain r) (Icc 0 T) q) B ∧
      JetBound n S (fun q ↦ c⁻¹ • fderivWithin ℝ X S q (0,1)) V ∧
      ∀ q ∈ S, ∃ e : H ≃L[ℝ] ℝ³,
        fiberDeriv X (tubeDomain r) (Icc 0 T) q = (e : H →L[ℝ] ℝ³) ∧ ‖(e.symm : ℝ³ →L[ℝ] H)‖ ≤ D := by
  obtain ⟨d,hd,hd₁,D,hInv⟩ := tube_deriv_invertible (P := ℝ) hL hm₀ M
  refine ⟨d,hd,D,?_⟩
  intro n
  obtain ⟨A,hA,hX⟩ := tubeMap_jet (P := ℝ) (n+1) M hd₁
  obtain ⟨V,hV,hRate⟩ := tubeMap_jet_of_families n M
  let P := (compL ℝ H (H × ℝ) ℝ³).flip (inl ℝ H ℝ)
  refine ⟨‖P‖*A,by positivity,V,hV,?_⟩
  intro r T c lam γ e₁ e₂ hr hT hc hF hγ h₁ h₂ X S
  have hK := uniqueDiffOn_Icc hT
  have hu : UniqueDiffOn ℝ S := (isOpen_univ.prod isOpen_ball).uniqueDiffOn.prod hK
  have hu' : UniqueDiffOn ℝ (tubeDomain d ×ˢ Icc 0 T) :=
    (isOpen_univ.prod isOpen_ball).uniqueDiffOn.prod hK
  have hsub : S ⊆ tubeDomain d ×ˢ Icc 0 T :=
    prod_mono_left (prod_mono_right (ball_subset_ball hr))
  have hX' := MotionFamily.jet_restrict (hX hK hF) hu hu' hsub
  have hF' := (ChartForcing.derivative_jet hu hX').clm P hu
  have hZ := (hRate (hr.trans hd₁) hT hγ h₁ h₂).congr (fun _ hq ↦
    tubeRate_eq hT hc hF.curve.smooth hF.fst.smooth hF.snd.smooth hX'.smooth hq)
  exact ⟨hX'.smooth,hF',hZ,TubeCutoff.shrink_inverse hr (hInv (by omega) hK hF)⟩

end GPFilament.StageResidual
