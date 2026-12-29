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
import GPFilament.Approximation.DefectIncrementBounds
public import GPFilament.Approximation.StageResidualFamilyTransfer
public import GPFilament.Approximation.CurveStepFamilyGeometry

/-! # Joint jets of directional tube velocities -/

@[expose] public noncomputable section

open Set Metric Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.StageResidualFamily

open PhaseKernel TransferSymbol GPFilament.Cycle

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Fiber" => ℝ × ℝ²

set_option maxHeartbeats 600000 in
theorem tubeMap_jet_of_families {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (n : ℕ) (M : ℕ → ℝ) :
    ∃ B ≥ 0, ∀ {d : ℝ} {K : Set Q} {γ e₁ e₂ : ℝ → Q → ℝ³},
      d ≤ 1 → UniqueDiffOn ℝ K → IsBoundedFamily n M (K) γ →
      IsBoundedFamily n M (K) e₁ → IsBoundedFamily n M (K) e₂ →
      JetBound n (tubeDomain d ×ˢ K) (tubeMap γ e₁ e₂) B := by
  let C := CurveStep.orderBound M n
  let L : ℝ →L[ℝ] ℝ³ →L[ℝ] ℝ³ := lsmul ℝ ℝ
  have hC : 0 ≤ C := CurveStep.orderBound_nonneg _ _
  refine ⟨C + ‖L‖*(2:ℝ)^n*1*C + ‖L‖*(2:ℝ)^n*1*C,by positivity,?_⟩
  intro d K γ e₁ e₂ hd hK hγ h₁ h₂
  let S := tubeDomain d ×ˢ K
  have hS : UniqueDiffOn ℝ S := (isOpen_univ.prod isOpen_ball).uniqueDiffOn.prod hK
  let A : Fiber × Q →L[ℝ] ℝ × Q := ((fst ℝ ℝ ℝ²).comp (fst ℝ Fiber Q)).prod (snd ℝ Fiber Q)
  have hA : ‖A‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
    change ‖(x.1.1,x.2)‖ ≤ 1*‖x‖
    simp only [one_mul,Prod.norm_def]
    exact max_le_max (norm_fst_le x.1) le_rfl
  have hLift {g : ℝ → Q → ℝ³} (hg : IsBoundedFamily n M (K) g) :
      JetBound n S (fun q : Fiber × Q ↦ g q.1.1 q.2) C := by
    have Fiber' : JetBound n (univ ×ˢ K) (uncurry g) C :=
      ⟨hC,hg.smooth,fun k hk x hx ↦ (hg.bound k hk x hx).trans (CurveStep.le_orderBound M hk)⟩
    exact Fiber'.affine A.toContinuousAffineMap
      (uniqueDiffOn_univ.prod hK) hS (fun q hq ↦ ⟨mem_univ _,hq.2⟩) hA
  have hcoord (i : Fin 2) : JetBound n S (fun q : Fiber × Q ↦ q.1.2 i) 1 := by
    let P := (EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ).comp
      ((snd ℝ ℝ ℝ²).comp (fst ℝ Fiber Q))
    have hP : ‖P‖ ≤ 1 := by
      refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
      change ‖x.1.2 i‖ ≤ 1*‖x‖
      rw [one_mul]
      exact (PiLp.norm_apply_le x.1.2 i).trans ((norm_snd_le x.1).trans (norm_fst_le x))
    exact JetBound.linear P hS hP (fun q hq ↦ (PiLp.norm_apply_le q.1.2 i).trans
      ((mem_ball_zero_iff.mp hq.1.2).le.trans hd))
  exact (((hLift hγ).add ((hcoord 0).bilinear L (hLift h₁) hS) hS).add
      ((hcoord 1).bilinear L (hLift h₂) hS) hS).congr (fun _ _ ↦ rfl)


theorem tube_parameter_direction {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {K : Set Q} (hK : UniqueDiffOn ℝ K) {d c : ℝ} {v : Q}
    {γ e₁ e₂ : ℝ → Q → ℝ³}
    (hγ : ContDiffOn ℝ ∞ (uncurry γ) (univ ×ˢ K))
    (h₁ : ContDiffOn ℝ ∞ (uncurry e₁) (univ ×ˢ K))
    (h₂ : ContDiffOn ℝ ∞ (uncurry e₂) (univ ×ˢ K))
    (hX : ContDiffOn ℝ ∞ (tubeMap γ e₁ e₂) (tubeDomain d ×ˢ K))
    {q : Fiber × Q} (hq : q ∈ tubeDomain d ×ˢ K) :
    c⁻¹ • fderivWithin ℝ (tubeMap γ e₁ e₂) (tubeDomain d ×ˢ K) q (0,v) =
      tubeMap (CurveStep.familyDirectionalRate K c v γ)
        (CurveStep.familyDirectionalRate K c v e₁)
        (CurveStep.familyDirectionalRate K c v e₂) q := by
  let L : Q →ᴬ[ℝ] Fiber × Q := freezeLeft q.1
  have hm : MapsTo L K (tubeDomain d ×ˢ K) := fun _ hz ↦ ⟨hq.1,hz⟩
  have hd := ((hX q hq).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hF := (hd.comp q.2 L.hasFDerivAt.hasFDerivWithinAt hm).fderivWithin (hK _ hq.2)
  have hSlice (g : ℝ → Q → ℝ³) (hg : ContDiffOn ℝ ∞ (uncurry g) (univ ×ˢ K)) :
      DifferentiableWithinAt ℝ (g q.1.1) K q.2 :=
    ((hg.comp (freezeLeft (J := Q) q.1.1).contDiff.contDiffOn
      (fun z hz ↦ ⟨mem_univ _,hz⟩)) q.2 hq.2).differentiableWithinAt (by simp)
  have hs := (((hSlice γ hγ).hasFDerivWithinAt.add
    ((hSlice e₁ h₁).hasFDerivWithinAt.const_smul (q.1.2 0))).add
    ((hSlice e₂ h₂).hasFDerivWithinAt.const_smul (q.1.2 1))).fderivWithin (hK _ hq.2)
  have hval := congrArg (fun D : Q →L[ℝ] ℝ³ ↦ D v) hF
  change fderivWithin ℝ (tubeMap γ e₁ e₂ ∘ L) K q.2 v =
    fderivWithin ℝ (tubeMap γ e₁ e₂) (tubeDomain d ×ˢ K) q (0,v) at hval
  rw [← hval]
  change c⁻¹ • fderivWithin ℝ (γ q.1.1 + q.1.2 0 • e₁ q.1.1 + q.1.2 1 • e₂ q.1.1) K q.2 v = _
  rw [hs]
  change c⁻¹ • (fderivWithin ℝ (γ q.1.1) K q.2 v +
    q.1.2 0 • fderivWithin ℝ (e₁ q.1.1) K q.2 v +
    q.1.2 1 • fderivWithin ℝ (e₂ q.1.1) K q.2 v) = _
  simp only [tubeMap,tubePoint,CurveStep.familyDirectionalRate,smul_add,smul_comm (c⁻¹)]

/-- The tube has a uniformly invertible spatial derivative. Its normalized parameter column
is bounded by the family scale budget. -/
theorem tube_geometry_rates {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {L m₀ : ℝ} (hL : 0 < L) (hm₀ : 0 < m₀) (M : ℕ → ℝ) :
    ∃ d > 0, ∃ D : ℝ, ∀ n : ℕ, ∃ B ≥ 0, ∃ C ≥ 0,
    ∀ {r ε G : ℝ} {K : Set Q} {lam : Q → ℝ} {γ e₁ e₂ : ℝ → Q → ℝ³},
      r ≤ d → 0 < ε → 1 ≤ G → UniqueDiffOn ℝ K →
      IsTubeFamily L (n+1) M m₀ K lam γ e₁ e₂ →
      (∀ v : Q, ‖v‖ ≤ 1 →
        IsBoundedFamily n M K (CurveStep.familyDirectionalRate K (ε*G) v γ) ∧
        IsBoundedFamily n M K (CurveStep.familyDirectionalRate K (ε*G) v e₁) ∧
        IsBoundedFamily n M K (CurveStep.familyDirectionalRate K (ε*G) v e₂)) →
      let X := tubeMap γ e₁ e₂
      let S := tubeDomain r ×ˢ K
      ContDiffOn ℝ ∞ X S ∧
      JetBound n S (fun q ↦ fiberDeriv X (tubeDomain r) K q) B ∧
      JetBound n S (fun q ↦ ε⁻¹ • (fderivWithin ℝ X S q).comp (inr ℝ Fiber Q)) (C*G) ∧
      ∀ q ∈ S, ∃ e : Fiber ≃L[ℝ] ℝ³,
        fiberDeriv X (tubeDomain r) K q = (e : Fiber →L[ℝ] ℝ³) ∧ ‖(e.symm : ℝ³ →L[ℝ] Fiber)‖ ≤ D := by
  obtain ⟨d,hd,hd₁,D,hInv⟩ := tube_deriv_invertible (P := Q) hL hm₀ M
  refine ⟨d,hd,D,?_⟩
  intro n
  obtain ⟨A,hA,hX⟩ := tubeMap_jet (P := Q) (n+1) M hd₁
  obtain ⟨C,hC,hRate⟩ := tubeMap_jet_of_families (Q := Q) n M
  let L' := (compL ℝ Fiber (Fiber × Q) ℝ³).flip (inl ℝ Fiber Q)
  refine ⟨‖L'‖*A,by positivity,C,hC,?_⟩
  intro r ε G K lam γ e₁ e₂ hr hε hG hK hF hR X S
  have hu : UniqueDiffOn ℝ S := (isOpen_univ.prod isOpen_ball).uniqueDiffOn.prod hK
  have hu' : UniqueDiffOn ℝ (tubeDomain d ×ˢ K) :=
    (isOpen_univ.prod isOpen_ball).uniqueDiffOn.prod hK
  have hsub : S ⊆ tubeDomain d ×ˢ K := prod_mono_left (prod_mono_right (ball_subset_ball hr))
  have hX' := MotionFamily.jet_restrict (hX hK hF) hu hu' hsub
  have hD := ChartForcing.derivative_jet hu hX'
  have hF' := hD.clm L' hu
  refine ⟨hX'.smooth,hF',?_,TubeCutoff.shrink_inverse hr (hInv (by omega) hK hF)⟩
  let L'' := (compL ℝ Q (Fiber × Q) ℝ³).flip (inr ℝ Fiber Q)
  have hSm := ((hD.clm L'' hu).smooth).const_smul ε⁻¹
  apply operator_jet_of_unit hu (mul_nonneg hC (zero_le_one.trans hG)) hSm
  intro v hv
  obtain ⟨hγ,h₁,h₂⟩ := hR v hv
  have hz := hRate (hr.trans hd₁) hK hγ h₁ h₂
  have hz' := DefectIncrement.scale_jet hu hz G
  rw [abs_of_nonneg (zero_le_one.trans hG),mul_comm G C] at hz'
  refine hz'.congr (fun z hz₀ ↦ ?_)
  change ε⁻¹ • fderivWithin ℝ X S z (0,v) = G • tubeMap
    (CurveStep.familyDirectionalRate K (ε*G) v γ) (CurveStep.familyDirectionalRate K (ε*G) v e₁)
    (CurveStep.familyDirectionalRate K (ε*G) v e₂) z
  rw [← tube_parameter_direction hK hF.curve.smooth hF.fst.smooth hF.snd.smooth hX'.smooth hz₀]
  change ε⁻¹ • fderivWithin ℝ X S z (0,v) =
    G • ((ε*G)⁻¹ • fderivWithin ℝ X S z (0,v))
  rw [smul_smul,show G*(ε*G)⁻¹ = ε⁻¹ by field_simp [hε.ne', (zero_lt_one.trans_le hG).ne']]

end GPFilament.StageResidualFamily
