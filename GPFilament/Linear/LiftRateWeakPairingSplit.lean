/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateWeakCorrection
public import GPFilament.Linear.LiftRateWeakFluxPairing
import GPFilament.Linear.LiftRateCoefficientEnvelopes
import GPFilament.Linear.LiftStaticCombine
import GPFilament.Linear.LiftStaticPeriods

/-! # The weak axial pairing as a tangent flux and a lower-order source -/

@[expose] public noncomputable section

open Set Metric Function MeasureTheory
open scoped ContDiff InnerProductSpace

namespace GPFilament.LiftRate

open LiftStatic LiftSize Moving

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²

/-- The order-zero source that accompanies the transferred tangent flux. -/
def weakLowerSource (B : FilamentData) (t m : ℝ) (W : Q → ℂ) (b : ℝ → ℝ) (s : ℝ) (y : ℝ²) : ℂ :=
  b s • along (horizontal (B.e₁ · t) (B.e₂ · t)) W (s,y)+weakFluxCorrection B t m W b s y

theorem weakLowerSource_continuousOn {w K B t} (H : IsStaticBackground w K B t)
    {m : ℝ} (hm : 0 < m) {W : Q → ℂ} (hW : ContDiff ℝ ∞ W) {b : ℝ → ℝ} (hb : Continuous b) :
    ContinuousOn (uncurry (weakLowerSource B t m W b)) (univ ×ˢ closedBall 0 B.R) := by
  let X := horizontal (B.e₁ · t) (B.e₂ · t)
  let T₀ := smoothTangentDirection B t
  let V := (B.V · t) ∘ uncurry (B.point t)
  let c (p : Q) := B.cut ‖p.2‖
  let D := (univ : Set ℝ) ×ˢ closedBall (0:ℝ²) B.R
  let Z := scaledWeakSource B t W
  let q (p : Q) := (c p:ℂ)*along T₀ V p*smoothReciprocal m (V p)
  have hR : B.R < Regional.radius B := by
    rw [(Regional.scales H).2.2.2.2.1]
    linarith [(Regional.scales H).2.2.2.1]
  have hX : ContDiff ℝ ∞ X := horizontal_smooth H
  have hT₀ := smoothTangentDirection_smooth H
  have hV : ContDiff ℝ ∞ V := (Regional.slice_smooth H).comp (Regional.point_smooth H)
  have hq : Continuous q := ((Complex.ofRealCLM.continuous.comp ((Regional.cut_smooth B).continuous.comp continuous_snd.norm)).mul
    ((hV.continuous_fderiv (by simp)).clm_apply hT₀.continuous)).mul ((smoothReciprocal_smooth hm).continuous.comp hV.continuous)
  have hZ : Continuous Z := (((tubeMetric_smooth H).continuous.const_mul (speed B.γ t)).div_const _).smul hW.continuous
  have hb' : Continuous (b ∘ Prod.fst : Q → ℝ) := hb.comp continuous_fst
  have hv := (hb'.smul ((hW.continuous_fderiv (by simp)).clm_apply hX.continuous)).add
    (hb'.smul (Complex.conjCLE.continuous.comp hq |>.mul hZ))
  refine hv.continuousOn.congr ?_
  intro p hp
  have ht := smoothTangentDirection_eq H ((mem_closedBall_zero_iff.mp hp.2).trans hR.le)
  have he : along T₀ V p = along (tangentDirection B t) V p := congrArg (fderiv ℝ V p) ht
  rcases p with ⟨s,y⟩
  unfold weakLowerSource weakFluxCorrection weakTangentCorrection
  change b s • along X W (s,y) +
      b s • (star ((B.cut ‖y‖:ℂ)*along (tangentDirection B t) V (s,y)*smoothReciprocal m (V (s,y)))*Z (s,y)) =
    b s • along X W (s,y) +
      b s • (star ((B.cut ‖y‖:ℂ)*along T₀ V (s,y)*smoothReciprocal m (V (s,y)))*Z (s,y))
  rw [he]

set_option maxHeartbeats 850000 in
theorem weak_source_pairing_split {w K B t R₀} (H : IsStaticBackground w K B t)
    {m : ℝ} (hm : 0 < m) (hV : ∀ p : Q, ‖p.2‖ < Regional.radius B →
      B.cut ‖p.2‖ ≠ 0 → m < ‖B.V (B.point t p.1 p.2) t‖)
    (hR : R₀ < B.R) {W : Q → ℂ} (hW : ContDiff ℝ ∞ W)
    (hWp : ∀ y, Periodic (fun s ↦ W (s,y)) B.L) (hWs : ∀ s y, R₀ ≤ ‖y‖ → W (s,y) = 0)
    {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (hbp : Periodic b B.L)
    {u : ℝ³ → ℂ} (hu : ContDiff ℝ ∞ u) :
    sourcePairing B t (fun s y ↦ -(deriv b s) • W (s,y)) u =
      sourcePairing B t (weakLowerSource B t m W b) u+weakFluxPairing B t m (scaledWeakSource B t W) b u := by
  let U := u ∘ uncurry (B.point t)
  let V := (B.V · t) ∘ uncurry (B.point t)
  let T := tangentDirection B t
  let X := horizontal (B.e₁ · t) (B.e₂ · t)
  let Z := scaledWeakSource B t W
  let D := ball (0:ℝ²) B.R
  let F (p : Q) := b p.1*⟪along X W p,U p⟫_ℝ
  let G (p : Q) := b p.1*⟪W p,along X U p⟫_ℝ
  let L (p : Q) := ⟪weakLowerSource B t m W b p.1 p.2,U p⟫_ℝ
  let J (p : Q) := b p.1*((1-B.cut ‖p.2‖)*⟪Z p,along T U p⟫_ℝ+
    B.cut ‖p.2‖*⟪Z p,V p*along T (weakQuotient B t m u) p⟫_ℝ)
  let c := B.ε⁻¹
  have hR' : B.R < Regional.radius B := by
    rw [(Regional.scales H).2.2.2.2.1]
    linarith [(Regional.scales H).2.2.2.1]
  have hU : ContDiff ℝ ∞ U := hu.comp (Regional.point_smooth H)
  have hUp (y : ℝ²) : Periodic (fun s ↦ U (s,y)) B.L := fun s ↦ congrArg u (point_periodic H y s)
  have hFrame : ContDiff ℝ ∞ (frameConnection (B.e₁ · t) (B.e₂ · t)) :=
    (H.tube.framed.smooth_fst.deriv' (n := ∞)).inner ℝ H.tube.framed.smooth_snd
  have hw := weak_axial_derivative H.scales.1 hR hb hbp hW hU hWp hUp hWs hFrame
  change (∫ s in (0:ℝ)..B.L, ∫ y in D, deriv b s*⟪W (s,y),U (s,y)⟫_ℝ) =
    -(∫ s in (0:ℝ)..B.L, ∫ y in D, F (s,y))-(∫ s in (0:ℝ)..B.L, ∫ y in D, G (s,y)) at hw
  have he : ∀ s y, ‖y‖ ≤ B.R → F (s,y)+G (s,y) = L (s,y)+J (s,y) := by
    intro s y hy
    have hp := hy.trans_lt hR'
    have he := weak_tangent_transfer_at H hm (p := (s,y)) hp (hV (s,y) hp) hu W
    change ⟪W (s,y),along X U (s,y)⟫_ℝ = _ at he
    unfold F G L J weakLowerSource weakFluxCorrection
    change _ = ⟪b s • along X W (s,y)+b s • _,U (s,y)⟫_ℝ+_
    rw [he,inner_add_left,real_inner_smul_left,real_inner_smul_left]
    dsimp only
    ring
  have hD (A₀ : Q → ℝ) (hA₀ : ContinuousOn A₀ (univ ×ˢ closedBall 0 B.R)) (s : ℝ) :
      IntegrableOn (fun y ↦ A₀ (s,y)) D :=
    ((hA₀.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy ↦ ⟨mem_univ _,hy⟩)).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hOut (A₀ : Q → ℝ) (hA₀ : ContinuousOn A₀ (univ ×ˢ closedBall 0 B.R)) :
      IntervalIntegrable (fun s ↦ ∫ y in D, A₀ (s,y)) volume 0 B.L :=
    Regional.intervalIntegrable_nested measurableSet_ball (((hA₀.mono (prod_mono (subset_univ (Icc 0 B.L)) Subset.rfl)).integrableOn_compact
      (isCompact_Icc.prod (isCompact_closedBall _ _))).mono_set
      (prod_mono (by rw [uIoc_of_le H.scales.1.le]; exact Ioc_subset_Icc_self) ball_subset_closedBall))
  have hX : ContDiff ℝ ∞ X := horizontal_smooth H
  have hc (f : Q → ℂ) (hf : ContDiff ℝ ∞ f) : Continuous (along X f) :=
    (hf.continuous_fderiv (by simp)).clm_apply hX.continuous
  have hF : ContinuousOn F (univ ×ˢ closedBall 0 B.R) := ((hb.continuous.comp continuous_fst).mul ((hc W hW).inner hU.continuous)).continuousOn
  have hG : ContinuousOn G (univ ×ˢ closedBall 0 B.R) := ((hb.continuous.comp continuous_fst).mul (hW.continuous.inner (hc U hU))).continuousOn
  have hL : ContinuousOn L (univ ×ˢ closedBall 0 B.R) := (weakLowerSource_continuousOn H hm hW hb.continuous).inner hU.continuous.continuousOn
  have hJ : ContinuousOn J (univ ×ˢ closedBall 0 B.R) := by
    have hh : ContinuousOn (F+G-L) (univ ×ˢ closedBall 0 B.R) := (hF.add hG).sub hL
    refine hh.congr ?_
    intro p hp
    have hy := (mem_closedBall_zero_iff.mp hp.2)
    rcases p with ⟨s,y⟩
    have hh := he s y hy
    change J (s,y) = F (s,y)+G (s,y)-L (s,y)
    linarith only [hh]
  have hPair : (∫ s in (0:ℝ)..B.L, ∫ y in D, F (s,y))+(∫ s in (0:ℝ)..B.L, ∫ y in D, G (s,y)) =
      (∫ s in (0:ℝ)..B.L, ∫ y in D, L (s,y))+(∫ s in (0:ℝ)..B.L, ∫ y in D, J (s,y)) := by
    rw [← intervalIntegral.integral_add (hOut F hF) (hOut G hG),← intervalIntegral.integral_add (hOut L hL) (hOut J hJ)]
    apply intervalIntegral.integral_congr
    intro s _
    change (∫ y in D, F (s,y))+(∫ y in D, G (s,y)) =
      (∫ y in D, L (s,y))+(∫ y in D, J (s,y))
    rw [← integral_add (hD F hF s) (hD G hG s),← integral_add (hD L hL s) (hD J hJ s)]
    exact setIntegral_congr_fun measurableSet_ball (fun y hy ↦ he s y (mem_ball_zero_iff.mp hy).le)
  have hneg : sourcePairing B t (fun s y ↦ -(deriv b s) • W (s,y)) u =
      -(c*(∫ s in (0:ℝ)..B.L, ∫ y in D, deriv b s*⟪W (s,y),U (s,y)⟫_ℝ)) := by
    unfold sourcePairing
    simp_rw [real_inner_smul_left,neg_mul,integral_neg,intervalIntegral.integral_neg,mul_neg]
    rfl
  rw [hneg,hw]
  change _ = c*(∫ s in (0:ℝ)..B.L, ∫ y in D, L (s,y))+c*(∫ s in (0:ℝ)..B.L, ∫ y in D, J (s,y))
  linear_combination c*hPair

end GPFilament.LiftRate

end
