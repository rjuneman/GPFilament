/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftStaticDrift
public import GPFilament.Linear.LiftStaticTangentDrift
import GPFilament.Linear.LiftGramArea
import GPFilament.Linear.LiftTube
import GPFilament.Linear.LiftStaticRadialDirections
import GPFilament.Linear.RegionalGeometry
import GPFilament.Linear.MovingCalculus

/-! # The source of a derivative of the lift coefficient -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.LiftStatic

open Projections LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The tangential drift with the conversion from parameter to length included. -/
def driftWeight (B : FilamentData) (t s : ℝ) (y : ℝ²) : ℝ :=
  matchingCutoff B.R y * (-(blendedDrift B t s y) / B.area t s y)

private theorem weightedPhaseSlope_continuous {w K P B μ t} (hw : IsVortexProfile w)
    (H : IsLiftBackground w K P B μ t) (hmod : B.ε ^ (3 / 4 : ℝ) ≤ 1 / 2) :
    ContinuousOn (fun p : ℝ × ℝ² ↦
      B.cut ‖p.2‖ * phaseSlope (B.V · t) (B.point t p.1 p.2) (B.tangent t p.1))
        (univ ×ˢ ball (0 : ℝ²) (Regional.radius B)) := by
  let X := uncurry (B.point t)
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have hX : Continuous X := (Regional.point_smooth Hs).continuous
  have hτ : Continuous (B.tangent t) :=
    ((H.tube.framed.smooth.deriv' (n := ∞)).continuous.const_smul (Regional.lam B t)⁻¹)
  obtain ⟨m,hm,hV⟩ := Regional.lower_V_off_core hw
  have hc : Continuous (fun p : ℝ × ℝ² ↦ B.cut ‖p.2‖) :=
    (Regional.cut_smooth B).continuous.comp continuous_snd.norm
  have hv := Regional.slice_smooth Hs
  intro p hp
  by_cases hr : ‖p.2‖ < B.r₁
  · apply ContinuousAt.continuousWithinAt
    apply (show ContinuousAt (fun _ : ℝ × ℝ² ↦ (0 : ℝ)) p from continuousAt_const).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hr] with q hq
    rw [Regional.cut_zero Hs (norm_nonneg _) hq.le,zero_mul]
  · have hdist : B.r₁ ≤ B.dist t (X p) := by
      change B.r₁ ≤ B.dist t (B.point t p.1 p.2)
      rw [Regional.dist_point Hs _ (mem_ball_zero_iff.mp hp.2)]
      exact le_of_not_gt hr
    have hV₀ := hm.trans_le (hV Hs hmod (X p) hdist)
    have hd : Continuous (fun q : ℝ × ℝ² ↦ fderiv ℝ (B.V · t) (X q) (B.tangent t q.1)) :=
      ((hv.continuous_fderiv (by simp)).comp hX).clm_apply (hτ.comp continuous_fst)
    have hn : Continuous (fun q : ℝ × ℝ² ↦ ‖B.V (X q) t‖ ^ 2) :=
      (hv.continuous.comp hX).norm.pow 2
    have hnum : Continuous (fun q : ℝ × ℝ² ↦
        ⟪Complex.I * B.V (X q) t,fderiv ℝ (B.V · t) (X q) (B.tangent t q.1)⟫_ℝ) :=
      (continuous_const.mul (hv.continuous.comp hX)).inner hd
    exact (hc.continuousAt.mul (hnum.continuousAt.div hn.continuousAt (sq_pos_of_pos hV₀).ne')).continuousWithinAt

theorem driftWeight_continuous {w K P B μ t} (hw : IsVortexProfile w)
    (H : IsLiftBackground w K P B μ t) (hmod : B.ε ^ (3 / 4 : ℝ) ≤ 1 / 2) :
    ContinuousOn (uncurry (driftWeight B t)) (univ ×ˢ closedBall (0 : ℝ²) B.R) := by
  let X := uncurry (B.point t)
  let W := (univ : Set ℝ) ×ˢ closedBall (0 : ℝ²) B.R
  let Q := (univ : Set ℝ) ×ˢ ball (0 : ℝ²) (Regional.radius B)
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hr : B.R < Regional.radius B := by rw [Regional.radius,LiftGeometry.radius_eq]; linarith [LiftGeometry.radius_pos H.toIsMovingTube]
  have hX : Continuous X := (Regional.point_smooth Hs).continuous
  have hτ : Continuous (B.tangent t) :=
    ((H.tube.framed.smooth.deriv' (n := ∞)).continuous.const_smul (Regional.lam B t)⁻¹)
  have hblock : ContinuousOn (fun p : ℝ × ℝ² ↦
      B.cut ‖p.2‖ * phaseSlope (B.V · t) (X p) (B.tangent t p.1)) Q :=
    weightedPhaseSlope_continuous hw H hmod
  have hY := (Moving.smooth_velocity H.data ht).continuous.comp hX
  have hvel : Continuous (fun p : ℝ × ℝ² ↦ B.c * ⟪B.Y (X p) t,B.tangent t p.1⟫_ℝ) :=
    (hY.inner (hτ.comp continuous_fst)).const_mul _
  have hK' : ∀ p : ℝ × ℝ², p ∈ W → 0 < B.area t p.1 p.2 := by
    intro p hp
    have h := Exterior.tubeFactor_bounds H.tube p.1 ((mem_closedBall_zero_iff.mp hp.2).trans hr.le)
    exact mul_pos (gram_speed_pos H) ((by norm_num : (0 : ℝ) < 1 / 2).trans_le h.1)
  have harea : Continuous (uncurry (B.area t)) :=
    (tubeMetric_smooth Hs).continuous.const_mul (speed B.γ t)
  have hW : W ⊆ Q := fun p hp ↦
    ⟨hp.1,mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hp.2).trans_lt hr)⟩
  have hb : ContinuousOn (uncurry (blendedDrift B t)) W := by
    have he : uncurry (blendedDrift B t) = fun p ↦
        2 * (B.cut ‖p.2‖ * phaseSlope (B.V · t) (X p) (B.tangent t p.1)) -
          B.c * ⟪B.Y (X p) t,B.tangent t p.1⟫_ℝ := by
      funext p
      change (2 * B.cut ‖p.2‖) * phaseSlope (B.V · t) (X p) (B.tangent t p.1) -
        B.c * ⟪B.Y (X p) t,B.tangent t p.1⟫_ℝ = _
      rw [mul_assoc]
    rw [he]
    exact ((hblock.mono hW).const_mul 2).sub hvel.continuousOn
  have hcut : Continuous (fun p : ℝ × ℝ² ↦ matchingCutoff B.R p.2) :=
    (Matching.cutoff_smooth B.R).continuous.comp continuous_snd
  have heq : uncurry (driftWeight B t) = fun p ↦
      matchingCutoff B.R p.2 * (-(uncurry (blendedDrift B t) p) / uncurry (B.area t) p) := rfl
  rw [heq]
  have hz : ∀ p ∈ W, uncurry (B.area t) p ≠ 0 := fun p hp ↦ (hK' p hp).ne'
  have hdiv : ContinuousOn (fun p ↦ -(uncurry (blendedDrift B t) p) / uncurry (B.area t) p) W :=
    hb.neg.div harea.continuousOn hz
  exact hcut.continuousOn.mul hdiv

theorem driftWeight_sizes {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) :
    ∃ C ≥ 0, ∀ {P B μ t}, IsLiftBackground w K P B μ t →
      B.ε ≤ 1 → B.c ≤ B.ε → B.ε ^ (3 / 4 : ℝ) ≤ 1 / 2 →
      (∀ s y, ‖y‖ ≤ 2 * B.r₁ → |driftWeight B t s y| ≤ C * B.ε) ∧
        ∀ s y, 2 * B.r₁ ≤ ‖y‖ → ‖y‖ ≤ B.R →
          |driftWeight B t s y| ≤ C * (B.ε + B.c * ‖y‖) := by
  obtain ⟨A,hA,hD⟩ := blendedDrift_bounds hw K
  let C := 2 * max K 0 * (A + max K 0)
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro P B μ t H he hc hm
  have hK := zero_lt_one.trans_le (gram_background_K H)
  have hR := LiftGeometry.radius_pos H.toIsMovingTube
  have hcore : 2 * B.r₁ < B.R := by
    linarith [H.scales.2.2.2.2.2.1,H.scales.2.2.2.2.2.2.2.1]
  obtain ⟨h₀,h₁⟩ := hD H he hc hm
  have hA' (s : ℝ) (y : ℝ²) (hy : ‖y‖ ≤ B.R) : (2 * K)⁻¹ ≤ B.area t s y := by
    have hx := Exterior.tubeFactor_bounds H.tube s (hy.trans
      (by rw [LiftGeometry.radius_eq]; linarith : B.R ≤ 8 * B.d / B.ε))
    unfold FilamentData.area
    calc
      _ = K⁻¹ * (1 / 2) := by field_simp [hK.ne']
      _ ≤ _ := mul_le_mul H.speed_mem.1 hx.1 (by norm_num) (gram_speed_pos H).le
  have hB (s : ℝ) (y : ℝ²) (hy : ‖y‖ ≤ B.R) :
      |driftWeight B t s y| ≤ (2 * K) * |blendedDrift B t s y| := by
    have hpos : 0 < (2 * K)⁻¹ := by positivity
    have hh := hA' s y hy
    unfold driftWeight
    rw [abs_mul,abs_div,abs_neg,abs_of_nonneg (hpos.le.trans hh)]
    have hcut : |matchingCutoff B.R y| ≤ 1 := by
      unfold matchingCutoff
      rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    calc
      _ ≤ |blendedDrift B t s y| / B.area t s y :=
        mul_le_of_le_one_left (div_nonneg (abs_nonneg _) (hpos.le.trans hh)) hcut
      _ ≤ _ := (div_le_div_of_nonneg_left (abs_nonneg _) hpos hh).trans_eq
        (by rw [div_inv_eq_mul,mul_comm])
  constructor
  · intro s y hy
    refine (hB s y (hy.trans hcore.le)).trans
      ((mul_le_mul_of_nonneg_left (h₀ s y hy) (by positivity)).trans ?_)
    dsimp only [C]
    rw [max_eq_left hK.le]
    nlinarith only [show 0 ≤ K ^ 2 * B.ε by positivity [H.scales.2.2.2.1]]
  · intro s y hr hy
    rcases hy.lt_or_eq with hlt | heq
    · have hbound : |driftWeight B t s y| ≤ (2 * K) * (K * (B.ε + B.c * ‖y‖)) :=
        (hB s y hy).trans (mul_le_mul_of_nonneg_left (h₁ s y hr hlt) (by positivity))
      refine hbound.trans ?_
      dsimp only [C]
      rw [max_eq_left hK.le]
      nlinarith only [show 0 ≤ K * A * (B.ε + B.c * ‖y‖) by
        unfold FilamentData.c; positivity [H.scales.2.2.2.1]]
    · have hzero := Matching.cutoff_zero (R := B.R) hR (by linarith : 15 / 16 * B.R ≤ ‖y‖)
      unfold driftWeight
      rw [hzero,zero_mul,abs_zero]
      dsimp only [C,FilamentData.c]
      positivity [H.scales.2.2.2.1]
end GPFilament.LiftStatic

end
