/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.RegionalCoreEnergy

/-! # The tangential contribution to the regional energy -/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Function
open scoped ContDiff Topology

namespace GPFilament.Regional

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {w : ℝ → ℝ} {K : ℝ} {B : FilamentData} {t : ℝ}

def longDensity (B : FilamentData) (t : ℝ) (h : ℝ³ → ℂ) (p : ℝ × ℝ²) : ℝ :=
  jac B t p *
    ((1-B.cut ‖p.2‖)*‖fderiv ℝ h (B.point t p.1 p.2) (B.tangent t p.1)‖^2 +
      B.cut ‖p.2‖ * (‖V B t (B.point t p.1 p.2)‖^2 * longGrad B t h p))

theorem longFormOn_eq (A : Set ℝ²) (h : ℝ³ → ℂ) :
    B.longFormOn t A h = ∫ s in (0:ℝ)..B.L, ∫ y in A, longDensity B t h (s,y) := by
  unfold FilamentData.longFormOn
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun y ↦ by
    unfold longDensity longGrad jac lam Exterior.tubeJacobian
    dsimp
    ring

theorem longDensity_nonneg (H : IsStaticBackground w K B t)
    (h : ℝ³ → ℂ) (p : ℝ × ℝ²) (hp : ‖p.2‖ ≤ radius B) :
    0 ≤ longDensity B t h p := by
  have hj : 0 ≤ jac B t p := (by positivity [(scales H).1,(scales H).2.1] : 0 ≤ (1/(2*K))*B.ε⁻¹).trans (jac_bounds H p hp).1
  unfold longDensity longGrad
  positivity [(cut_mem B ‖p.2‖).1,sub_nonneg.mpr (cut_mem B ‖p.2‖).2]

theorem longForm_nonneg (H : IsStaticBackground w K B t) (h : ℝ³ → ℂ) : 0 ≤ B.longForm t h := by
  rw [FilamentData.longForm,longFormOn_eq]
  have hRR : B.R ≤ radius B := by rw [(scales H).2.2.2.2.1]; linarith [(scales H).2.2.2.1]
  exact intervalIntegral.integral_nonneg H.scales.1.le fun s _ ↦
    setIntegral_nonneg measurableSet_ball fun y hy ↦
      longDensity_nonneg H h (s,y) ((mem_ball_zero_iff.mp hy).le.trans hRR)

theorem longDensity_continuousOn (H : IsStaticBackground w K B t) {a : ℝ} (ha : 0 < a)
    (hV : ∀ x, B.r₁ ≤ B.dist t x → a ≤ ‖V B t x‖) {h : ℝ³ → ℂ} (hh : ContDiff ℝ ∞ h) :
    ContinuousOn (longDensity B t h) (univ ×ˢ ball 0 (radius B)) := by
  set X : ℝ × ℝ² → ℝ³ := uncurry (B.point t)
  let W : Set (ℝ × ℝ²) := univ ×ˢ ball (0:ℝ²) (radius B)
  have hX : Continuous X := (point_smooth H).continuous
  have hT : Continuous (B.tangent t) :=
    ((H.tube.framed.smooth.deriv' (n := ∞)).continuous.const_smul (lam B t)⁻¹)
  have hJ : Continuous (jac B t) := Exterior.tubeJacobian_continuous H.tube.framed
  have hcut : Continuous (fun p : ℝ × ℝ² ↦ B.cut ‖p.2‖) := (cut_smooth B).continuous.comp continuous_snd.norm
  have hh' : Continuous (fun p : ℝ × ℝ² ↦ fderiv ℝ h (X p) (B.tangent t p.1)) :=
    ((hh.continuous_fderiv (by simp)).comp hX).clm_apply (hT.comp continuous_fst)
  have hphase : ContinuousOn (fun p : ℝ × ℝ² ↦ B.cut ‖p.2‖ *
      (‖V B t (X p)‖^2 * ‖fderiv ℝ (ψ B t h) (X p) (B.tangent t p.1)‖^2)) W := by
    intro p hp
    have hy := mem_ball_zero_iff.mp hp.2
    by_cases hr : ‖p.2‖ < B.r₁
    · apply ContinuousAt.continuousWithinAt
      apply (show ContinuousAt (fun _ : ℝ × ℝ² ↦ (0:ℝ)) p from continuousAt_const).congr_of_eventuallyEq
      filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hr] with q hq
      rw [cut_zero H (norm_nonneg q.2) hq.le,zero_mul]
    · have hdist : B.r₁ ≤ B.dist t (X p) := by
        change B.r₁ ≤ B.dist t (B.point t p.1 p.2)
        rw [dist_point H _ hy]
        exact le_of_not_gt hr
      have hd := ((quotient_contDiffAt H hh ha hV hdist).fderiv_right (m := 0) (by simp)).continuousAt.comp
        hX.continuousAt
      exact (hcut.continuousAt.mul (((slice_smooth H).continuous.comp hX).norm.pow 2 |>.continuousAt.mul
        ((hd.clm_apply (hT.comp continuous_fst).continuousAt).norm.pow 2))).continuousWithinAt
  exact hJ.continuousOn.mul ((((continuous_const.sub hcut).mul (hh'.norm.pow 2)).continuousOn).add hphase)

theorem farForm_le_longForm (H : IsStaticBackground w K B t) {a : ℝ} (ha : 0 < a)
    (hV : ∀ x, B.r₁ ≤ B.dist t x → a ≤ ‖V B t x‖) {h : ℝ³ → ℂ} (hh : ContDiff ℝ ∞ h) :
    B.farForm t h ≤ B.longForm t h := by
  let D := ball (0:ℝ²) B.R
  let A := D \ ball 0 (B.R/4)
  have hR : B.R < radius B := by rw [(scales H).2.2.2.2.1]; linarith [(scales H).2.2.2.1]
  have hL := H.scales.1.le
  have hAc : MeasurableSet A := measurableSet_ball.diff measurableSet_ball
  have hD (s : ℝ) : ContinuousOn (fun y ↦ longDensity B t h (s,y)) (closedBall 0 B.R) :=
    (longDensity_continuousOn H ha hV hh).comp (continuous_const.prodMk continuous_id).continuousOn
      (show MapsTo (Prod.mk s : ℝ² → ℝ × ℝ²) _ _ from fun y hy ↦
        ⟨mem_univ _,mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hy).trans_lt hR)⟩)
  have hI : IntegrableOn (longDensity B t h) (uIoc 0 B.L ×ˢ D) :=
    ((longDensity_continuousOn H ha hV hh).mono (show Icc 0 B.L ×ˢ closedBall (0:ℝ²) B.R ⊆ _ from
      fun _ hp ↦ ⟨mem_univ _,mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hp.2).trans_lt hR)⟩)
      |>.integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall _ _))).mono_set
        (prod_mono (by rw [uIoc_of_le hL]; exact Ioc_subset_Icc_self) ball_subset_closedBall)
  rw [FilamentData.farForm,FilamentData.longForm,longFormOn_eq,longFormOn_eq]
  apply intervalIntegral.integral_mono_on hL
    (intervalIntegrable_nested hAc (hI.mono_set (prod_mono subset_rfl sdiff_subset)))
    (intervalIntegrable_nested measurableSet_ball hI)
  intro s _
  refine setIntegral_mono_set ((hD s).integrableOn_compact (isCompact_closedBall _ _) |>.mono_set ball_subset_closedBall)
    ?_ (show A ⊆ D from sdiff_subset).eventuallySubset
  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
  exact longDensity_nonneg H h (s,y) ((mem_ball_zero_iff.mp hy).le.trans hR.le)

end GPFilament.Regional

end
