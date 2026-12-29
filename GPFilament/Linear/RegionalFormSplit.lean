/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.RegionalLongitudinal
public import GPFilament.Linear.RegionalBasis

/-! # Exact splitting of the form into the tube and its exterior -/

@[expose] public noncomputable section

open MeasureTheory Set Metric Function Filter InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.Regional

open Exterior Moving PhaseForm

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e" => fun i : Fin 3 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ³)
variable {w : ℝ → ℝ} {K : ℝ} {B : FilamentData} {t : ℝ}

abbrev raw (B : FilamentData) (t : ℝ) (h : ℝ³ → ℂ) :=
  movingDensity B.c (V B t) (B.Y · t) (B.θ · t) h h

abbrev phase (B : FilamentData) (t : ℝ) (h : ℝ³ → ℂ) :=
  phaseDensity B.c B.T B.V B.Y B.θ t (ψ B t h)

def cutFlux (B : FilamentData) (t : ℝ) (h : ℝ³ → ℂ) (x : ℝ³) : ℝ :=
  ∑ i, fderiv ℝ (aSpace B t) x (e i) *
    (massFlux (V B t) h i x + currentFlux B.c (V B t) (B.Y · t) (ψ B t h) i x)

def splitDensity (B : FilamentData) (t : ℝ) (h : ℝ³ → ℂ) (x : ℝ³) : ℝ :=
  (1-aSpace B t x)*raw B t h x + aSpace B t x*phase B t h x - cutFlux B t h x

theorem raw_continuous (H : IsStaticBackground w K B t)
    {h : ℝ³ → ℂ} (hh : ContDiff ℝ ∞ h) : Continuous (raw B t h) := by
  have hv := (slice_smooth H).continuous
  have hY := (smooth_velocity H.data (time_mem H)).continuous
  have ht := (smooth_phase H.data (time_mem H)).continuous
  have hd := hh.continuous_fderiv (by simp : (∞:ℕ∞ω) ≠ 0)
  have hc := hh.continuous
  unfold raw movingDensity
  exact (((continuous_finsetSum _ (fun j _ ↦
    (hd.clm_apply continuous_const).inner (hd.clm_apply continuous_const))).add
      (((hv.norm.pow 2).sub continuous_const).mul (hc.inner hc))).add
      (continuous_const.mul ((hv.inner hc).mul (hv.inner hc)))).sub
        (continuous_const.mul ((((continuous_const.mul hc).inner (hd.clm_apply hY))).add
          ((continuous_const.mul hc).inner (hd.clm_apply hY)))) |>.add
          ((continuous_const.mul ht).mul (hc.inner hc))

theorem flux_coeff_smoothAt (H : IsStaticBackground w K B t)
    {h : ℝ³ → ℂ} (hh : ContDiff ℝ ∞ h) {x : ℝ³} (hx : V B t x ≠ 0) (i : Fin 3) :
    ContDiffAt ℝ ∞ (massFlux (V B t) h i) x ∧
      ContDiffAt ℝ ∞ (currentFlux B.c (V B t) (B.Y · t) (ψ B t h) i) x := by
  have hv := slice_smooth H
  have hY := smooth_velocity H.data (time_mem H)
  have hp := smoothAt_quotient hv hh hx
  constructor
  · change ContDiffAt ℝ ∞ (fun x ↦ modulusSlope (V B t) x (e i) * densityWeight h x) x
    simp only [modulus_eq]
    exact (Complex.reCLM.contDiff.comp_contDiffAt x (smoothAt_logJet hv hx i)).mul (weight_smooth hh).contDiffAt
  · exact (((weight_smooth hv).contDiffAt.mul
      ((Complex.reCLM.contDiff.comp_contDiffAt x hp).mul (Complex.imCLM.contDiff.comp_contDiffAt x hp))).mul
      (drift_smoothAt hv hY hx i))

theorem phase_continuousAt (H : IsStaticBackground w K B t)
    {h : ℝ³ → ℂ} (hh : ContDiff ℝ ∞ h) {x : ℝ³} (hx : V B t x ≠ 0) :
    ContinuousAt (phase B t h) x := by
  have hv := slice_smooth H
  have hY := smooth_velocity H.data (time_mem H)
  have hvE : ∀ᶠ z in 𝓝 x, V B t z ≠ 0 := hv.continuous.continuousAt.eventually_ne hx
  have hc (i : Fin 3) :
      ContinuousAt (dx i (massFlux (V B t) h i)) x ∧
        ContinuousAt (dx i (currentFlux B.c (V B t) (B.Y · t) (ψ B t h) i)) x := by
    obtain ⟨hm,hc⟩ := flux_coeff_smoothAt H hh hx i
    exact ⟨((hm.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const),
      ((hc.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const)⟩
  have hsMass : ContinuousAt (fun z ↦ ∑ i, dx i (massFlux (V B t) h i) z) x := by
    simp only [Fin.sum_univ_three]
    exact ((hc 0).1.add (hc 1).1).add (hc 2).1
  have hsCur : ContinuousAt (fun z ↦ ∑ i, dx i (currentFlux B.c (V B t) (B.Y · t) (ψ B t h) i) z) x := by
    simp only [Fin.sum_univ_three]
    exact ((hc 0).2.add (hc 1).2).add (hc 2).2
  have hs := (((raw_continuous H hh).continuousAt.sub hsMass).sub hsCur)
  apply hs.congr_of_eventuallyEq
  filter_upwards [hvE] with z hz
  have hp := (smoothAt_quotient hv hh hz).differentiableAt (by simp)
  have hrw := density_raw_eq (c := B.c) (T := B.T) (Y := B.Y) (θ := B.θ) hv hh hz
  rw [raw_phase_eq hv hY hz hp] at hrw
  change raw B t h z = phase B t h z + (∑ i, dx i (currentFlux B.c (V B t) (B.Y · t) (ψ B t h) i) z)
    + ∑ i, dx i (massFlux (V B t) h i) z at hrw
  change phase B t h z = raw B t h z - (∑ i, dx i (massFlux (V B t) h i) z)
    - ∑ i, dx i (currentFlux B.c (V B t) (B.Y · t) (ψ B t h) i) z
  linarith only [hrw]

theorem cutFlux_zero (h : ℝ³ → ℂ) {x : ℝ³} {q : ℝ}
    (hx : aSpace B t =ᶠ[𝓝 x] fun _ ↦ q) : cutFlux B t h x = 0 := by
  simp [cutFlux,hx.fderiv_eq]

theorem cutFlux_continuous (H : IsStaticBackground w K B t) {a : ℝ} (ha : 0 < a)
    (hV : ∀ x, B.r₁ ≤ B.dist t x → a ≤ ‖V B t x‖) {h : ℝ³ → ℂ} (hh : ContDiff ℝ ∞ h) :
    Continuous (cutFlux B t h) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : B.r₁ ≤ B.dist t x
  · have hn := norm_ne_zero_iff.mp (ha.trans_le (hV x hx)).ne'
    have hda := ((aSpace_smooth H).continuous_fderiv (by simp : (∞:ℕ∞ω) ≠ 0)).continuousAt (x := x)
    have hc' (i : Fin 3) : ContinuousAt (fun y ↦ fderiv ℝ (aSpace B t) y (e i) *
        (massFlux (V B t) h i y + currentFlux B.c (V B t) (B.Y · t) (ψ B t h) i y)) x := by
      obtain ⟨hm,hc⟩ := flux_coeff_smoothAt H hh hn i
      exact (hda.clm_apply continuousAt_const).mul (hm.continuousAt.add hc.continuousAt)
    unfold cutFlux
    simp only [Fin.sum_univ_three]
    exact ((hc' 0).add (hc' 1)).add (hc' 2)
  · apply (show ContinuousAt (fun _ : ℝ³ ↦ (0:ℝ)) x from continuousAt_const).congr_of_eventuallyEq
    have hD := isOpen_lt (continuous_axisDist (B.curve t)) (show Continuous (fun _ : ℝ³ ↦ B.r₁) from continuous_const)
    filter_upwards [hD.mem_nhds (lt_of_not_ge hx)] with z hz
    refine cutFlux_zero (q := 0) h ?_
    filter_upwards [hD.mem_nhds hz] with y hy
    exact cut_zero H infDist_nonneg hy.le

theorem cutPhase_continuous (H : IsStaticBackground w K B t) {a : ℝ} (ha : 0 < a)
    (hV : ∀ x, B.r₁ ≤ B.dist t x → a ≤ ‖V B t x‖) {h : ℝ³ → ℂ} (hh : ContDiff ℝ ∞ h) :
    Continuous (fun x ↦ aSpace B t x * phase B t h x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : B.r₁ ≤ B.dist t x
  · have hn := norm_ne_zero_iff.mp (ha.trans_le (hV x hx)).ne'
    exact (aSpace_smooth H).continuous.continuousAt.mul (phase_continuousAt H hh hn)
  · apply (show ContinuousAt (fun _ : ℝ³ ↦ (0:ℝ)) x from continuousAt_const).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt (continuous_axisDist (B.curve t)) continuous_const).mem_nhds (lt_of_not_ge hx)] with z hz
    change B.cut (B.dist t z)*_ = 0
    rw [cut_zero H (show 0 ≤ B.dist t z from infDist_nonneg) hz.le,zero_mul]

theorem cutFlux_integrable (H : IsStaticBackground w K B t) {a : ℝ} (ha : 0 < a)
    (hV : ∀ x, B.r₁ ≤ B.dist t x → a ≤ ‖V B t x‖) {h : ℝ³ → ℂ} (hh : ContDiff ℝ ∞ h) :
    Integrable (cutFlux B t h) := by
  have hRR : B.R ≤ radius B := by rw [(scales H).2.2.2.2.1]; linarith [(scales H).2.2.2.1]
  obtain ⟨A,hA,hsub⟩ := tube_subset_compact H.tube hRR
  have hs := HasCompactSupport.of_support_subset_isCompact hA (f := cutFlux B t h) ?_
  · exact (cutFlux_continuous H ha hV hh).integrable_of_hasCompactSupport hs
  · intro x hx
    apply hsub
    change B.dist t x < B.R
    by_contra hn
    have hr : 2*B.r₁ < B.dist t x := by linarith [le_of_not_gt hn,(scales H).2.2.1,(scales H).2.2.2.2.2]
    exact hx (cutFlux_zero h (aSpace_off H hr))

theorem splitDensity_integral (H : IsStaticBackground w K B t) {a : ℝ} (ha : 0 < a)
    (hV : ∀ x, B.r₁ ≤ B.dist t x → a ≤ ‖V B t x‖) {h : ℝ³ → ℂ} (hh : IsSobolevSmooth h) :
    Integrable (splitDensity B t h) ∧
      movingForm B.c (V B t) (B.Y · t) (B.θ · t) h h = ∫ x, splitDensity B t h x := by
  have hr := (movingForm_eq_operator (c := B.c) H.scales.2.2.1 H.data (time_mem H) hh hh).1
  have hr' : Integrable (fun x ↦ (1-aSpace B t x)*raw B t h x) := by
    have hac := (aSpace_smooth H).continuous
    apply hr.norm.mono' ((continuous_const.sub hac).mul (raw_continuous H hh.1)).aestronglyMeasurable
    exact .of_forall fun x ↦ by
      change ‖(1-aSpace B t x)*raw B t h x‖ ≤ ‖raw B t h x‖
      have ha_mem : aSpace B t x ∈ Icc (0:ℝ) 1 := cut_mem B _
      rw [norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr ha_mem.2)]
      apply mul_le_of_le_one_left (norm_nonneg _)
      linarith [ha_mem.1]
  obtain ⟨hp,he⟩ := movingForm_phase (c := B.c) H.scales.2.2.1 H.data (time_mem H) (aSpace_bounded H) ha
    (fun x hx ↦ hV x (aSpace_tsupport H hx)) hh
  have hf := cutFlux_integrable H ha hV hh.1
  refine ⟨(hr'.add hp).sub hf,?_⟩
  change _ = ∫ x, ((1-aSpace B t x)*raw B t h x + aSpace B t x*phase B t h x) - cutFlux B t h x
  have hsum : Integrable (fun x ↦ (1-aSpace B t x)*raw B t h x + aSpace B t x*phase B t h x) :=
    hr'.add hp
  have heq : (∫ x, (1-aSpace B t x)*raw B t h x + aSpace B t x*phase B t h x) =
      (∫ x, (1-aSpace B t x)*raw B t h x) + ∫ x, aSpace B t x*phase B t h x := integral_add hr' hp
  rw [integral_sub hsum hf,heq,he]
  congr 1

theorem tube_form_split (H : IsStaticBackground w K B t) {a : ℝ} (ha : 0 < a)
    (hV : ∀ x, B.r₁ ≤ B.dist t x → a ≤ ‖V B t x‖) {h : ℝ³ → ℂ} (hh : IsSobolevSmooth h) :
    movingForm B.c (V B t) (B.Y · t) (B.θ · t) h h - B.longForm t h =
      (∫ s in (0:ℝ)..B.L, ∫ y in ball 0 B.R,
        jac B t (s,y) * splitDensity B t h (B.point t s y) - longDensity B t h (s,y)) +
        ∫ x in {x | B.R ≤ B.dist t x}, phase B t h x := by
  let D := ball (0:ℝ²) B.R
  let X := uncurry (B.point t)
  let A (p : ℝ × ℝ²) := jac B t p * splitDensity B t h (X p)
  let L := longDensity B t h
  let S := {x | B.R ≤ B.dist t x}
  have hS : MeasurableSet S := (isClosed_le continuous_const (continuous_axisDist (B.curve t))).measurableSet
  have hR := (scales H).2.2.2.1
  have hRR : B.R < radius B := by rw [(scales H).2.2.2.2.1]; linarith
  have hL := H.scales.1.le
  have hJ := tubeJacobian_continuous H.tube.framed
  have hSplit : Continuous (splitDensity B t h) :=
    (((continuous_const.sub (aSpace_smooth H).continuous).mul (raw_continuous H hh.1)).add
      (cutPhase_continuous H ha hV hh.1)).sub (cutFlux_continuous H ha hV hh.1)
  have hA : Continuous A := hJ.mul (hSplit.comp (point_smooth H).continuous)
  have hB : ContinuousOn L (Icc 0 B.L ×ˢ closedBall 0 B.R) :=
    (longDensity_continuousOn H ha hV hh.1).mono (fun p hp ↦
      ⟨mem_univ _,mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hp.2).trans_lt hRR)⟩)
  have hAI : IntegrableOn A (Icc 0 B.L ×ˢ closedBall 0 B.R) :=
    hA.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall _ _))
  have hBI : IntegrableOn L (Icc 0 B.L ×ˢ closedBall 0 B.R) :=
    hB.integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall _ _))
  have htI : IntegrableOn A (Ico 0 B.L ×ˢ ball 0 B.R) :=
    hAI.mono_set (prod_mono Ico_subset_Icc_self ball_subset_closedBall)
  have huv : uIoc 0 B.L ⊆ Icc 0 B.L := by rw [uIoc_of_le hL]; exact Ioc_subset_Icc_self
  have hAII := intervalIntegrable_nested measurableSet_ball (hAI.mono_set (prod_mono huv ball_subset_closedBall))
  have hBII := intervalIntegrable_nested measurableSet_ball (hBI.mono_set (prod_mono huv ball_subset_closedBall))
  obtain ⟨hi,he⟩ := splitDensity_integral H ha hV hh
  rw [he,← integral_add_compl hS.compl hi]
  have hcomp (x : ℝ³) (hx : x ∈ S) : splitDensity B t h x = phase B t h x := by
    have hxr : 2*B.r₁ < B.dist t x := lt_of_lt_of_le
      (by linarith [(scales H).2.2.1,(scales H).2.2.2.2.2] : 2*B.r₁ < B.R) hx
    have ho := aSpace_off H hxr
    simp only [splitDensity,ho.eq_of_nhds,cutFlux_zero h ho,sub_self,zero_mul,one_mul,zero_add,sub_zero]
  have hEq : (∫ x in (Sᶜ)ᶜ, splitDensity B t h x) = ∫ x in S, phase B t h x := by
    rw [compl_compl]
    exact setIntegral_congr_fun hS hcomp
  have hTube : (∫ x in Sᶜ, splitDensity B t h x) = ∫ s in (0:ℝ)..B.L, ∫ y in D, A (s,y) := by
    have hSet : Sᶜ = {x | axisDist (B.curve t) x < B.R} := by
      ext x
      exact (not_le : ¬ B.R ≤ B.dist t x ↔ B.dist t x < B.R)
    rw [hSet,integral_tube_nested H.tube hR hRR.le htI]
    exact integral_Ico_eq_interval hL _
  rw [hEq,hTube,FilamentData.longForm,longFormOn_eq,add_sub_right_comm,
    ← intervalIntegral.integral_sub hAII hBII]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  have hsC : ContinuousOn (fun y ↦ L (s,y)) (closedBall 0 B.R) :=
    (longDensity_continuousOn H ha hV hh.1).comp (continuous_const.prodMk continuous_id).continuousOn
      (show MapsTo (Prod.mk s : ℝ² → ℝ × ℝ²) _ _ from fun _ hy ↦
        ⟨mem_univ _,mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hy).trans_lt hRR)⟩)
  exact (integral_sub (((hA.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
    (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)
    ((hsC.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)).symm

end GPFilament.Regional

end
