/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.RegionalGeometry
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! # Integrability of the normal-disc quantities along the filament -/

@[expose] public noncomputable section

open MeasureTheory Set Function Metric Filter
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.Regional

open Exterior DiscCoercivity

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {w : ℝ → ℝ} {K : ℝ} {B : FilamentData} {t : ℝ}

theorem extend_reduced (H : IsStaticBackground w K B t) (hw : IsVortexProfile w)
    (hε : B.ε ^ (3/4:ℝ) ≤ 1/2) {h : ℝ³ → ℂ} (hh : ContDiff ℝ ∞ h) :
    ∃ Z : ℝ × ℝ² → ℂ, ContDiff ℝ ∞ Z ∧ ∀ s, EqOn (fun y ↦ Z (s,y)) (B.reduced t w h s) (closedBall 0 B.R) := by
  have hR := (scales H).2.2.2.1
  let χ : ContDiffBump (0 : ℝ²) := ⟨B.R,(3/2)*B.R,hR,by linarith⟩
  let Z (p : ℝ × ℝ²) := χ p.2 • B.reduced t w h p.1 p.2
  have hs := reduced_smooth H hw hε hh
  have hU : IsOpen (U B) := isOpen_univ.prod isOpen_ball
  refine ⟨Z,contDiff_iff_contDiffAt.mpr (fun p ↦ ?_),?_⟩
  · by_cases hp : p ∈ U B
    · exact (χ.contDiff.comp contDiff_snd).contDiffAt.smul (hs.contDiffAt (hU.mem_nhds hp))
    · have hnot : p.2 ∉ tsupport χ := by
        intro hp'
        apply hp
        refine ⟨mem_univ _,mem_ball_zero_iff.mpr ?_⟩
        rw [χ.tsupport_eq] at hp'
        have hh := mem_closedBall_zero_iff.mp hp'
        change ‖p.2‖ ≤ (3/2)*B.R at hh
        rw [(scales H).2.2.2.2.1]
        linarith
      apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [continuous_snd.continuousAt.eventually ((isClosed_tsupport χ).isOpen_compl.mem_nhds hnot)]
        with q hq
      have hzero : χ q.2 = 0 := notMem_support.mp (fun hq' ↦ hq (subset_closure hq'))
      simp [Z,hzero]
  · intro s y hy
    simp [Z,χ.one_of_mem_closedBall hy]

private def jointMean (Z : ℝ × ℝ² → ℂ) (p : ℝ × ℝ) : ℝ :=
  meanPhase (slice (fun y ↦ Z (p.1,y))) p.2

private theorem jointMean_smooth {Z : ℝ × ℝ² → ℂ} (hZ : ContDiff ℝ ∞ Z) :
    ContDiff ℝ ∞ (jointMean Z) := by
  have hg (n : ℕ∞ω) : ContDiff ℝ n DiscCoercivity.gauge := by
    unfold DiscCoercivity.gauge GLSolvability.frequency
    have hexp₀ : ContDiff ℂ n Complex.exp := Complex.contDiff_exp
    have hexp : ContDiff ℝ n Complex.exp := hexp₀.restrict_scalars ℝ
    have H₀ : ContDiff ℝ n (fun t : ℝ ↦ ((-1 : ℤ) : ℂ) * (t : ℂ) * Complex.I) :=
      (contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const
    exact contDiff_const.mul (hexp.comp H₀)
  have hp : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ EuclideanSpace.polar q.1.2 q.2) :=
    contDiff_polarMap.comp (contDiff_fst.snd.prodMk contDiff_snd)
  have hc : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦
      DiscCoercivity.gauge q.2 * Z (q.1.1,EuclideanSpace.polar q.1.2 q.2)) :=
    ((hg ∞).comp contDiff_snd).mul (hZ.comp (contDiff_fst.fst.prodMk hp))
  have hI := hc.parametric_intervalIntegral (μ := volume) (a := -Real.pi) (b := Real.pi)
  have hC := Complex.reCLM.contDiff.comp (hI.const_smul ((2 * Real.pi)⁻¹ : ℝ))
  convert hC using 1
  funext p
  simp [jointMean,meanPhase,radialCoeff,coeff_eq,DiscCoercivity.average,slice]

private def jointZero (w : ℝ → ℝ) (Z : ℝ × ℝ² → ℂ) (p : ℝ × ℝ) : ℝ :=
  zeroPhase w (fun y ↦ Z (p.1,y)) p.2

private theorem jointZero_smooth (hw : IsVortexProfile w) {Z : ℝ × ℝ² → ℂ} (hZ : ContDiff ℝ ∞ Z) :
    ContDiffOn ℝ ∞ (jointZero w Z) {p | 0 < p.2} := by
  have hwc : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ w p.2) {p | 0 < p.2} :=
    hw.contDiffOn_infty.comp contDiff_snd.contDiffOn
      (show MapsTo (Prod.snd : ℝ × ℝ → ℝ) {p | 0 < p.2} (Ioi 0) from fun _ hp ↦ hp)
  refine ((jointMean_smooth hZ).contDiffOn.div hwc (fun _ hp ↦ (hw.pos hp).ne')).congr ?_
  intro p hp
  exact zeroPhase_eq hw (hZ.continuous.comp (continuous_const.prodMk continuous_id)) hp

private def jointWithout (w : ℝ → ℝ) (Z : ℝ × ℝ² → ℂ) (p : ℝ × ℝ²) : ℂ :=
  withoutZeroPhase w (fun y ↦ Z (p.1,y)) p.2

private theorem jointWithout_smooth (hw : IsVortexProfile w) {Z : ℝ × ℝ² → ℂ} (hZ : ContDiff ℝ ∞ Z) :
    ContDiffOn ℝ ∞ (jointWithout w Z) {p | p.2 ≠ 0} := by
  have hn : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ² ↦ ‖p.2‖) {p | p.2 ≠ 0} := by
    intro p hp
    exact ((contDiffAt_norm ℝ hp).comp p contDiff_snd.contDiffAt).contDiffWithinAt
  have ha := (jointZero_smooth hw hZ).comp (contDiff_fst.contDiffOn.prodMk hn)
    (fun p hp ↦ norm_pos_iff.mpr hp)
  have hp : ContDiff ℝ ∞ (phaseField w) := contDiff_const.mul hw.toGL.contDiff_vortex
  exact hZ.contDiffOn.sub (ha.smul ((hp.comp contDiff_snd).contDiffOn))

private theorem measurable_discPart (hw : IsVortexProfile w) {Z : ℝ × ℝ² → ℂ} (hZ : ContDiff ℝ ∞ Z)
    {R : ℝ} (hR : 0 ≤ R) : Measurable (fun s ↦ splitEnergy w R (fun y ↦ Z (s,y))) := by
  classical
  let S : Set (ℝ × ℝ) := {p | 0 < p.2}
  let T : Set (ℝ × ℝ²) := {p | p.2 ≠ 0}
  have hS : IsOpen S := isOpen_lt continuous_const continuous_snd
  have hT : IsOpen T := isOpen_ne_fun continuous_snd continuous_const
  have hz := jointZero_smooth hw hZ
  let dr (q : ℝ × ℝ) := (fderiv ℝ (jointZero w Z) q) (0,1)
  have hdr : ContinuousOn dr S := ((hz.fderiv_of_isOpen hS (by simp : (0:ℕ∞ω)+1 ≤ ∞)).continuousOn)
    |>.clm_apply continuousOn_const
  have he (q : ℝ × ℝ) (hq : q ∈ S) : dr q = deriv (zeroPhase w (fun y ↦ Z (q.1,y))) q.2 := by
    have hd := (hz.contDiffAt (hS.mem_nhds hq)).differentiableAt (by simp)
    have hd' := (hd.hasFDerivAt.comp_hasDerivAt q.2 ((hasDerivAt_const q.2 q.1).prodMk
      (hasDerivAt_id' q.2))).deriv
    exact hd'.symm
  let E (q : ℝ × ℝ) := (w q.2 * dr q)^2*q.2
  have hE : ContinuousOn E S :=
    (((hw.continuousOn.comp continuous_snd.continuousOn (fun _ hp ↦ le_of_lt hp)).mul hdr).pow 2).mul
      continuous_snd.continuousOn
  have hEm : Measurable (S.indicator E) :=
    hE.measurable_piecewise continuous_const.continuousOn hS.measurableSet
  have hEr : Measurable (fun s ↦ ∫ r in Ioc 0 R, S.indicator E (s,r)) :=
    (hEm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 R))).measurable
  have hEq : (fun s ↦ ∫ r in (0:ℝ)..R, (w r * deriv (zeroPhase w (fun y ↦ Z (s,y))) r)^2*r) =
      fun s ↦ ∫ r in Ioc 0 R, S.indicator E (s,r) := by
    funext s
    rw [intervalIntegral.integral_of_le hR]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    have h : (s,r) ∈ S := hr.1
    rw [indicator_of_mem h]
    simp only [E,he _ h]
  let g := jointWithout w Z
  have hg := jointWithout_smooth hw hZ
  let dg (q : ℝ × ℝ²) := (fderiv ℝ g q).comp (ContinuousLinearMap.inr ℝ ℝ ℝ²)
  have hdg : ContinuousOn dg T :=
    (continuous_id.clm_comp_const (ContinuousLinearMap.inr ℝ ℝ ℝ²)).comp_continuousOn
      ((hg.fderiv_of_isOpen hT (by simp : (0:ℕ∞ω)+1 ≤ ∞)).continuousOn)
  let F (q : ℝ × ℝ²) := (∑ j : Fin 2, ‖dg q (EuclideanSpace.single j 1)‖^2)
      + ‖g q‖^2/(1+‖q.2‖^2) + ⟪GLSolvability.vortex w q.2,g q⟫_ℝ^2
  have hF : ContinuousOn F T := by
    refine ((continuousOn_finsetSum _ (fun j _ ↦ (hdg.clm_apply continuousOn_const).norm.pow 2)).add
        ((hg.continuousOn.norm.pow 2).div (continuousOn_const.add (continuous_snd.norm.pow 2).continuousOn)
          (fun p _ ↦ ne_of_gt (show 0 < 1+‖p.2‖^2 by positivity)))).add ?_
    exact ((hw.toGL.contDiff_vortex.continuous.comp continuous_snd).continuousOn.inner hg.continuousOn).pow 2
  have hFm : Measurable (T.indicator F) := by
    rw [← Set.piecewise_eq_indicator]
    exact hF.measurable_piecewise (g := 0) continuousOn_const hT.measurableSet
  have hFi : Measurable (fun s ↦ ∫ y in ball (0:ℝ²) R, T.indicator F (s,y)) :=
    (hFm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (ball 0 R))).measurable
  have hEq' : (fun s ↦ ∫ y in ball (0:ℝ²) R, planarEnergyDensity w
        (withoutZeroPhase w (fun y ↦ Z (s,y))) y) =
      fun s ↦ ∫ y in ball (0:ℝ²) R, T.indicator F (s,y) := by
    funext s
    apply integral_congr_ae
    have hn : ∀ᵐ y : ℝ² ∂volume, y ≠ 0 := by
      simp only [ae_iff,not_not,show {a : ℝ² | a = 0} = {0} from rfl,measure_singleton]
    filter_upwards [ae_restrict_of_ae hn] with y hy
    have h : (s,y) ∈ T := hy
    have hd := ((hg.contDiffAt (hT.mem_nhds h)).differentiableAt (by simp)).hasFDerivAt
      |>.comp y (hasFDerivAt_prodMk_right s y)
    rw [indicator_of_mem h]
    change _ = (∑ j : Fin 2, ‖dg (s,y) (EuclideanSpace.single j 1)‖^2) + _ + _
    have he : fderiv ℝ (withoutZeroPhase w (fun z ↦ Z (s,z))) y = dg (s,y) := hd.fderiv
    simp only [planarEnergyDensity,planarGradSq,he,g,jointWithout,vortex_eq]
  unfold splitEnergy
  exact (hEq ▸ hEr).add (hEq' ▸ hFi)

theorem continuous_ballIntegral {f : ℝ × ℝ² → ℝ} (hf : Continuous f) (R : ℝ) :
    Continuous (fun s ↦ ∫ y in ball (0 : ℝ²) R, f (s,y)) := by
  have he : ∀ s, (∫ y in ball (0 : ℝ²) R, f (s,y)) =
      ∫ y in closedBall (0 : ℝ²) R, f (s,y) := by
    intro s
    by_cases hR : 0 ≤ R
    · apply setIntegral_congr_set
      have hzero : volume (sphere (0 : ℝ²) R) = 0 := by
        rcases eq_or_lt_of_le hR with rfl | hr
        · simp
        · exact Measure.addHaar_sphere_of_ne_zero volume _ hr.ne'
      have hn : ∀ᵐ y : ℝ² ∂volume, y ∉ sphere (0 : ℝ²) R := by
        simpa [ae_iff, Metric.sphere] using hzero
      filter_upwards [hn] with y hy
      simp only [mem_sphere,mem_ball,mem_closedBall] at hy ⊢
      exact lt_iff_le_and_ne.trans (and_iff_left hy)
    · simp [ball_eq_empty.mpr (le_of_not_ge hR),closedBall_eq_empty.mpr (lt_of_not_ge hR)]
  simp_rw [he]
  exact continuous_parametric_integral_of_continuous (f := fun s y ↦ f (s,y)) hf (isCompact_closedBall _ _)

theorem continuous_discForm (hw : IsVortexProfile w) {Z : ℝ × ℝ² → ℂ} (hZ : ContDiff ℝ ∞ Z) (R : ℝ) :
    Continuous (fun s ↦ discForm w R (fun y ↦ Z (s,y))) := by
  let d (q : ℝ × ℝ²) := (fderiv ℝ Z q).comp (ContinuousLinearMap.inr ℝ ℝ ℝ²)
  have hd : Continuous d := (hZ.continuous_fderiv (by simp)).clm_comp_const _
  have hwc : Continuous (fun p : ℝ × ℝ² ↦ w ‖p.2‖) :=
    hw.continuousOn.comp_continuous continuous_snd.norm (fun _ ↦ norm_nonneg _)
  have hW : Continuous (fun p : ℝ × ℝ² ↦ GLSolvability.vortex w p.2) :=
    hw.toGL.contDiff_vortex.continuous.comp continuous_snd
  let g (p : ℝ × ℝ²) := (∑ j : Fin 2, ‖d p (EuclideanSpace.single j 1)‖^2)
    - (1 - w ‖p.2‖^2)*‖Z p‖^2 + 2*⟪GLSolvability.vortex w p.2,Z p⟫_ℝ^2
  have hg : Continuous g := ((continuous_finsetSum _ (fun j _ ↦ (hd.clm_apply continuous_const).norm.pow 2)).sub
    ((continuous_const.sub (hwc.pow 2)).mul (hZ.continuous.norm.pow 2))).add
      ((hW.inner hZ.continuous).pow 2 |>.const_mul 2)
  have he (s : ℝ) (y : ℝ²) : planarFormDensity w (fun z ↦ Z (s,z)) y = g (s,y) := by
    have hder : fderiv ℝ (fun z ↦ Z (s,z)) y = d (s,y) :=
      ((hZ.differentiable (by simp) (s,y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right s y)).fderiv
    simp only [g,planarFormDensity,planarGradSq,hder,vortex_eq]
  have hc : Continuous (fun q : ℝ × ℝ ↦ ‖Z (q.1,EuclideanSpace.polar R q.2)‖^2) :=
    (hZ.continuous.comp (continuous_fst.prodMk
      (EuclideanSpace.continuous_polar.comp (continuous_const.prodMk continuous_snd)))).norm.pow 2
  unfold discForm
  simp_rw [he]
  exact (continuous_ballIntegral hg R).sub
    (((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hc 0 (2*Real.pi)).const_mul R).const_mul _)

theorem continuous_coreMoment (hw : IsVortexProfile w) {χ : ℝ → ℝ} (hχ : Continuous χ)
    {Z : ℝ × ℝ² → ℂ} (hZ : Continuous Z) (R : ℝ) (j : Fin 2) :
    Continuous (fun s ↦ cutoffMoment w χ R (fun y ↦ Z (s,y)) j) := by
  have hW := hw.toGL.contDiff_vortex.continuous_fderiv (by simp : (∞:ℕ∞ω) ≠ 0)
  exact continuous_ballIntegral ((hχ.comp continuous_snd.norm).mul
    ((((hW.comp continuous_snd).clm_apply continuous_const).inner hZ))) R

theorem splitEnergy_integrable (hw : IsVortexProfile w) : ∃ R₀ > 0,
    ∀ {R : ℝ}, R₀ ≤ R → ∀ {Z : ℝ × ℝ² → ℂ}, ContDiff ℝ ∞ Z → ∀ L ≥ 0,
      IntervalIntegrable (fun s ↦ splitEnergy w R (fun y ↦ Z (s,y))) volume 0 L := by
  let χ (r : ℝ) := max 0 (1-r)
  have hχ : Continuous χ := continuous_const.max (continuous_const.sub continuous_id)
  obtain ⟨κ,hκ,C,R₀,hR₀,hD⟩ := disc_coercivity hw hχ (fun _ ↦ le_max_left _ _)
    (by norm_num [χ]) (ϱ := 1) (fun r hr ↦ max_eq_left (sub_nonpos.mpr hr))
  refine ⟨R₀,hR₀,?_⟩
  intro R hR Z hZ L hL
  let a := min (2*Real.pi) κ
  have ha : 0 < a := lt_min (by positivity) hκ
  let E (s : ℝ) := splitEnergy w R (fun y ↦ Z (s,y))
  let G (s : ℝ) := a⁻¹ * (discForm w R (fun y ↦ Z (s,y)) +
    C * ∑ j, cutoffMoment w χ R (fun y ↦ Z (s,y)) j ^ 2)
  have hE := measurable_discPart hw hZ (hR₀.le.trans hR)
  have hG : Continuous G := ((continuous_discForm hw hZ R).add
    ((continuous_finsetSum _ (fun j _ ↦ (continuous_coreMoment hw hχ hZ.continuous R j).pow 2)).const_mul C)).const_mul _
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL]
  refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hL).mp (hG.intervalIntegrable 0 L)).mono'
    hE.aestronglyMeasurable (.of_forall fun s ↦ ?_)
  let z := fun y ↦ Z (s,y)
  have hz : ContDiff ℝ 1 z := (hZ.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  have hb := hD R hR isOpen_univ (subset_univ _) hz.contDiffOn
  have h₁ : 0 ≤ ∫ r in (0:ℝ)..R, (w r * deriv (zeroPhase w z) r)^2*r :=
    intervalIntegral.integral_nonneg (hR₀.le.trans hR) (fun _ hr ↦ mul_nonneg (sq_nonneg _) hr.1)
  have h₂ : 0 ≤ ∫ y in ball (0:ℝ²) R, planarEnergyDensity w (withoutZeroPhase w z) y :=
    integral_nonneg (fun _ ↦ by unfold planarEnergyDensity planarGradSq; positivity)
  rw [Real.norm_of_nonneg (DiscPhase.splitEnergy_nonneg w z (hR₀.le.trans hR))]
  change E s ≤ G s
  dsimp only [G]
  rw [mul_comm a⁻¹,← div_eq_mul_inv,le_div_iff₀ ha]
  rw [mul_comm]
  dsimp only [E,splitEnergy]
  rw [mul_add]
  exact (add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) h₁)
    (mul_le_mul_of_nonneg_right (min_le_right _ _) h₂)).trans hb

end GPFilament.Regional

end
