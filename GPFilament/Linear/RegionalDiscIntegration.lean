/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.RegionalTubeDensity
public import GPFilament.Linear.RegionalDiscCoreGradient
public import GPFilament.Linear.RegionalDiscForm
public import GPFilament.Linear.RegionalDiscPotential

/-! # Integrating the reference density and the error weights -/

@[expose] public noncomputable section

open MeasureTheory Set Metric Function Filter InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Matrix

namespace GPFilament.Regional

open DiscCoercivity DiscPhase

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {w : ℝ → ℝ} {K : ℝ} {B : FilamentData} {t : ℝ}

theorem slice_closed_integrable {L R : ℝ} {f : (ℝ × ℝ²) → ℝ} {s : ℝ}
    (hs : s ∈ Icc 0 L) (hf : ContinuousOn f (Icc 0 L ×ˢ closedBall 0 R)) :
    IntegrableOn (fun y ↦ f (s,y)) (ball 0 R) := by
  have hc : ContinuousOn (fun y ↦ f (s,y)) (closedBall 0 R) :=
    hf.comp (continuous_const.prodMk continuous_id).continuousOn
      (show MapsTo (Prod.mk s : ℝ² → ℝ × ℝ²) _ _ from fun _ hy ↦ ⟨hs,hy⟩)
  exact (hc.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall

theorem intervalIntegrable_closed_discs {L R : ℝ} {f : (ℝ × ℝ²) → ℝ} (hL : 0 ≤ L)
    (hf : ContinuousOn f (Icc 0 L ×ˢ closedBall 0 R)) :
    IntervalIntegrable (fun s ↦ ∫ y in ball 0 R, f (s,y)) volume 0 L := by
  have hc : IntegrableOn f (Icc 0 L ×ˢ closedBall 0 R) :=
    hf.integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall _ _))
  apply intervalIntegrable_nested measurableSet_ball
  rw [uIoc_of_le hL]
  exact hc.mono_set (prod_mono Ioc_subset_Icc_self ball_subset_closedBall)

theorem integral_closedBall_eq_ball {R : ℝ} (hR : 0 < R) (f : ℝ² → ℝ) :
    (∫ y in closedBall 0 R, f y) = ∫ y in ball 0 R, f y := by
  apply setIntegral_congr_set
  have h : ∀ᵐ y : ℝ² ∂volume, y ∉ sphere (0:ℝ²) R := by
    simpa [ae_iff, Metric.sphere] using Measure.addHaar_sphere_of_ne_zero (volume : Measure ℝ²) 0 hR.ne'
  filter_upwards [h] with y hy
  simp only [mem_sphere,dist_zero_right] at hy
  simp only [mem_closedBall_zero_iff,mem_ball_zero_iff]
  exact ⟨fun h ↦ lt_of_le_of_ne h hy,le_of_lt⟩

def linearDiscJet (Z : ℝ × ℝ² → ℂ) (p : ℝ × ℝ²) : ℝ² →L[ℝ] ℂ :=
  (fderiv ℝ Z p).comp (ContinuousLinearMap.inr ℝ ℝ ℝ²)

theorem linearDiscJet_eq {Z : ℝ × ℝ² → ℂ} {s : ℝ} {y : ℝ²}
    (h : DifferentiableAt ℝ Z (s,y)) :
    fderiv ℝ (fun y ↦ Z (s,y)) y = linearDiscJet Z (s,y) :=
  (h.hasFDerivAt.comp y (hasFDerivAt_prodMk_right s y)).fderiv

private def familyQuotient (w : ℝ → ℝ) (Z : ℝ × ℝ² → ℂ) (p : ℝ × ℝ²) : ℂ :=
  Z p/(Complex.I*GLSolvability.vortex w p.2)

private theorem familyQuotient_smooth {Z : ℝ × ℝ² → ℂ} (hw : IsVortexProfile w)
    (hZ : ContDiff ℝ ∞ Z) {p : ℝ × ℝ²} (hp : p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (familyQuotient w Z) p :=
  PhaseForm.smooth_divAt hZ.contDiffAt
    (contDiffAt_const.mul (hw.toGL.contDiff_vortex.comp contDiff_snd).contDiffAt)
    (mul_ne_zero Complex.I_ne_zero (hw.toGL.vortex_ne_zero hp))

theorem reference_integral_eq (H : IsStaticBackground w K B t) (hw : IsVortexProfile w)
    {z : ℝ² → ℂ} (hz : ContDiff ℝ 1 z) :
    ∫ y in ball 0 B.R, referenceDensity B w z y = discForm w B.R z := by
  let a := discCut B
  have hca := discCut_smooth H
  have hr := (scales H).2.2.1
  have hqR : 2*B.r₁ < B.R := by linarith [(scales H).2.2.2.2.2]
  let A (y : ℝ²) := (1-a ‖y‖)*planarFormDensity w z y
  let P (y : ℝ²) := a ‖y‖*planarPhaseDensity w (planarQuotient w z) y
  let F (y : ℝ²) := deriv a ‖y‖*(logDeriv w ‖y‖*‖z y‖^2)
  have hc : Continuous (fun y : ℝ² ↦ a ‖y‖) := hca.continuous.comp continuous_norm
  have hA : Continuous A := (continuous_const.sub hc).mul (densities_continuous hw hz).1
  have hP : Continuous P := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y = 0
    · apply (show ContinuousAt (fun _ : ℝ² ↦ (0:ℝ)) y from continuousAt_const).congr_of_eventuallyEq
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds (show ‖y‖ < B.r₁ by simpa [hy] using hr)]
        with x hx
      simp only [P,a,discCut_zero H hx.le,zero_mul]
    · exact hc.continuousAt.mul (phaseDensity_continuousAt hw hz hy)
  have hF : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y = 0
    · apply (show ContinuousAt (fun _ : ℝ² ↦ (0:ℝ)) y from continuousAt_const).congr_of_eventuallyEq
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds (show ‖y‖ < B.r₁ by simpa [hy] using hr)]
        with x hx
      simp only [F,a,deriv_discCut_zero H hx,zero_mul]
    · have hL := (hw.toGL.contDiffOn_logDeriv.contDiffAt
        (Ioi_mem_nhds (norm_pos_iff.mpr hy))).continuousAt.comp continuous_norm.continuousAt
      exact ((hca.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).continuous_deriv_one.comp
        continuous_norm).continuousAt.mul (hL.mul (hz.continuous.norm.pow 2).continuousAt)
  have h₁ := continuous_integrable_ball hA B.R
  have h₂ := continuous_integrable_ball hP B.R
  have h₃ := continuous_integrable_ball hF B.R
  calc
    _ = ∫ y in ball (0:ℝ²) B.R, (A y+P y)-F y := by
      exact setIntegral_congr_fun measurableSet_ball fun y _ ↦ by
        simp only [referenceDensity,A,P,F,a,referenceFlux,discCut_eq (norm_nonneg y),deriv_discCut_eq H (norm_nonneg y)]
    _ = _ := by
      have he : (∫ y in ball (0:ℝ²) B.R, A y+P y-F y) =
          (∫ y in ball (0:ℝ²) B.R, A y+P y) - ∫ y in ball (0:ℝ²) B.R, F y :=
        integral_sub (h₁.add h₂) h₃
      rw [he,integral_add h₁ h₂]
      exact (discForm_phase hw hr (by linarith : B.r₁ < 2*B.r₁) hqR hca
        (fun _ hx ↦ discCut_zero H hx) (fun _ hx ↦ discCut_one H hx) isOpen_univ (subset_univ _) hz.contDiffOn).symm

theorem slice_reference_agree {R : ℝ} {z Z : ℝ² → ℂ} (he : EqOn Z z (closedBall 0 R)) :
    EqOn (referenceDensity B w Z) (referenceDensity B w z) (ball 0 R) := by
  intro y hy
  have hl := (he.mono ball_subset_closedBall).eventuallyEq_of_mem (isOpen_ball.mem_nhds hy)
  have hq : planarQuotient w Z =ᶠ[𝓝 y] planarQuotient w z := by
    filter_upwards [hl] with u hu
    simp only [planarQuotient,hu]
  simp only [referenceDensity,planarFormDensity,planarGradSq,planarPhaseDensity,referenceFlux,
    hl.fderiv_eq,hl.eq_of_nhds,hq.fderiv_eq,hq.eq_of_nhds]

theorem reference_slice_integrable (hw : IsVortexProfile w) (H : IsStaticBackground w K B t)
    {z : ℝ² → ℂ} (hz : ContDiff ℝ 1 z) : IntegrableOn (referenceDensity B w z) (ball 0 B.R) := by
  have hC : Continuous (referenceDensity B w z) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have ha := ((cut_norm_smooth B).continuous.continuousAt (x := y))
    have hF := ((densities_continuous hw hz).1).continuousAt (x := y)
    by_cases hy : y = 0
    · apply hF.congr_of_eventuallyEq
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
        (show ‖y‖ < B.r₁ by simpa [hy] using (scales H).2.2.1)] with q hq
      simp only [referenceDensity,referenceFlux,cut_zero H (norm_nonneg _) hq.le,← deriv_discCut_eq H (norm_nonneg q),
        deriv_discCut_zero H hq,sub_zero,one_mul,zero_mul,add_zero]
    · have hL := (hw.toGL.contDiffOn_logDeriv.contDiffAt (Ioi_mem_nhds
        (norm_pos_iff.mpr hy))).continuousAt.comp continuous_norm.continuousAt
      have hA : Continuous (fun q : ℝ² ↦ deriv B.cut ‖q‖) := ((cut_smooth B).of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).continuous_deriv_one.comp continuous_norm
      exact (((continuousAt_const.sub ha).mul hF).add (ha.mul (phaseDensity_continuousAt hw hz hy))).sub
        (hA.continuousAt.mul (hL.mul (hz.continuous.norm.pow 2).continuousAt))
  exact continuous_integrable_ball hC _

theorem reference_family_integrable (H : IsStaticBackground w K B t) (hw : IsVortexProfile w)
    (he : B.ε^(3/4:ℝ) ≤ 1/2) {h : ℝ³ → ℂ} (hh : ContDiff ℝ ∞ h) :
    (∀ s, IntegrableOn (referenceDensity B w (B.reduced t w h s)) (ball 0 B.R)) ∧
      (∀ s, ∫ y in ball 0 B.R, referenceDensity B w (B.reduced t w h s) y =
        discForm w B.R (B.reduced t w h s)) ∧
      IntervalIntegrable (fun s ↦ ∫ y in ball 0 B.R, referenceDensity B w (B.reduced t w h s) y) volume 0 B.L := by
  have hR := (scales H).2.2.2.1
  obtain ⟨Z,hZ,hZZ⟩ := extend_reduced H hw he hh
  have hz (s : ℝ) : ContDiff ℝ 1 (fun y : ℝ² ↦ Z (s,y)) :=
    (hZ.comp (show ContDiff ℝ ∞ (fun y : ℝ² ↦ (s,y)) by fun_prop)).of_le (by simp)
  have hEq (s : ℝ) : (∫ y in ball 0 B.R, referenceDensity B w (B.reduced t w h s) y) =
      discForm w B.R (B.reduced t w h s) :=
    (setIntegral_congr_fun measurableSet_ball (slice_reference_agree (hZZ s)).symm).trans
      ((reference_integral_eq H hw (hz s)).trans (forms_agree (χ := fun _ ↦ 0) hR (hZZ s)).1)
  have heq (s : ℝ) : (∫ y in ball 0 B.R, referenceDensity B w (B.reduced t w h s) y) =
      discForm w B.R (fun y ↦ Z (s,y)) :=
    (hEq s).trans (forms_agree (χ := fun _ ↦ 0) hR (hZZ s)).1.symm
  exact ⟨fun s ↦ (reference_slice_integrable hw H (hz s)).congr_fun
    (slice_reference_agree (hZZ s)) measurableSet_ball,hEq,
    by simp_rw [heq]; exact (continuous_discForm hw hZ B.R).intervalIntegrable _ _⟩

theorem error_discs_integrable {L : ℝ} (hL : 0 ≤ L) {E : Set ℝ²}
    (_hE : MeasurableSet E) (hcomp : IsCompact E) {f : (ℝ × ℝ²) → ℝ}
    (hf : ContinuousOn f (Icc 0 L ×ˢ E)) {A : Set ℝ²} (hA : MeasurableSet A) (hsub : A ⊆ E) :
    (∀ s ∈ Icc 0 L, IntegrableOn (fun y ↦ f (s,y)) A) ∧
      IntervalIntegrable (fun s ↦ ∫ y in A, f (s,y)) volume 0 L := by
  constructor
  · intro s hs
    have hc : ContinuousOn (fun y ↦ f (s,y)) E :=
      hf.comp (continuous_const.prodMk continuous_id).continuousOn
        (show MapsTo (Prod.mk s : ℝ² → ℝ × ℝ²) E (Icc 0 L ×ˢ E) from fun _ hy ↦ ⟨hs,hy⟩)
    exact (hc.integrableOn_compact hcomp).mono_set hsub
  · apply intervalIntegrable_nested hA
    rw [uIoc_of_le hL]
    exact (hf.integrableOn_compact (isCompact_Icc.prod hcomp)).mono_set (prod_mono Ioc_subset_Icc_self hsub)

theorem indicator_disc_integral {A S : Set ℝ²} (hA : MeasurableSet A) (_hS : MeasurableSet S) {f : ℝ² → ℝ} :
    (∫ y in S, A.indicator f y) = ∫ y in S ∩ A, f y := by
  rw [integral_indicator hA,Measure.restrict_restrict hA]
  rw [inter_comm A S]

theorem error_weights_integrable (hw : IsVortexProfile w) (H : IsStaticBackground w K B t)
    (he : B.ε^(3/4:ℝ) ≤ 1/2) {h : ℝ³ → ℂ} (hh : ContDiff ℝ ∞ h) :
    let S := ball (0:ℝ²) B.R
    let z := B.reduced t w h
    (∀ s ∈ Icc 0 B.L,
      IntegrableOn (coreErrorDensity B (z s)) S ∧ IntegrableOn (phaseErrorDensity w (z s)) S ∧
        IntegrableOn (defectPotentialDensity w (z s)) S) ∧
    IntervalIntegrable (fun s ↦ ∫ y in S, coreErrorDensity B (z s) y) volume 0 B.L ∧
    IntervalIntegrable (fun s ↦ ∫ y in S, phaseErrorDensity w (z s) y) volume 0 B.L ∧
    IntervalIntegrable (fun s ↦ ∫ y in S, defectPotentialDensity w (z s) y) volume 0 B.L := by
  let S := ball (0:ℝ²) B.R
  let z := B.reduced t w h
  let E := closedBall (0:ℝ²) B.R
  let U := S \ ball 0 1
  let T := closedBall (0:ℝ²) (2*B.r₁)
  have hL := H.scales.1.le
  have hR := (scales H).2.2.2.1
  have hS : MeasurableSet S := measurableSet_ball
  have hT : MeasurableSet T := measurableSet_closedBall
  have hU : MeasurableSet U := hS.diff measurableSet_ball
  obtain ⟨Z,hZ,hZZ⟩ := extend_reduced H hw he hh
  let Q := familyQuotient w Z
  let g (p : ℝ × ℝ²) := (1-B.cut ‖p.2‖) *
    ∑ j : Fin 2, ‖linearDiscJet Z p (EuclideanSpace.single j 1)‖^2
  let m (p : ℝ × ℝ²) := ‖Z p‖^2
  let f (p : ℝ × ℝ²) := (∑ j : Fin 2, ‖linearDiscJet Q p (EuclideanSpace.single j 1)‖^2)+(Q p).im^2
  let v (p : ℝ × ℝ²) := ‖Q p‖^2/‖p.2‖
  have hg : Continuous g := ((continuous_const.sub ((cut_smooth B).continuous.comp continuous_snd.norm)).mul
    (continuous_finsetSum _ (fun j _ ↦ (((hZ.continuous_fderiv (by simp)).clm_comp_const _).clm_apply continuous_const).norm.pow 2)))
  have hm : Continuous m := hZ.continuous.norm.pow 2
  let W := Icc 0 B.L ×ˢ (E \ ball 0 1)
  have hQ (p : ℝ × ℝ²) (hp : p ∈ W) : ContDiffAt ℝ ∞ Q p :=
    familyQuotient_smooth hw hZ (fun h ↦ hp.2.2 (by simp [h]))
  have hCQ : ContinuousOn Q W := fun p hp ↦ (hQ p hp).continuousAt.continuousWithinAt
  have hD : ContinuousOn (linearDiscJet Q) W := by
    have hc : ContinuousOn (fderiv ℝ Q) W := fun p hp ↦
      (((hQ p hp).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt)
    have hcomp : Continuous (fun l : (ℝ × ℝ²) →L[ℝ] ℂ ↦ l.comp (ContinuousLinearMap.inr ℝ ℝ ℝ²)) :=
      continuous_id.clm_comp_const _
    exact hcomp.comp_continuousOn hc
  have hf : ContinuousOn f W :=
    (continuousOn_finsetSum _ (fun j _ ↦ (hD.clm_apply continuousOn_const).norm.pow 2)).add
      ((Complex.imCLM.continuous.comp_continuousOn hCQ).pow 2)
  have hv : ContinuousOn v W := (hCQ.norm.pow 2).div continuous_snd.norm.continuousOn
    (fun p hp ↦ norm_ne_zero_iff.mpr (fun hn ↦ hp.2.2 (by simp [hn])))
  have hsub : U ⊆ E \ ball 0 1 := sdiff_subset_sdiff_left ball_subset_closedBall
  have hcom : IsCompact (E \ ball 0 1) := (isCompact_closedBall _ _).diff isOpen_ball
  obtain ⟨hg₁,hg₂⟩ := error_discs_integrable hL measurableSet_closedBall
    (isCompact_closedBall _ _) hg.continuousOn hS ball_subset_closedBall
  obtain ⟨hm₁,hm₂⟩ := error_discs_integrable hL measurableSet_closedBall
    (isCompact_closedBall _ _) hm.continuousOn (hS.inter hT) (inter_subset_left.trans ball_subset_closedBall)
  obtain ⟨hf₁,hf₂⟩ := error_discs_integrable hL
    (measurableSet_closedBall.diff measurableSet_ball) hcom hf hU hsub
  obtain ⟨hv₁,hv₂⟩ := error_discs_integrable hL
    (measurableSet_closedBall.diff measurableSet_ball) hcom hv hU hsub
  have hloc (s : ℝ) (y : ℝ²) (hy : y ∈ S) : (fun y ↦ Z (s,y)) =ᶠ[𝓝 y] z s :=
    ((hZZ s).mono ball_subset_closedBall).eventuallyEq_of_mem (isOpen_ball.mem_nhds hy)
  have hlocQ (s : ℝ) (y : ℝ²) (hy : y ∈ S) : (fun y ↦ Q (s,y)) =ᶠ[𝓝 y] planarQuotient w (z s) := by
    filter_upwards [hloc s y hy] with q hq
    dsimp only [Q,familyQuotient,planarQuotient]
    rw [hq]
  have hg_eq (s : ℝ) : EqOn (fun y ↦ g (s,y)) (fun y ↦ (1-B.cut ‖y‖)*planarGradSq (z s) y) S := by
    intro y hy
    simp only [g,planarGradSq,← linearDiscJet_eq (hZ.differentiable (by simp) (s,y)),(hloc s y hy).fderiv_eq]
  have hm_eq (s : ℝ) : EqOn (fun y ↦ m (s,y)) (fun y ↦ ‖z s y‖^2) (S ∩ T) := fun y hy ↦ by
    simp only [m,(hloc s y hy.1).eq_of_nhds]
  have hf_eq (s : ℝ) : EqOn (fun y ↦ f (s,y))
      (fun y ↦ planarGradSq (planarQuotient w (z s)) y + (planarQuotient w (z s) y).im^2) U := by
    intro y hy
    have hn : y ≠ 0 := fun hh ↦ hy.2 (by simp [hh])
    have hfd : DifferentiableAt ℝ Q (s,y) :=
      (familyQuotient_smooth hw hZ (p := (s,y)) hn).differentiableAt (by simp)
    simp only [f,planarGradSq,← linearDiscJet_eq hfd,(hlocQ s y hy.1).fderiv_eq,(hlocQ s y hy.1).eq_of_nhds]
  have hv_eq (s : ℝ) : EqOn (fun y ↦ v (s,y)) (fun y ↦ ‖planarQuotient w (z s) y‖^2/‖y‖) U :=
    fun y hy ↦ by simp only [v,(hlocQ s y hy.1).eq_of_nhds]
  have hUS : S ∩ (ball (0:ℝ²) 1)ᶜ = U := rfl
  have hmi (s : ℝ) (hs : s ∈ Icc 0 B.L) :
      IntegrableOn (T.indicator (fun y ↦ ‖z s y‖^2)) S := by
    rw [integrableOn_indicator_iff hT.nullMeasurableSet,inter_comm T S]
    exact (hm₁ s hs).congr_fun (hm_eq s) (hS.inter hT)
  have hfi (s : ℝ) (hs : s ∈ Icc 0 B.L) : IntegrableOn (phaseErrorDensity w (z s)) S := by
    unfold phaseErrorDensity
    rw [integrableOn_indicator_iff measurableSet_ball.compl.nullMeasurableSet,inter_comm _ S,hUS]
    exact (hf₁ s hs).congr_fun (hf_eq s) hU
  have hvi (s : ℝ) (hs : s ∈ Icc 0 B.L) : IntegrableOn (defectPotentialDensity w (z s)) S := by
    unfold defectPotentialDensity
    rw [integrableOn_indicator_iff measurableSet_ball.compl.nullMeasurableSet,inter_comm _ S,hUS]
    exact (hv₁ s hs).congr_fun (hv_eq s) hU
  have hg_i (s : ℝ) (hs : s ∈ Icc 0 B.L) :
      IntegrableOn (fun y ↦ (1-B.cut ‖y‖)*planarGradSq (z s) y) S :=
    (hg₁ s hs).congr_fun (hg_eq s) hS
  refine ⟨fun s hs ↦ ⟨(hg_i s hs).add (hmi s hs), hfi s hs,hvi s hs⟩,?_,?_,?_⟩
  · have H (s : ℝ) (hs : s ∈ uIoc 0 B.L) :
        (∫ y in S, coreErrorDensity B (z s) y) = (∫ y in S, g (s,y)) + ∫ y in S ∩ T, m (s,y) := by
      have hs' : s ∈ Icc 0 B.L := by rw [uIoc_of_le hL] at hs; exact Ioc_subset_Icc_self hs
      unfold coreErrorDensity
      rw [integral_add (hg_i s hs') (hmi s hs'),indicator_disc_integral hT hS]
      exact congrArg₂ (·+·) (setIntegral_congr_fun hS (hg_eq s)).symm
        (setIntegral_congr_fun (hS.inter hT) (hm_eq s)).symm
    exact (hg₂.add hm₂).congr (fun s hs ↦ (H s hs).symm)
  · have H (s : ℝ) : (∫ y in S, phaseErrorDensity w (z s) y) = ∫ y in U, f (s,y) := by
      unfold phaseErrorDensity
      rw [indicator_disc_integral measurableSet_ball.compl hS,hUS]
      exact (setIntegral_congr_fun hU (hf_eq s)).symm
    rw [funext H]
    exact hf₂
  · have H (s : ℝ) : (∫ y in S, defectPotentialDensity w (z s) y) = ∫ y in U, v (s,y) := by
      unfold defectPotentialDensity
      rw [indicator_disc_integral measurableSet_ball.compl hS,hUS]
      exact (setIntegral_congr_fun hU (hv_eq s)).symm
    rw [funext H]
    exact hv₂

end GPFilament.Regional

end
