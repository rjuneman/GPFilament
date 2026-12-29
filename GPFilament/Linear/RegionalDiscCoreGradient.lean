/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.RegionalTransition
public import GPFilament.Linear.RegionalNormalPhase

/-! # The weighted core kinetic energy on the reference discs -/

@[expose] public noncomputable section

open MeasureTheory Set Metric Function Filter InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.Regional

open DiscCoercivity DiscPhase

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
variable {w : ℝ → ℝ} {K : ℝ} {B : FilamentData} {t : ℝ}

theorem core_weighted_gradient (hw : IsVortexProfile w) :
    ∃ C ≥ 0, ∀ {K B t}, IsStaticBackground w K B t → ∀ {z : ℝ² → ℂ}, ContDiff ℝ 1 z →
      (∫ y in ball 0 B.R, (1-B.cut ‖y‖) * planarGradSq z y) ≤
        C*(splitEnergy w B.R z + ∫ y in ball (0:ℝ²) (4*B.r₁), ‖z y‖^2) := by
  obtain ⟨Cd,hD⟩ := disc_continuity hw
  obtain ⟨Cp,hP⟩ := disc_phaseEnergy hw
  obtain ⟨Cc,hCc,hCut⟩ := cut_radial_jet_bound
  let C := max Cd 0 + 6*max Cp 0 + 1 + Cc
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro K B t H z hz
  have hR := (scales H).2.2.2.1
  have hr := (scales H).2.2.1
  have hR₁ : 1 ≤ B.R := by linarith [(scales H).2.2.2.2.2,H.scales.2.2.2.2.2.1]
  have hqR : 2*B.r₁ < B.R := by linarith [(scales H).2.2.2.2.2]
  let q := planarQuotient w z
  let a := discCut B
  let S := ball (0:ℝ²) B.R
  let T := ball (0:ℝ²) (4*B.r₁)
  let A (y : ℝ²) := (1-a ‖y‖)*planarFormDensity w z y
  let P (y : ℝ²) := a ‖y‖ * planarPhaseDensity w q y
  let F (y : ℝ²) := deriv a ‖y‖ * (logDeriv w ‖y‖ * ‖z y‖^2)
  let G (y : ℝ²) := (1-a ‖y‖) * planarGradSq z y
  let N := splitEnergy w B.R z
  let M := ∫ y in T, ‖z y‖^2
  have hN : 0 ≤ N := splitEnergy_nonneg w z hR.le
  have hM : 0 ≤ M := integral_nonneg fun _ ↦ sq_nonneg _
  have hAz := discForm_phase hw hr (by linarith : B.r₁ < 2*B.r₁) hqR (discCut_smooth H)
    (fun _ hx ↦ discCut_zero H hx) (fun _ hx ↦ discCut_one H hx) isOpen_univ (subset_univ _) hz.contDiffOn
  have hW : Continuous (fun y : ℝ² ↦ w ‖y‖) :=
    hw.continuousOn.comp_continuous continuous_norm (fun y ↦ norm_nonneg y)
  have hc : Continuous (fun y : ℝ² ↦ a ‖y‖) := (discCut_smooth H).continuous.comp continuous_norm
  have hMassI (R : ℝ) : IntegrableOn (fun y ↦ ‖z y‖^2) (ball (0:ℝ²) R) :=
    continuous_integrable_ball (hz.continuous.norm.pow 2) _
  have hGI : IntegrableOn G S := by
    refine continuous_integrable_ball ((continuous_const.sub hc).mul ?_) _
    exact continuous_finsetSum _ (fun j _ ↦ ((hz.continuous_fderiv (by simp)).clm_apply continuous_const).norm.pow 2)
  have hAI : IntegrableOn A S := continuous_integrable_ball ((continuous_const.sub hc).mul (densities_continuous hw hz).1) _
  have hP' : Continuous P := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y = 0
    · apply (show ContinuousAt (fun _ : ℝ² ↦ (0:ℝ)) y from continuousAt_const).congr_of_eventuallyEq
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds (show ‖y‖ < B.r₁ by simpa [hy] using hr)]
        with x hx
      simp only [P,a,discCut_zero H hx.le,zero_mul]
    · exact hc.continuousAt.mul (phaseDensity_continuousAt hw hz hy)
  have hF' : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y = 0
    · apply (show ContinuousAt (fun _ : ℝ² ↦ (0:ℝ)) y from continuousAt_const).congr_of_eventuallyEq
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds (show ‖y‖ < B.r₁ by simpa [hy] using hr)]
        with x hx
      simp only [F,a,deriv_discCut_zero H hx,zero_mul]
    · have hL := (hw.toGL.contDiffOn_logDeriv.contDiffAt
        (Ioi_mem_nhds (norm_pos_iff.mpr hy))).continuousAt.comp continuous_norm.continuousAt
      exact (((discCut_smooth H).of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).continuous_deriv_one.comp
        continuous_norm).continuousAt.mul (hL.mul (hz.continuous.norm.pow 2).continuousAt)
  have hGradA : (∫ y in S, G y) ≤ (∫ y in S, A y)+M := by
    have hg : (∫ y in S, G y) ≤ ∫ y in S, A y + T.indicator (fun y ↦ ‖z y‖^2) y := by
      refine setIntegral_mono_on hGI (hAI.add ((integrable_indicator_iff measurableSet_ball).mpr (hMassI _)).integrableOn)
        measurableSet_ball fun y hy ↦ ?_
      by_cases hrr : 2*B.r₁ ≤ ‖y‖
      · simp only [G,A,a,discCut_one H hrr,sub_self,zero_mul,zero_add]
        exact indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
      · have hy' : y ∈ T := mem_ball_zero_iff.mpr (by linarith [lt_of_not_ge hrr])
        rw [indicator_of_mem hy']
        have h₀ : 0 ≤ 1 - a ‖y‖ := by dsimp only [a]; rw [discCut_eq (norm_nonneg y)]; exact sub_nonneg.mpr (cut_mem B _).2
        have h₁ : 1 - a ‖y‖ ≤ 1 := by dsimp only [a]; rw [discCut_eq (norm_nonneg y)]; linarith [(cut_mem B ‖y‖).1]
        change (1-a ‖y‖)*planarGradSq z y ≤ (1-a ‖y‖)*planarFormDensity w z y + ‖z y‖^2
        unfold planarFormDensity
        have hf : (1-a ‖y‖)*(1-w ‖y‖^2) ≤ 1 := by
          calc
            _ ≤ (1-a ‖y‖)*1 := mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) h₀
            _ = 1-a ‖y‖ := mul_one _
            _ ≤ 1 := h₁
        nlinarith only [mul_le_mul_of_nonneg_right hf (sq_nonneg ‖z y‖),
          mul_nonneg h₀ (sq_nonneg ⟪GPFilament.vortex w y,z y⟫_ℝ)]
    have hi : Integrable (T.indicator (fun y ↦ ‖z y‖^2)) :=
      (integrable_indicator_iff measurableSet_ball).mpr (hMassI _)
    have hExt : (∫ y in S, T.indicator (fun y ↦ ‖z y‖^2) y) ≤ M := by
      refine (setIntegral_le_integral hi (.of_forall fun _ ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)).trans_eq ?_
      exact integral_indicator measurableSet_ball
    exact (hg.trans_eq (integral_add hAI hi.integrableOn)).trans (add_le_add le_rfl hExt)
  have hFbound : (∫ y in S, F y) ≤ Cc*M := by
    let J (y : ℝ²) := Cc * ‖z y‖^2
    have hi : Integrable (T.indicator J) := (integrable_indicator_iff measurableSet_ball).mpr ((hMassI _).const_mul Cc)
    refine (setIntegral_mono_on (continuous_integrable_ball hF' _) hi.integrableOn measurableSet_ball
      (fun y _ ↦ ?_)).trans ((setIntegral_le_integral hi (.of_forall fun _ ↦
        indicator_nonneg (fun _ _ ↦ mul_nonneg hCc (sq_nonneg _)) _)).trans_eq
          (by rw [integral_indicator measurableSet_ball]; exact integral_const_mul Cc _))
    rcases lt_or_ge ‖y‖ B.r₁ with hc₀ | hc₀
    · simp only [F,a,deriv_discCut_zero H hc₀,zero_mul]
      exact indicator_nonneg (fun _ _ ↦ mul_nonneg hCc (sq_nonneg _)) _
    rcases lt_or_ge (2*B.r₁) ‖y‖ with hc₁ | hc₁
    · simp only [F,a,deriv_discCut_one H hc₁,zero_mul]
      exact indicator_nonneg (fun _ _ ↦ mul_nonneg hCc (sq_nonneg _)) _
    have ht : y ∈ T := mem_ball_zero_iff.mpr (by linarith)
    have hy := hr.trans_le hc₀
    have hlog : |logDeriv w ‖y‖| ≤ 1 := by
      rw [logDeriv_apply,abs_of_pos (hw.toGL.logDeriv_pos hy)]
      exact (hw.toGL.logDeriv_lt_inv hy).le.trans (by
        rw [one_div]
        exact inv_le_one_of_one_le₀ (H.scales.2.2.2.2.2.1.trans hc₀))
    rw [indicator_of_mem ht]
    refine (le_abs_self (F y)).trans ?_
    unfold F J a
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg ‖z y‖),deriv_discCut_eq H (norm_nonneg _)]
    exact (mul_le_mul (hCut H (norm_nonneg y)) (mul_le_mul_of_nonneg_right hlog (sq_nonneg _))
      (by positivity) hCc).trans_eq (by ring)
  have hPbound : |∫ y in S, P y| ≤ 6*max Cp 0*N := by
    let U := S \ ball 0 1
    let E (y : ℝ²) := planarGradSq q y + (q y).im^2
    have hU : MeasurableSet U := measurableSet_ball.diff measurableSet_ball
    have hE : IntegrableOn E U := by
      have hEc : ContinuousOn E (closedBall 0 B.R \ ball 0 1) := by
        have hq (y : ℝ²) (hy : y ∈ closedBall (0:ℝ²) B.R \ ball 0 1) :
            ContDiffAt ℝ 1 q y := quotient_smoothAt hw (fun hn ↦ hy.2 (by simp [hn])) hz.contDiffAt
        have hd : ContinuousOn (fderiv ℝ q) (closedBall (0:ℝ²) B.R \ ball 0 1) :=
          fun y hy ↦ ((hq y hy).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
        exact (continuousOn_finsetSum _ (fun j _ ↦ (hd.clm_apply continuousOn_const).norm.pow 2)).add
          ((Complex.imCLM.continuous.comp_continuousOn (fun y hy ↦ (hq y hy).continuousAt.continuousWithinAt)).pow 2)
      exact (hEc.integrableOn_compact ((isCompact_closedBall _ _).diff isOpen_ball)).mono_set
        (sdiff_subset_sdiff_left ball_subset_closedBall)
    have hPi : IntegrableOn P S := continuous_integrable_ball hP' _
    have hi : Integrable (U.indicator (fun y ↦ 6*E y)) := (integrable_indicator_iff hU).mpr (hE.const_mul 6)
    have he : (∫ y in S, |P y|) ≤ 6 * ∫ y in U, E y := by
      refine (setIntegral_mono_on hPi.abs hi.integrableOn measurableSet_ball (fun y hy ↦ ?_)).trans
        ((setIntegral_le_integral hi (.of_forall fun _ ↦ indicator_nonneg (fun _ _ ↦ by
          unfold E planarGradSq; positivity) _)).trans_eq (by rw [integral_indicator hU,integral_const_mul]))
      by_cases hy₁ : 1 ≤ ‖y‖
      · have hmem : y ∈ U := ⟨hy,fun h ↦ hy₁.not_gt (mem_ball_zero_iff.mp h)⟩
        rw [indicator_of_mem hmem]
        unfold P
        rw [abs_mul,abs_of_nonneg (by dsimp only [a]; rw [discCut_eq (norm_nonneg _)]; exact (cut_mem B _).1)]
        have ha' : a ‖y‖ ≤ 1 := by dsimp only [a]; rw [discCut_eq (norm_nonneg _)]; exact (cut_mem B _).2
        refine (mul_le_of_le_one_left (abs_nonneg _) ha').trans ?_
        rw [planarPhaseDensity_normal]
        have hy₀ := zero_lt_one.trans_le hy₁
        have h := abs_normalPhase_le (hw.pos hy₀).le (hw.lt_one hy₀).le (by norm_num)
          (angularCoefficient_bound hy₁) (fun j ↦ fderiv ℝ q y (EuclideanSpace.single j 1)) (q y)
        simpa only [normalPhaseEnergy,E,planarGradSq,Fin.sum_univ_two,show (2+2*2:ℝ) = 6 by norm_num] using h
      · have hh : ‖y‖ ≤ B.r₁ := (le_of_lt (lt_of_not_ge hy₁)).trans H.scales.2.2.2.2.2.1
        simp only [P,a,discCut_zero H hh,zero_mul,abs_zero]
        exact indicator_nonneg (fun _ _ ↦ by unfold E planarGradSq; positivity) _
    have hE' := hP B.R hR₁ isOpen_univ (subset_univ _) hz.contDiffOn
    exact abs_integral_le_integral_abs.trans (he.trans (mul_le_mul_of_nonneg_left
      (hE'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hN)) (by norm_num)) |>.trans_eq (by ring))
  have hD' : |discForm w B.R z| ≤ max Cd 0 * N := (hD B.R hR₁ isOpen_univ (subset_univ _) hz.contDiffOn).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hN)
  have hD₁ := (le_abs_self (discForm w B.R z)).trans hD'
  have hP₁ := (abs_le.mp hPbound).1
  change discForm w B.R z = (∫ y in S, A y)+(∫ y in S, P y)-(∫ y in S, F y) at hAz
  have hG' : (∫ y in S, G y) ≤ (max Cd 0 + 6*max Cp 0)*N + (1+Cc)*M := by
    linarith only [hGradA,hD₁,hP₁,hAz,hFbound]
  change (∫ y in S, (1-B.cut ‖y‖)*planarGradSq z y) ≤ C*(N+M)
  refine (le_of_eq (setIntegral_congr_fun measurableSet_ball fun y _ ↦ ?_)).trans (hG'.trans ?_)
  · simp only [G,a,discCut_eq (norm_nonneg y)]
  · have h₁ : max Cd 0 + 6*max Cp 0 ≤ C := by dsimp [C]; linarith
    have h₂ : 1+Cc ≤ C := by dsimp [C]; linarith [le_max_right Cd 0,le_max_right Cp 0]
    exact (add_le_add (mul_le_mul_of_nonneg_right h₁ hN) (mul_le_mul_of_nonneg_right h₂ hM)).trans_eq (by ring)

end GPFilament.Regional

end
