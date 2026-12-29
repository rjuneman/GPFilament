/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.RegionalDiscIntegration

/-! # Bounds for the integrated error weights -/

@[expose] public noncomputable section

open MeasureTheory Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament.Regional

open Exterior DiscPhase DiscCoercivity

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
variable {w : ℝ → ℝ} {K : ℝ} {B : FilamentData} {t : ℝ}

theorem disc_error_weight_bounds (hw : IsVortexProfile w) :
    ∃ C ≥ 0, ∀ {K : ℝ} {B : FilamentData} {t : ℝ}, IsStaticBackground w K B t →
      B.ε^(3/4:ℝ) ≤ 1/2 → ∀ {h : ℝ³ → ℂ}, ContDiff ℝ ∞ h →
      let S := ball (0:ℝ²) B.R
      let z := B.reduced t w h
      let I := ∫ s in (0:ℝ)..B.L, splitEnergy w B.R (z s)
      let M := ∫ s in (0:ℝ)..B.L, ∫ y in ball (0:ℝ²) (4*B.r₁), ‖z s y‖^2
      IntervalIntegrable (fun s ↦ splitEnergy w B.R (z s)) volume 0 B.L →
      (∫ s in (0:ℝ)..B.L, ∫ y in S, coreErrorDensity B (z s) y) ≤ C*(I+M) ∧
        (∫ s in (0:ℝ)..B.L, ∫ y in S, phaseErrorDensity w (z s) y) ≤ C*I := by
  obtain ⟨Cg,hCg,hGrad⟩ := core_weighted_gradient hw
  obtain ⟨Cp,hPhase⟩ := disc_phaseEnergy hw
  let C := Cg+1+max Cp 0
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro K B t H hε h hh S z I M hI
  have hL := H.scales.1.le
  have hR := (scales H).2.2.2.1
  have hr := (scales H).2.2.1
  have hR₁ : 1 ≤ B.R := by linarith [(scales H).2.2.2.2.2,H.scales.2.2.2.2.2.1]
  have hR₄ : 4*B.r₁ ≤ B.R := by linarith [(scales H).2.2.2.2.2]
  have hN (s : ℝ) : 0 ≤ splitEnergy w B.R (z s) := splitEnergy_nonneg w (z s) hR.le
  obtain ⟨Z,hZ,hZZ⟩ := extend_reduced H hw hε hh
  have hz (s : ℝ) : ContDiff ℝ 1 (fun y : ℝ² ↦ Z (s,y)) :=
    (hZ.comp (show ContDiff ℝ ∞ (fun y : ℝ² ↦ (s,y)) by fun_prop)).of_le (by simp)
  have he (s : ℝ) : ∫ y in ball (0:ℝ²) (4*B.r₁), ‖Z (s,y)‖^2 =
       ∫ y in ball (0:ℝ²) (4*B.r₁), ‖z s y‖^2 := by
    refine setIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
    exact congrArg (fun z : ℂ ↦ ‖z‖^2) (hZZ s (ball_subset_closedBall (ball_subset_ball hR₄ hy)))
  have hMi : IntervalIntegrable (fun s ↦ ∫ y in ball (0:ℝ²) (4*B.r₁), ‖z s y‖^2) volume 0 B.L := by
    rw [← funext he]
    exact (continuous_ballIntegral (hZ.continuous.norm.pow 2) (4*B.r₁)).intervalIntegrable (μ := volume) 0 B.L
  have hI₀ : 0 ≤ I := intervalIntegral.integral_nonneg hL fun s _ ↦ hN s
  have hM₀ : 0 ≤ M := intervalIntegral.integral_nonneg hL fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  obtain ⟨hSi,hCi,hPi,_⟩ := error_weights_integrable hw H hε hh
  have hCore (s : ℝ) (hs : s ∈ Icc 0 B.L) :
      ∫ y in S, coreErrorDensity B (z s) y ≤ C *
        (splitEnergy w B.R (z s) + ∫ y in ball (0:ℝ²) (4*B.r₁), ‖z s y‖^2) := by
    let T := closedBall (0:ℝ²) (2*B.r₁)
    let D := ball (0:ℝ²) (4*B.r₁)
    let m (y : ℝ²) := ‖z s y‖^2
    have hT : T ⊆ D := fun _ hy ↦ mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hy).trans_lt (by linarith))
    have hg : (∫ y in S, (1-B.cut ‖y‖)*planarGradSq (z s) y) =
        ∫ y in S, (1-B.cut ‖y‖)*planarGradSq (fun y ↦ Z (s,y)) y := by
      refine setIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
      have hl : (fun y ↦ Z (s,y)) =ᶠ[𝓝 y] z s :=
        ((hZZ s).mono ball_subset_closedBall).eventuallyEq_of_mem (isOpen_ball.mem_nhds hy)
      simp only [planarGradSq,hl.fderiv_eq]
    have h₀ := hGrad H (hz s)
    rw [splitEnergy_agree hR (hZZ s),he,← hg] at h₀
    have hm : IntegrableOn m D := by
      have h := continuous_integrable_ball ((hz s).continuous.norm.pow 2) (4*B.r₁)
      exact h.congr_fun (fun y hy ↦ congrArg (fun u : ℂ ↦ ‖u‖^2)
        (hZZ s (ball_subset_closedBall (ball_subset_ball hR₄ hy)))) measurableSet_ball
    have hm' : (∫ y in S, T.indicator m y) ≤ ∫ y in D, m y := by
      rw [indicator_disc_integral measurableSet_closedBall measurableSet_ball]
      exact setIntegral_mono_set hm (.of_forall fun _ ↦ sq_nonneg _) (inter_subset_right.trans hT).eventuallySubset
    have hI₁ : IntegrableOn (fun y ↦ (1-B.cut ‖y‖)*planarGradSq (z s) y) S := by
      have hGradCont : Continuous (planarGradSq (fun y ↦ Z (s,y))) := by
        unfold planarGradSq
        exact continuous_finsetSum _ (fun j _ ↦
          (((hz s).continuous_fderiv (by simp)).clm_apply
            (continuous_const (y := EuclideanSpace.single j (1:ℝ)))).norm.pow 2)
      have h := continuous_integrable_ball
        ((continuous_const (y := (1:ℝ))).sub (cut_norm_smooth B).continuous |>.mul hGradCont) B.R
      refine h.congr_fun (fun y hy ↦ ?_) measurableSet_ball
      have he : (fun y ↦ Z (s,y)) =ᶠ[𝓝 y] z s :=
        ((hZZ s).mono ball_subset_closedBall).eventuallyEq_of_mem (isOpen_ball.mem_nhds hy)
      change (1-B.cut ‖y‖)*planarGradSq (fun y ↦ Z (s,y)) y =
        (1-B.cut ‖y‖)*planarGradSq (z s) y
      simp only [planarGradSq,he.fderiv_eq]
    have hI₂ : IntegrableOn (T.indicator m) S := by
      have ht : MeasurableSet T := measurableSet_closedBall
      rw [integrableOn_indicator_iff ht.nullMeasurableSet]
      exact hm.mono_set (inter_subset_left.trans hT)
    unfold coreErrorDensity
    change (∫ y in S, ((1-B.cut ‖y‖)*planarGradSq (z s) y)+T.indicator m y) ≤ _
    rw [integral_add hI₁ hI₂]
    have hD₀ : 0 ≤ ∫ y in D, m y := integral_nonneg fun _ ↦ sq_nonneg _
    have hb : (∫ y in D, m y) ≤ splitEnergy w B.R (z s) + ∫ y in D, m y := by linarith [hN s]
    refine (add_le_add h₀ (hm'.trans hb)).trans ?_
    change Cg*(splitEnergy w B.R (z s)+∫ y in D, m y) +
      (splitEnergy w B.R (z s)+∫ y in D, m y) ≤ _
    calc
      _ = (Cg+1)*(splitEnergy w B.R (z s)+∫ y in D, m y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [le_max_right Cp 0])
        (add_nonneg (hN s) hD₀)
  have hPhase' (s : ℝ) : (∫ y in S, phaseErrorDensity w (z s) y) ≤ C*splitEnergy w B.R (z s) := by
    unfold phaseErrorDensity
    rw [indicator_disc_integral measurableSet_ball.compl measurableSet_ball]
    have h := hPhase B.R hR₁ isOpen_univ (subset_univ _) (hz s).contDiffOn
    have hEq : (∫ y in S ∩ (ball (0:ℝ²) 1)ᶜ, planarGradSq (planarQuotient w (z s)) y +
      (planarQuotient w (z s) y).im^2) = ∫ y in ball (0:ℝ²) B.R \ ball 0 1,
        planarGradSq (planarQuotient w (fun y ↦ Z (s,y))) y +
          (planarQuotient w (fun y ↦ Z (s,y)) y).im^2 := by
      refine setIntegral_congr_fun (measurableSet_ball.diff measurableSet_ball) fun y hy ↦ ?_
      have he : (fun y ↦ Z (s,y)) =ᶠ[𝓝 y] z s :=
        ((hZZ s).mono ball_subset_closedBall).eventuallyEq_of_mem (isOpen_ball.mem_nhds hy.1)
      have hq : planarQuotient w (fun y ↦ Z (s,y)) =ᶠ[𝓝 y] planarQuotient w (z s) := by
        filter_upwards [he] with q hq
        simp only [planarQuotient,hq]
      simp only [planarGradSq,hq.fderiv_eq,hq.eq_of_nhds]
    rw [hEq]
    rw [splitEnergy_agree hR (hZZ s)] at h
    exact h.trans (mul_le_mul_of_nonneg_right ((le_max_left Cp 0).trans (by dsimp [C]; linarith)) (hN s))
  have hCoreI := intervalIntegral.integral_mono_on hL hCi ((hI.add hMi).const_mul C) hCore
  have hPhaseI := intervalIntegral.integral_mono_on hL hPi (hI.const_mul C) (fun s _ ↦ hPhase' s)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hI hMi] at hCoreI
  rw [intervalIntegral.integral_const_mul] at hPhaseI
  exact ⟨hCoreI,hPhaseI⟩

theorem tube_tangential_mass (H : IsStaticBackground w K B t) {a : ℝ} (ha : 0 < a)
    (hV : ∀ x, B.r₁ ≤ B.dist t x → a ≤ ‖V B t x‖) {h : ℝ³ → ℂ} (hh : IsSobolevSmooth h) :
    let S := ball (0:ℝ²) B.R
    (∀ s ∈ Icc 0 B.L, IntegrableOn (tangentialDensity B t h s) S) ∧
      IntervalIntegrable (fun s ↦ ∫ y in S, tangentialDensity B t h s y) volume 0 B.L ∧
      lam B t*(∫ s in (0:ℝ)..B.L, ∫ y in S, tangentialDensity B t h s y) ≤ 2*B.longForm t h := by
  let S := ball (0:ℝ²) B.R
  let E := Icc 0 B.L ×ˢ closedBall (0:ℝ²) B.R
  let D (p : ℝ × ℝ²) := tangentialDensity B t h p.1 p.2
  have hR := (scales H).2.2.2.1
  have hRR : B.R < radius B := by rw [(scales H).2.2.2.2.1]; linarith
  have hL := H.scales.1.le
  have hJ : Continuous (jac B t) := tubeJacobian_continuous H.tube.framed
  have hA : ContinuousOn (longDensity B t h) E :=
    (longDensity_continuousOn H ha hV hh.1).mono (fun p hp ↦
      ⟨mem_univ _,mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hp.2).trans_lt hRR)⟩)
  have hDensity (p : ℝ × ℝ²) : longDensity B t h p = jac B t p*D p := rfl
  have hJe (p : ℝ × ℝ²) (hp : p ∈ E) : lam B t/2 ≤ jac B t p :=
    (tubeJacobian_bounds H.tube p ((mem_closedBall_zero_iff.mp hp.2).trans hRR.le)).1
  have hD : ContinuousOn D E := by
    have hEq : EqOn (fun p ↦ longDensity B t h p/jac B t p) D E := by
      intro p hp
      dsimp only
      rw [hDensity,mul_div_cancel_left₀ _ ((half_pos H.tube.framed.pos).trans_le (hJe p hp)).ne']
    exact (hA.div hJ.continuousOn (fun p hp ↦ ((half_pos H.tube.framed.pos).trans_le (hJe p hp)).ne')).congr
      hEq.symm
  have h₁ := intervalIntegrable_closed_discs hL hD
  have h₂ := intervalIntegrable_closed_discs hL hA
  refine ⟨fun s hs ↦ slice_closed_integrable hs hD,h₁,?_⟩
  have h := intervalIntegral.integral_mono_on hL (h₁.const_mul (lam B t)) (h₂.const_mul 2) (fun s hs ↦ ?_)
  · rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at h
    rw [FilamentData.longForm,longFormOn_eq]
    exact h
  · rw [← integral_const_mul,← integral_const_mul]
    exact setIntegral_mono_on ((slice_closed_integrable hs hD).const_mul _) ((slice_closed_integrable hs hA).const_mul _)
      measurableSet_ball fun y hy ↦ by
        have hD₀ : 0 ≤ D (s,y) := by
          unfold D tangentialDensity
          exact add_nonneg (mul_nonneg (sub_nonneg.mpr (cut_mem B _).2) (sq_nonneg _))
            (mul_nonneg (cut_mem B _).1 (by positivity))
        have hJ₀ := hJe (s,y) ⟨hs,ball_subset_closedBall hy⟩
        rw [hDensity]
        nlinarith only [mul_le_mul_of_nonneg_right hJ₀ hD₀]

end GPFilament.Regional

end
