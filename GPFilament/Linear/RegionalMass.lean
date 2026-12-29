/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.RegionalTransition
public import GPFilament.Linear.RegionalCoreEnergy

/-! # The unweighted disc mass and the physical test-field mass -/

@[expose] public noncomputable section

open MeasureTheory Set Metric Function
open scoped ContDiff

namespace GPFilament.Regional

open Exterior

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
variable {w : ℝ → ℝ} {K : ℝ} {B : FilamentData} {t : ℝ}

theorem reduced_mass_pointwise (H : IsStaticBackground w K B t) (hw : IsVortexProfile w)
    (hε : B.ε^(3/4:ℝ) ≤ 1/2) (h : ℝ³ → ℂ) (s : ℝ) {y : ℝ²} (hy : ‖y‖ < radius B) :
    ‖B.reduced t w h s y‖ ≤ 2*‖h (B.point t s y)‖ := by
  let v := B.v s y t
  let W := GLSolvability.vortex w y
  let a := B.cut ‖y‖
  let u := rotateBack B t s y * h (B.point t s y)
  have ha := cut_mem B ‖y‖
  have ha' := sub_nonneg.mpr ha.2
  have hu : ‖u‖ = ‖h (B.point t s y)‖ := by dsimp only [u]; rw [norm_mul,norm_rotateBack,one_mul]
  rw [reduced_eq_mul,norm_mul]
  change ‖coreMultiplier B t w s y‖*‖u‖ ≤ _
  rw [← hu]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hM : coreMultiplier B t w s y = ((1-a : ℝ) : ℂ) + (a : ℂ)*(W/v) := by
    unfold coreMultiplier a W v
    push_cast
    ring
  rw [hM]
  by_cases hr : ‖y‖ < B.r₁
  · have H := cut_zero H (norm_nonneg y) hr.le
    simp [a,H]
  have hn := (modulus_bounds H hw hε s hy (le_of_not_gt hr)).1
  have hW : ‖W‖ = w ‖y‖ := hw.norm_vortex y
  have hw₀ := hw.pos ((scales H).2.2.1.trans_le (le_of_not_gt hr))
  have hv : 0 < ‖v‖ := (half_pos hw₀).trans_le hn
  have hQ : ‖W/v‖ ≤ 2 := by rw [norm_div,hW,div_le_iff₀ hv]; linarith
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real,Real.norm_of_nonneg ha',norm_mul,Complex.norm_real,Real.norm_of_nonneg ha.1]
  have h := mul_le_mul_of_nonneg_left hQ ha.1
  linarith [ha.2]

theorem disc_mass_bound (H : IsStaticBackground w K B t) (hw : IsVortexProfile w)
    (hε : B.ε^(3/4:ℝ) ≤ 1/2) {h : ℝ³ → ℂ} (hh : IsSobolevSmooth h) :
    IntervalIntegrable (fun s ↦ ∫ y in ball 0 B.R, ‖B.reduced t w h s y‖^2) volume 0 B.L ∧
      (lam B t * (∫ s in (0:ℝ)..B.L, ∫ y in ball 0 B.R, ‖B.reduced t w h s y‖^2) ≤ 8*(∫ x, ‖h x‖^2)) ∧
      lam B t * (∫ s in (0:ℝ)..B.L, ∫ y in ball 0 B.R, ‖h (B.point t s y)‖^2) ≤ 2*(∫ x, ‖h x‖^2) := by
  let Q (p : ℝ × ℝ²) := ‖h (B.point t p.1 p.2)‖^2
  let f (x : ℝ³) := ‖h x‖^2
  let S := ball (0:ℝ²) B.R
  let X := Icc 0 B.L ×ˢ closedBall (0:ℝ²) B.R
  let A (p : ℝ × ℝ²) := jac B t p * Q p
  let M (p : ℝ × ℝ²) := ‖B.reduced t w h p.1 p.2‖^2
  have hR := (scales H).2.2.2.1
  have hRR : B.R < radius B := by rw [(scales H).2.2.2.2.1]; linarith
  have hL := H.scales.1.le
  have hJ : Continuous (jac B t) := tubeJacobian_continuous H.tube.framed
  have hQc : Continuous Q := (hh.1.continuous.comp (point_smooth H).continuous).norm.pow 2
  have hAc : Continuous A := hJ.mul hQc
  have hMc : ContinuousOn M X := ((reduced_smooth H hw hε hh.1).continuousOn.norm.pow 2).mono
    (fun p hp ↦ ⟨mem_univ _,mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hp.2).trans_lt hRR)⟩)
  have hX : IsCompact X := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hB (p : ℝ × ℝ²) (hp : ‖p.2‖ ≤ B.R) : lam B t * M p ≤ 8*A p := by
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) (reduced_mass_pointwise H hw hε h p.1 (hp.trans_lt hRR)) 2
    have h₂ := (tubeJacobian_bounds H.tube p (hp.trans hRR.le)).1
    change lam B t / 2 ≤ jac B t p at h₂
    have hM' := mul_le_mul_of_nonneg_left h₁ H.tube.framed.pos.le
    have h' := mul_le_mul_of_nonneg_right h₂ (sq_nonneg ‖h (B.point t p.1 p.2)‖)
    dsimp only [M,A,Q]
    nlinarith only [hM',h']
  have hi (g : ℝ × ℝ² → ℝ) (hg : ContinuousOn g X) :
      IntervalIntegrable (fun s ↦ ∫ y in S, g (s,y)) volume 0 B.L :=
    intervalIntegrable_nested measurableSet_ball ((hg.integrableOn_compact hX).mono_set
      (prod_mono (by rw [uIoc_of_le hL]; exact Ioc_subset_Icc_self) ball_subset_closedBall))
  refine ⟨hi M hMc,?_⟩
  have hAt : IntegrableOn A (Ico 0 B.L ×ˢ S) :=
    (hAc.continuousOn.integrableOn_compact hX).mono_set (prod_mono Ico_subset_Icc_self ball_subset_closedBall)
  have he := integral_tube_nested (f := f) H.tube hR hRR.le hAt
  have he' : (∫ x in {x | axisDist (B.curve t) x < B.R}, f x) =
      ∫ s in (0:ℝ)..B.L, ∫ y in S, A (s,y) :=
    he.trans (integral_Ico_eq_interval hL _)
  have hf : Integrable f := by simpa only [f,norm_iteratedFDeriv_zero] using hh.2 0
  have hInt {F : (ℝ × ℝ²) → ℝ} (hF : ContinuousOn F X) {C : ℝ} (hC : 0 ≤ C)
      (hFC : ∀ p : ℝ × ℝ², ‖p.2‖ ≤ B.R → lam B t * F p ≤ C*A p) :
      lam B t * (∫ s in (0:ℝ)..B.L, ∫ y in S, F (s,y)) ≤ C*(∫ x, f x) := by
    have H := intervalIntegral.integral_mono_on hL ((hi F hF).const_mul (lam B t))
      ((hi A hAc.continuousOn).const_mul C) (fun s hs ↦ ?_)
    · rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,← he'] at H
      exact H.trans (mul_le_mul_of_nonneg_left (setIntegral_le_integral hf (.of_forall fun _ ↦ sq_nonneg _)) hC)
    · have hp (g : ℝ × ℝ² → ℝ) (hg : ContinuousOn g X) :
          IntegrableOn (fun y ↦ g (s,y)) S := by
        have hgc : ContinuousOn (fun y ↦ g (s,y)) (closedBall 0 B.R) :=
          hg.comp (continuous_const.prodMk continuous_id).continuousOn
            (show MapsTo (Prod.mk s : ℝ² → ℝ × ℝ²) _ _ from fun _ hy ↦ ⟨hs,hy⟩)
        exact (hgc.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
      rw [← integral_const_mul,← integral_const_mul]
      exact setIntegral_mono_on ((hp F hF).const_mul _) ((hp A hAc.continuousOn).const_mul _)
        measurableSet_ball fun y hy ↦ hFC (s,y) (mem_ball_zero_iff.mp hy).le
  refine ⟨hInt hMc (by norm_num) hB,hInt hQc.continuousOn (by norm_num) (fun p hp ↦ ?_)⟩
  have H := (tubeJacobian_bounds H.tube p (hp.trans hRR.le)).1
  change lam B t / 2 ≤ jac B t p at H
  dsimp only [A]
  nlinarith only [mul_le_mul_of_nonneg_right H (sq_nonneg ‖h (B.point t p.1 p.2)‖)]

end GPFilament.Regional

end
