/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.LeadingProfileGram
public import GPFilament.Linear.LiftGramVortex

/-! # The translation pairing with the seed matching cutoff -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter
open scoped ContDiff InnerProductSpace Matrix Topology

namespace GPFilament.SeedCurve

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "W" => GLSolvability.vortex

/-- The two cutoff moments used by the slow batch. -/
def cutoffMoment (w : ℝ → ℝ) (R : ℝ) (h : ℝ² → ℂ) (j : Fin 2) : ℝ :=
  ∫ y, matchingCutoff R y * ⟪h y, fderiv ℝ (W w) y (EuclideanSpace.single j 1)⟫_ℝ

/-- The off-diagonal entry of the cutoff symplectic pairing. -/
def cutoffMass (w : ℝ → ℝ) (R : ℝ) : ℝ :=
  cutoffMoment w R (fun y ↦ Complex.I * fderiv ℝ (W w) y (EuclideanSpace.single 0 1)) 1

theorem cutoff_pair_integrable {w : ℝ → ℝ} (hw : IsVortexProfile w) {R : ℝ} (hR : 0 < R)
    {h : ℝ² → ℂ} (hh : ContinuousOn h (ball 0 R)) (j : Fin 2) :
    Integrable (fun y ↦ matchingCutoff R y * ⟪h y, fderiv ℝ (W w) y (EuclideanSpace.single j 1)⟫_ℝ) := by
  let f (y : ℝ²) := matchingCutoff R y * ⟪h y, LeadingProfile.translation w j y⟫_ℝ
  have hc : ContinuousOn f (ball 0 R) :=
    (Matching.cutoff_smooth R).continuous.continuousOn.mul
      (hh.inner (LeadingProfile.translation_smooth hw j).continuous.continuousOn)
  have hz (y : ℝ²) (hy : 15/16 * R ≤ ‖y‖) : f y = 0 := by
    simp [f, Matching.cutoff_zero hR hy]
  have h : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ ball (0 : ℝ²) R
    · exact (hc y hy).continuousAt (isOpen_ball.mem_nhds hy)
    · have hlt : 15/16 * R < ‖y‖ := by
        have hh := not_lt.mp (fun h ↦ hy (mem_ball_zero_iff.mpr h))
        linarith
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hlt] with z hz'
      exact (hz z hz'.le).symm
  have hs : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ²) R)
    intro y hy
    refine mem_closedBall_zero_iff.mpr (le_of_not_gt fun h ↦ hy (hz y ?_))
    linarith
  exact h.integrable_of_hasCompactSupport hs

theorem cutoffMass_lower {w : ℝ → ℝ} (hw : IsVortexProfile w) {R : ℝ} (hR : 20 ≤ R) :
    Real.pi * w 1 ^ 2 ≤ cutoffMass w R := by
  let h (y : ℝ²) := Complex.I * fderiv ℝ (W w) y (EuclideanSpace.single 0 1)
  let f (y : ℝ²) := ⟪h y, fderiv ℝ (W w) y (EuclideanSpace.single 1 1)⟫_ℝ
  have hh : Continuous h := continuous_const.mul
    ((hw.toGL.contDiff_vortex.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hf : Continuous f := hh.inner (LeadingProfile.translation_smooth hw 1).continuous
  have hb : IntegrableOn f (ball 0 1) :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℝ²) 1)).mono_set
      ball_subset_closedBall
  rw [← LiftSize.lift_vortex_pairing_integral hw zero_le_one]
  change (∫ y in ball 0 1, f y) ≤ ∫ y, matchingCutoff R y * f y
  rw [← integral_indicator measurableSet_ball]
  apply integral_mono_ae ((integrable_indicator_iff measurableSet_ball).mpr hb)
    (cutoff_pair_integrable hw (by linarith) hh.continuousOn 1)
  filter_upwards [(volume : Measure ℝ²).ae_ne 0] with y hy
  by_cases hy' : y ∈ ball (0 : ℝ²) 1
  · rw [indicator_of_mem hy', Matching.cutoff_one (by linarith), one_mul]
    linarith [mem_ball_zero_iff.mp hy']
  · rw [indicator_of_notMem hy']
    apply mul_nonneg (Real.smoothTransition.nonneg _)
    change 0 ≤ ⟪Complex.I * fderiv ℝ (W w) y (EuclideanSpace.single 0 1),
      fderiv ℝ (W w) y (EuclideanSpace.single 1 1)⟫_ℝ
    rw [lift_vortex_pairing hw hy]
    exact div_nonneg (mul_nonneg (hw.pos (norm_pos_iff.mpr hy)).le
      (hw.toGL.deriv_pos (norm_pos_iff.mpr hy)).le) (norm_nonneg _)

theorem cutoffMass_upper {w : ℝ → ℝ} (hw : IsVortexProfile w) {R : ℝ} (hR : 0 < R) :
    cutoffMass w R ≤ Real.pi := by
  let h (y : ℝ²) := Complex.I * fderiv ℝ (W w) y (EuclideanSpace.single 0 1)
  let f (y : ℝ²) := ⟪h y, fderiv ℝ (W w) y (EuclideanSpace.single 1 1)⟫_ℝ
  have hh : Continuous h := continuous_const.mul
    ((hw.toGL.contDiff_vortex.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hf : Continuous f := hh.inner (LeadingProfile.translation_smooth hw 1).continuous
  have hb : IntegrableOn f (ball 0 R) :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℝ²) R)).mono_set
      ball_subset_closedBall
  calc
    _ ≤ ∫ y in ball 0 R, f y := by
      change (∫ y, matchingCutoff R y * f y) ≤ ∫ y in ball 0 R, f y
      rw [← integral_indicator measurableSet_ball]
      apply integral_mono_ae (cutoff_pair_integrable hw hR hh.continuousOn 1)
        ((integrable_indicator_iff measurableSet_ball).mpr hb)
      filter_upwards [(volume : Measure ℝ²).ae_ne 0] with y hy
      by_cases hy' : y ∈ ball (0 : ℝ²) R
      · rw [indicator_of_mem hy']
        apply mul_le_of_le_one_left ?_ (Real.smoothTransition.le_one _)
        change 0 ≤ ⟪Complex.I * fderiv ℝ (W w) y (EuclideanSpace.single 0 1),
          fderiv ℝ (W w) y (EuclideanSpace.single 1 1)⟫_ℝ
        rw [lift_vortex_pairing hw hy]
        exact div_nonneg (mul_nonneg (hw.pos (norm_pos_iff.mpr hy)).le
          (hw.toGL.deriv_pos (norm_pos_iff.mpr hy)).le) (norm_nonneg _)
      · rw [indicator_of_notMem hy',Matching.cutoff_zero hR
          (by linarith [not_lt.mp (fun h ↦ hy' (mem_ball_zero_iff.mpr h))]),zero_mul]
    _ = Real.pi * w R ^ 2 := LiftSize.lift_vortex_pairing_integral hw hR.le
    _ ≤ _ := mul_le_of_le_one_right Real.pi_pos.le
      (by nlinarith [hw.toGL.lt_one hR,hw.pos hR])


theorem cutoffMoment_drift {w : ℝ → ℝ} (hw : IsVortexProfile w) {R : ℝ} (hR : 0 < R)
    (a : ℝ²) (j : Fin 2) :
    cutoffMoment w R (fun y ↦ Complex.I * fderiv ℝ (W w) y a) j =
      cutoffMass w R * rotPlane a j := by
  let e (i : Fin 2) := EuclideanSpace.single i (1 : ℝ)
  let F (i : Fin 2) (y : ℝ²) := Complex.I * fderiv ℝ (W w) y (e i)
  have hD (i : Fin 2) : Continuous (F i) := continuous_const.mul
    ((hw.toGL.contDiff_vortex.continuous_fderiv (by simp)).clm_apply continuous_const)
  have ha : a = a 0 • e 0 + a 1 • e 1 := by
    ext i
    fin_cases i <;> simp [e, PiLp.add_apply]
  have he (y : ℝ²) : Complex.I * fderiv ℝ (W w) y a = a 0 • F 0 y + a 1 • F 1 y := by
    conv_lhs => rw [ha]
    simp only [map_add, map_smul, F, Complex.real_smul]
    ring
  have hI (i : Fin 2) : Integrable (fun y ↦ matchingCutoff R y *
      ⟪F i y, fderiv ℝ (W w) y (e j)⟫_ℝ) := cutoff_pair_integrable hw hR (hD i).continuousOn j
  have hz (i : Fin 2) (y : ℝ²) : ⟪F i y, fderiv ℝ (W w) y (e i)⟫_ℝ = 0 := by
    have H := lift_pairing_skew (fderiv ℝ (W w) y (e i)) (fderiv ℝ (W w) y (e i))
    change ⟪F i y, fderiv ℝ (W w) y (e i)⟫_ℝ = -⟪F i y, fderiv ℝ (W w) y (e i)⟫_ℝ at H
    linarith
  have hs (y : ℝ²) : ⟪F 1 y, fderiv ℝ (W w) y (e 0)⟫_ℝ =
      -⟪F 0 y, fderiv ℝ (W w) y (e 1)⟫_ℝ := lift_pairing_skew _ _
  unfold cutoffMoment
  change (∫ y, matchingCutoff R y * ⟪Complex.I * fderiv ℝ (W w) y a,
    fderiv ℝ (W w) y (e j)⟫_ℝ) = _
  simp_rw [he, inner_add_left, real_inner_smul_left]
  simp_rw [mul_add, mul_left_comm (matchingCutoff R _) (a _)]
  rw [integral_add ((hI 0).const_mul _) ((hI 1).const_mul _), integral_const_mul, integral_const_mul]
  have H (i k : Fin 2) : (∫ y, matchingCutoff R y *
      ⟪F i y, fderiv ℝ (W w) y (e k)⟫_ℝ) = cutoffMoment w R (F i) k := rfl
  have H₀ (i : Fin 2) : cutoffMoment w R (F i) i = 0 := by
    rw [← H]
    simp only [hz, mul_zero, integral_zero]
  have H₁ : cutoffMoment w R (F 1) 0 = -cutoffMass w R := by
    rw [← H]
    simp_rw [hs, mul_neg, integral_neg]
    rfl
  have H₂ : cutoffMoment w R (F 0) 1 = cutoffMass w R := rfl
  rw [H,H]
  fin_cases j
  · change a 0 * cutoffMoment w R (F 0) 0 + a 1 * cutoffMoment w R (F 1) 0 =
      cutoffMass w R * -a 1
    rw [H₀,H₁]
    ring
  · change a 0 * cutoffMoment w R (F 0) 1 + a 1 * cutoffMoment w R (F 1) 1 =
      cutoffMass w R * a 0
    rw [H₂,H₀]
    ring

end GPFilament.SeedCurve
