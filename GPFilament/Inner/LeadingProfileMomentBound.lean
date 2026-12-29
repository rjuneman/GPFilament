/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.LeadingProfileMoments
public import GPFilament.Basic.ProfileInfinity
public import GPFilament.Basic.CoreConstant

@[expose] public noncomputable section

open MeasureTheory Set Filter Function InnerProductSpace
open scoped Real ContDiff InnerProductSpace Laplacian Topology Matrix

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace LeadingProfile

theorem weighted_source_split {w : ℝ → ℝ} (hw : IsVortexProfile w) {R : ℝ} (hR : 8 ≤ R) (k b : ℝ²) (j : Fin 2) :
    (∫ y, weightedPair w R (leadingSource w R k b) j y) =
      ∫ y, weightedPair w R (leadingSource w R k 0) j y := by
  have hS : ContDiff ℝ ∞ (leadingSource w R k 0) :=
    source_slice_smooth hw R _ _
  have he (y : ℝ²) : weightedPair w R (leadingSource w R k b) j y =
    weightedPair w R (GLSolvability.linearizedOp w (corePhase w b)) j y +
      weightedPair w R (leadingSource w R k 0) j y := by
    simp only [weightedPair,source_split hw R k b y,inner_add_left,mul_add]
  simp_rw [he]
  rw [integral_add (weighted_integrable hw (by linarith) (op_smooth hw (core_slice_smooth hw b)).contDiffOn j)
    (weighted_integrable hw (by linarith) hS.contDiffOn j), core_projection_zero hw hR b j, zero_add]

theorem weighted_tail_identity {w : ℝ → ℝ} (hw : IsVortexProfile w) {R : ℝ} (hR : 8 ≤ R)
    (k : ℝ²) (j : Fin 2) :
    (∫ y, weightedPair w R (leadingSource w R k 0) j y) =
      ∫ r in (7/8*R)..R, (matchingCutoff R (EuclideanSpace.polar r 0) - 1) *
        (π * k j * (((1+2*coreConstant w R+2*Real.log r) * (w r * deriv w r)) -
          deriv w r ^ 2 * r)) := by
  let f (y : ℝ²) := ⟪leadingSource w R k 0 y,translation w j y⟫_ℝ
  let g (y : ℝ²) := (matchingCutoff R y - 1) * f y
  have hS : ContDiff ℝ ∞ (leadingSource w R k 0) :=
    source_slice_smooth hw R _ _
  have hf : Continuous f := hS.continuous.inner (translation_smooth hw j).continuous
  have hg : Continuous g := (Matching.cutoff_smooth R).continuous.sub continuous_const |>.mul hf
  have hi : IntegrableOn f (Metric.ball 0 R) :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0:ℝ²) R)).mono_set Metric.ball_subset_closedBall
  have hj : IntegrableOn g (Metric.ball 0 R) :=
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall (0:ℝ²) R)).mono_set Metric.ball_subset_closedBall
  have he : weightedPair w R (leadingSource w R k 0) j =
      (Metric.ball (0:ℝ²) R).indicator (fun y ↦ g y + f y) := by
    funext y
    by_cases hy : y ∈ Metric.ball (0:ℝ²) R
    · rw [indicator_of_mem hy]
      simp only [weightedPair,g,f,sub_mul,one_mul,sub_add_cancel]
    · have hRy : R ≤ ‖y‖ := le_of_not_gt (fun h ↦ hy (by simpa [Metric.mem_ball,dist_zero_right] using h))
      rw [indicator_of_notMem hy,weightedPair,Matching.cutoff_zero (by linarith) (by linarith),zero_mul]
  rw [he, integral_indicator Metric.isOpen_ball.measurableSet, integral_add hj hi,
    show (∫ y in Metric.ball 0 R, f y) = 0 from curvature_moment_zero hw (by linarith) k j, add_zero,
    projection_integral_ball_polar (by linarith) hj]
  let F (r : ℝ) := ∫ θ in -π..π, r * g (EuclideanSpace.polar r θ)
  have hF : Continuous F := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    have hP : Continuous (fun p : ℝ × ℝ ↦ EuclideanSpace.polar p.1 p.2) := EuclideanSpace.continuous_polar
    exact continuous_fst.mul (hg.comp hP)
  have hlt : 0 ≤ 7/8*R := by linarith
  have hle : 7/8*R ≤ R := by linarith
  have hz : ∫ r in (0:ℝ)..(7/8*R), F r = 0 := by
    trans ∫ r in (0:ℝ)..(7/8*R), (0:ℝ)
    · apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le hlt] at hr
      unfold F
      simp only [g,matchingCutoff,EuclideanSpace.norm_polar,abs_of_nonneg hr.1]
      have h := Matching.cutoff_one (by linarith : 0 < R)
        (y := EuclideanSpace.polar r 0) (by rw [EuclideanSpace.norm_polar,abs_of_nonneg hr.1]; exact hr.2)
      simp only [matchingCutoff,EuclideanSpace.norm_polar,abs_of_nonneg hr.1] at h
      rw [h,sub_self]
      simp
    · simp
  change (∫ r in (0:ℝ)..R, F r) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable _ _)
    (hF.intervalIntegrable _ _), hz, zero_add]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le hle] at hr
  have hr' : 2 < r := by linarith [hr.1]
  have hrad : deriv (curvPrimitive w) r = w r * deriv w r := by
    have H : curvPrimitive w =ᶠ[𝓝 r] fun r ↦ w r ^ 2 / 2 := by
      filter_upwards [Ioi_mem_nhds hr'] with z hz
      exact primitive_outer w hz.le
    rw [H.deriv_eq]
    have hD := ((hw.contDiffOn_infty.contDiffAt (Ioi_mem_nhds (by linarith : 0 < r))).differentiableAt
      (by simp)).hasDerivAt
    have H : HasDerivAt (fun x ↦ w x ^ 2 / 2) (w r * deriv w r) r := by
      convert (hD.pow 2).div_const 2 using 1
      ring
    exact H.deriv
  have hE (θ : ℝ) : r * g (EuclideanSpace.polar r θ) =
    (matchingCutoff R (EuclideanSpace.polar r 0)-1) * (r * f (EuclideanSpace.polar r θ)) := by
    unfold g
    have H : matchingCutoff R (EuclideanSpace.polar r θ) = matchingCutoff R (EuclideanSpace.polar r 0) := by
      simp [matchingCutoff,EuclideanSpace.norm_polar]
    rw [H]
    ring
  unfold F
  simp_rw [hE]
  rw [intervalIntegral.integral_const_mul, show (∫ θ in -π..π, r * f (EuclideanSpace.polar r θ)) =
    _ from angle_curvature_source hw R k j (by linarith), hrad,coreIntegrand]
  ring

theorem cutoff_bound_one (R : ℝ) (y : ℝ²) : |matchingCutoff R y - 1| ≤ 1 := by
  unfold matchingCutoff
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))]
  exact sub_le_self _ (Real.smoothTransition.nonneg _)

theorem weighted_tail_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ B ≥ 0, ∀ R ≥ 8, ∀ (k : ℝ²) (j : Fin 2),
      ‖∫ y, weightedPair w R (leadingSource w R k 0) j y‖ ≤ B * ‖k‖ * (1+Real.log R) / R^2 := by
  obtain ⟨A,hA⟩ := hw.exists_iteratedDeriv_bound (n := 1) le_rfl
  obtain ⟨D,hD⟩ := coreConstant_bounded hw
  let B₀ := max 1 A
  let D₀ := max 1 D
  have hB₀ : 0 ≤ B₀ := zero_le_one.trans (le_max_left _ _)
  have hD₀ : 0 ≤ D₀ := zero_le_one.trans (le_max_left _ _)
  let C := (1+2*D₀+2) * (8*B₀) + 32*B₀^2
  refine ⟨π*C,by positivity,?_⟩
  intro R hR k j
  rw [weighted_tail_identity hw hR]
  have hR₀ : 0 < R := by linarith
  have hlog : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  have hlen : |R - 7/8*R| ≤ R := by rw [abs_of_nonneg (by linarith)]; linarith
  let G (r : ℝ) := (matchingCutoff R (EuclideanSpace.polar r 0) - 1) *
      (π * k j * ((1+2*coreConstant w R+2*Real.log r) * (w r * deriv w r) - deriv w r^2*r))
  have hG (r : ℝ) (hr : r ∈ uIoc (7/8*R) R) :
      ‖G r‖ ≤ π*‖k‖*(C*(1+Real.log R)/R^3) := by
    rw [uIoc_of_le (by linarith)] at hr
    have hr₁ : 1 ≤ r := by linarith [hr.1]
    have hRr : R/2 ≤ r := by linarith [hr.1]
    have hA' : |deriv w r| ≤ B₀/r^3 := by
      have H := hA r hr₁
      rw [iteratedDeriv_one] at H
      exact H.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
    have hD' : |coreConstant w R| ≤ D₀ := (hD R (by linarith)).trans (le_max_right _ _)
    have hL : |1+2*coreConstant w R+2*Real.log r| ≤ (1+2*D₀+2)*(1+Real.log R) := by
      have HH := (abs_add_le (1+2*coreConstant w R) (2*Real.log r)).trans
        (add_le_add (abs_add_le 1 (2*coreConstant w R)) (le_refl _))
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1), abs_of_pos (by norm_num : (0:ℝ) < 2),
        abs_of_nonneg (Real.log_nonneg hr₁)] at HH
      apply HH.trans
      nlinarith [Real.log_le_log (by linarith : 0 < r) hr.2,mul_nonneg hD₀ hlog]
    have hW : |w r * deriv w r| ≤ 8*B₀/R^3 := by
      rw [abs_mul,abs_of_pos (hw.pos (by linarith))]
      refine (mul_le_of_le_one_left (abs_nonneg _) (hw.lt_one (by linarith)).le).trans (hA'.trans ?_)
      have HH := pow_le_pow_left₀ (by positivity : 0 ≤ R/2) hRr 3
      calc
        _ ≤ B₀/(R/2)^3 := div_le_div_of_nonneg_left hB₀ (by positivity) HH
        _ = _ := by ring
    have hW' : |deriv w r^2*r| ≤ 32*B₀^2/R^3 := by
      rw [abs_mul, abs_pow, abs_of_nonneg (by linarith : 0 ≤ r)]
      calc
        _ ≤ (B₀/r^3)^2*r := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hA' 2) (by linarith)
        _ = B₀^2/r^5 := by field_simp
        _ ≤ B₀^2/(R/2)^5 := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (pow_le_pow_left₀ (by positivity) hRr 5)
        _ = 32*B₀^2/R^5 := by ring
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ (by linarith) (by norm_num))
    have hX : |(1+2*coreConstant w R+2*Real.log r)*(w r*deriv w r) - deriv w r^2*r| ≤
        C*(1+Real.log R)/R^3 := by
      refine (abs_sub ..).trans ?_
      rw [abs_mul]
      have H := add_le_add (mul_le_mul hL hW (abs_nonneg _) (by positivity)) hW'
      apply H.trans
      dsimp [C]
      rw [← mul_div_assoc, ← add_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [mul_nonneg (sq_nonneg B₀) hlog]
    rw [Real.norm_eq_abs]
    simp only [G, abs_mul,abs_of_pos Real.pi_pos]
    refine (mul_le_of_le_one_left (mul_nonneg (mul_nonneg Real.pi_pos.le (abs_nonneg _)) (abs_nonneg _))
      (cutoff_bound_one R _)).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le k j) Real.pi_pos.le)
      hX (abs_nonneg _) (by positivity)
  have H := intervalIntegral.norm_integral_le_of_norm_le_const hG
  refine H.trans ((mul_le_mul_of_nonneg_left hlen (by positivity)).trans_eq ?_)
  field_simp

end LeadingProfile

open LeadingProfile

/-- I2 (Lemma 5.2, `translationdefectboundfirstimprovement`): the curve equation makes the moments of the leading source on the disc of radius `R` vanish. With the
smooth cutoff they are of order `R⁻²` up to logarithms. -/
theorem leading_moments {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    (∀ R ≥ 2, ∀ k b, translationMoment w R (leadingSource w R k b) = 0) ∧
      ∃ (C : ℝ) (p : ℕ), ∀ R ≥ 8, ∀ k b, ‖dualCoefficients w R (leadingSource w R k b)‖ ≤ C * ‖k‖ * (1 + Real.log R) ^ p / R ^ 2 := by
  refine ⟨fun R hR k b ↦ leading_disc_moment_zero hw hR k b,?_⟩
  obtain ⟨C,hC,h⟩ := weighted_tail_bound hw
  let D := (dualMass w)⁻¹
  have hD : 0 ≤ D := inv_nonneg.mpr (gram_mass_pos hw).le
  refine ⟨2*D*C,1,fun R hR k b ↦ ?_⟩
  let v := dualCoefficients w R (leadingSource w R k b)
  have hv : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
    ext j
    fin_cases j <;> simp
  have hV (j : Fin 2) : ‖v j‖ ≤ D * (C * ‖k‖ * (1+Real.log R)/R^2) := by
    dsimp [v]
    rw [coefficients_apply, weighted_source_split hw hR, abs_mul]
    change |D| * _ ≤ _
    rw [abs_of_nonneg hD]
    exact mul_le_mul_of_nonneg_left (h R hR k j) hD
  change ‖v‖ ≤ _
  conv_lhs => rw [hv]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul, EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one, pow_one]
  exact (add_le_add (hV 0) (hV 1)).trans_eq (by ring)

end GPFilament
