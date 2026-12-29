/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.LeadingProfileGreen

@[expose] public noncomputable section

open MeasureTheory Set Filter Function InnerProductSpace
open scoped ContDiff InnerProductSpace Laplacian Topology Matrix

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace LeadingProfile

theorem core_slice_smooth {w : ℝ → ℝ} (hw : IsVortexProfile w) (b : ℝ²) :
    ContDiff ℝ ∞ (corePhase w b) := by
  have H := (core_smooth w hw).comp (PhaseKernel.freezeLeft (J := ℝ²) b).contDiff
  exact H

theorem core_zero {w : ℝ → ℝ} (b : ℝ²) {y : ℝ²} (hy : 2 ≤ ‖y‖) :
    corePhase w b y = 0 := by simp [corePhase,cutoff_one hy]

theorem core_compact (w : ℝ → ℝ) (b : ℝ²) : HasCompactSupport (corePhase w b) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℝ²) 2)
    (fun y hy ↦ Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact le_of_not_ge (fun h ↦ hy (core_zero b h))))

theorem core_projection_zero {w : ℝ → ℝ} (hw : IsVortexProfile w) {R : ℝ} (hR : 8 ≤ R) (b : ℝ²) (j : Fin 2) :
    ∫ y, weightedPair w R (GLSolvability.linearizedOp w (corePhase w b)) j y = 0 := by
  have H := (op_compact_orthogonal hw (core_slice_smooth hw b) (core_compact w b) j).2
  change (∫ y, ⟪GLSolvability.linearizedOp w (corePhase w b) y, translation w j y⟫_ℝ) = 0 at H
  rw [← H]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  by_cases hy : ‖y‖ ≤ 2
  · rw [weightedPair, Matching.cutoff_one (by linarith) (by linarith), one_mul]
  · have he : corePhase w b =ᶠ[𝓝 y] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (lt_of_not_ge hy)] with x hx
      exact core_zero b hx.le
    have H := op_congr (w := w) he
    change GLSolvability.linearizedOp w (corePhase w b) y =
      GLSolvability.linearizedOp w (fun _ ↦ 0) y at H
    simp only [weightedPair, H]
    simp [GLSolvability.linearizedOp,laplacian_const]

theorem core_phaseMoment {w : ℝ → ℝ} (b : ℝ²) : phaseMoment w (corePhase w b) = 0 := by
  let f (y : ℝ²) := ⟪corePhase w b y, Complex.I * vortex w y⟫_ℝ
  let F := (Metric.ball (0:ℝ²) 2).indicator f
  have hf (y : ℝ²) : f (-y) = -f y := by
    simp [f,corePhase,cutoff_even,inner_neg_right,vortex_eq,vortex_odd]
    ring
  have hF (y : ℝ²) : F (-y) = -F y := by
    have H : -y ∈ Metric.ball (0:ℝ²) 2 ↔ y ∈ Metric.ball (0:ℝ²) 2 := by simp
    unfold F
    by_cases hy : y ∈ Metric.ball (0:ℝ²) 2
    · rw [indicator_of_mem (H.mpr hy), indicator_of_mem hy, hf]
    · rw [indicator_of_notMem (fun hz ↦ hy (H.mp hz)),indicator_of_notMem hy,neg_zero]
  have hi := (Measure.measurePreserving_neg (volume : Measure ℝ²)).integral_comp'
    (f := MeasurableEquiv.neg ℝ²) F
  change (∫ x, F (-x)) = ∫ x, F x at hi
  simp_rw [hF] at hi
  rw [integral_neg] at hi
  have hz : (∫ x, F x) = 0 := by linarith
  simpa [F, f, phaseMoment, phaseField, vortex_eq, integral_indicator Metric.isOpen_ball.measurableSet] using hz

theorem coefficients_source {w : ℝ → ℝ} (hw : IsVortexProfile w) {R : ℝ} (hR : 8 ≤ R) (k b : ℝ²) :
    dualCoefficients w R (leadingSource w R k b) =
      ∑ i, k i • dualCoefficients w R (leadingSource w R (EuclideanSpace.single i 1) 0) := by
  have hS (k b : ℝ²) : ContDiff ℝ ∞ (leadingSource w R k b) :=
    source_slice_smooth hw R _ _
  have hwi (k b : ℝ²) (j : Fin 2) : Integrable (weightedPair w R (leadingSource w R k b) j) :=
    weighted_integrable hw (by linarith : 0 < R) (hS k b).contDiffOn j
  have hC (j : Fin 2) : Integrable (weightedPair w R (GLSolvability.linearizedOp w (corePhase w b)) j) :=
    weighted_integrable hw (by linarith : 0 < R) (op_smooth hw (core_slice_smooth hw b)).contDiffOn j
  ext j
  rw [coefficients_apply]
  have hE (y : ℝ²) : weightedPair w R (leadingSource w R k b) j y =
      weightedPair w R (GLSolvability.linearizedOp w (corePhase w b)) j y +
        ∑ i, k i * weightedPair w R (leadingSource w R (EuclideanSpace.single i 1) 0) j y := by
    unfold weightedPair
    rw [(leadingSource_linear hw R).2 k b y]
    simp_rw [← Complex.real_smul, inner_add_left, sum_inner, real_inner_smul_left, mul_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [hE]
  rw [integral_add (hC j) (integrable_finsetSum _ (fun i _ ↦ (hwi _ _ _).const_mul _)),
    core_projection_zero hw hR b j, zero_add, integral_finsetSum _ (fun i _ ↦ (hwi _ _ _).const_mul _)]
  simp only [integral_const_mul, Finset.mul_sum, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, coefficients_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem solvable_decompose {w : ℝ → ℝ} (hw : IsVortexProfile w) {R : ℝ} (hR : 8 ≤ R) (k b y : ℝ²) :
    solvableSource w R (leadingSource w R k b) y =
      GLSolvability.linearizedOp w (corePhase w b) y +
        ∑ i, (k i : ℂ) * solvableSource w R (leadingSource w R (EuclideanSpace.single i 1) 0) y := by
  unfold solvableSource
  rw [coefficients_source hw hR, (leadingSource_linear hw R).2 k b y]
  simp only [map_sum,map_smul,Complex.real_smul,Finset.mul_sum,Finset.sum_sub_distrib,mul_sub]
  simp only [Fin.sum_univ_two]
  ring

theorem firstProfile_spec {w : ℝ → ℝ} (hw : IsVortexProfile w) {R : ℝ} (hR : 8 ≤ R) (i : Fin 2) :
    ∃ g : planarSource, IsNormalizedLowSolution w g (firstProfile hw R i) ∧
      (∀ y, (g : ℝ² → ℂ) y = -(matchingCutoff R y : ℂ) *
        solvableSource w R (leadingSource w R (EuclideanSpace.single i 1) 0) y) := by
  let e := (EuclideanSpace.single i 1 : ℝ²)
  have hS : ContDiff ℝ ∞ (leadingSource w R e 0) :=
    source_slice_smooth hw R _ _
  have hH : ContDiff ℝ ∞ (solvableSource w R (leadingSource w R e 0)) :=
    hS.sub ((Complex.ofRealCLM.contDiff.comp dual_smooth).mul
      ((hw.contDiff_vortex.fderiv_right (by simp)).clm_apply contDiff_const))
  obtain ⟨g,hg⟩ := exists_matchingSource (by linarith : 0 < R) hH.contDiffOn
  have he : (g : ℝ² → ℂ) = _ := funext hg
  refine ⟨g, ?_,hg⟩
  unfold firstProfile
  rw [← he]
  unfold innerInverse
  split
  · exact normalizedLowInverse_spec hw g
  · exact False.elim (‹(g : ℝ² → ℂ) ∉ planarSource› g.property)

end LeadingProfile

open LeadingProfile

set_option maxHeartbeats 1000000 in
/-- I2: the first correction (`firstinnercorrectionequation`): it is smooth, vanishes on the axis and solves the planar equation on the disc of radius `7R/8`. -/
theorem firstCorrection_equation {w : ℝ → ℝ} (hw : IsVortexProfile w) {R : ℝ} (hR : 8 ≤ R) :
    ContDiff ℝ ∞ (fun p : (ℝ² × ℝ²) × ℝ² ↦ firstCorrection hw R p.1.1 p.1.2 p.2) ∧ (∀ k b, firstCorrection hw R k b 0 = 0) ∧
      (∀ k b, ∫ y in Metric.ball 0 2, ⟪firstCorrection hw R k b y, Complex.I * vortex w y⟫_ℝ = 0) ∧
      ∀ k b y, ‖y‖ ≤ 7 / 8 * R → GLSolvability.linearizedOp w (firstCorrection hw R k b) y = -solvableSource w R (leadingSource w R k b) y := by
  choose g hg he using firstProfile_spec hw hR
  have hs (i : Fin 2) : ContDiff ℝ ∞ (firstProfile hw R i) := (hg i).1
  have hn (i : Fin 2) : PlanarNormalized w (firstProfile hw R i) := (hg i).2.2.2
  have hax (i : Fin 2) : firstProfile hw R i 0 = 0 := (hn i).1
  have hSum (k : ℝ²) : ContDiff ℝ ∞ (∑ i, k i • firstProfile hw R i) :=
    by
      have H := ContDiff.sum (s := (Finset.univ : Finset (Fin 2))) (fun i _ ↦ (hs i).const_smul (k i))
      rw [show (∑ i, k i • firstProfile hw R i) = (fun x ↦ ∑ i, k i • firstProfile hw R i x) from
        funext (fun x ↦ Finset.sum_apply x _ _)]
      exact H
  refine ⟨?_,?_,?_,?_⟩
  · exact ((core_smooth w hw).comp (contDiff_fst.snd.prodMk contDiff_snd)).neg.add
      (ContDiff.sum (fun i _ ↦
        (Complex.ofRealCLM.contDiff.comp ((EuclideanSpace.proj i).contDiff.comp contDiff_fst.fst)).mul
          ((hs i).comp contDiff_snd)))
  · intro k b
    simp [firstCorrection,corePhase,vortex,hax]
  · intro k b
    change phaseMoment w (firstCorrection hw R k b) = 0
    have H : firstCorrection hw R k b = (∑ i, k i • firstProfile hw R i) - corePhase w b := by
      funext y
      simp [firstCorrection,sub_eq_add_neg,add_comm,Complex.real_smul]
    rw [H, phaseMoment_sub hw (hSum k).continuous (core_slice_smooth hw b).continuous,core_phaseMoment,sub_zero]
    rw [Fin.sum_univ_two, phaseMoment_add hw ((hs 0).continuous.const_smul _) ((hs 1).continuous.const_smul _),
      phaseMoment_smul,phaseMoment_smul,(hn 0).2,(hn 1).2]
    simp
  · intro k b y hy
    have H : firstCorrection hw R k b = (∑ i, k i • firstProfile hw R i) - corePhase w b := by
      funext y
      simp [firstCorrection,sub_eq_add_neg,add_comm,Complex.real_smul]
    rw [H,linearizedOp_sub_of_smooth (hSum k) (core_slice_smooth hw b),op_sum Finset.univ (fun i ↦ k i • firstProfile hw R i) (fun i ↦ (hs i).const_smul (k i)),
      solvable_decompose hw hR]
    have hi (i : Fin 2) : GLSolvability.linearizedOp w (k i • firstProfile hw R i) y =
        -((k i : ℂ) * solvableSource w R (leadingSource w R (EuclideanSpace.single i 1) 0) y) := by
      rw [GLSolvability.linearizedOp_smul ((hs i).contDiffAt.of_le (by simp)), (hg i).2.1, he i,
        Matching.cutoff_one (by linarith) hy]
      simp [Complex.real_smul]
    simp_rw [hi, Finset.sum_neg_distrib]
    ring

end GPFilament
