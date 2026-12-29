/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.LeadingProfileTailSplit
import all GPFilament.Planar.InverseNormal
import all GLSolvability.Proof.Fourier.LowModes
import GLSolvability.Preliminaries.Analysis.InnerProductSpace.Harmonic.Gradient

@[expose] public noncomputable section

open MeasureTheory Set Filter Function InnerProductSpace
open scoped Real ContDiff InnerProductSpace Laplacian Topology Matrix

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace LeadingProfile

theorem op_even {w : ℝ → ℝ} {f : ℝ² → ℂ} (hf : Function.Even f) :
    Function.Even (GLSolvability.linearizedOp w f) := by
  intro y
  have he : (fun x : ℝ² ↦ f (0 + (-1:ℝ) • x)) = f := by
    funext x
    simpa only [zero_add,neg_one_smul] using hf x
  have H := laplacian_comp_add_smul f 0 (-1:ℝ) y
  rw [he] at H
  have hL : Δ f (-y) = Δ f y := by simpa using H.symm
  simp only [GLSolvability.linearizedOp,hL,hf y,vortex_odd,norm_neg,inner_neg_left,
    Complex.ofReal_neg, mul_neg,neg_mul,neg_neg]

theorem leading_even {w : ℝ → ℝ} (hw : IsVortexProfile w) (R : ℝ) (k : ℝ²) :
    Function.Even (leadingSource w R k 0) := by
  have hp (y : ℝ²) : leadingPhase k 0 (-y) = -leadingPhase k 0 y := by
    simp [leadingPhase, cutoff_even]
  have he : Function.Even (fun y ↦ Complex.I * (leadingPhase k 0 y : ℂ) * vortex w y) := by
    intro y
    simp only [hp,Complex.ofReal_neg,vortex_eq,vortex_odd,mul_neg,neg_mul,neg_neg]
  intro y
  unfold leadingSource
  rw [op_even he y]
  simp only [vortex_eq, fderiv_vortex_even hw]

theorem globalProject_even {w : ℝ → ℝ} (hw : IsVortexProfile w) {h : ℝ² → ℂ} (he : Function.Even h) :
    Function.Even (globalProject w h) := by
  intro y
  simp only [globalProject,Pi.sub_apply,dualField,dualCutoff,cutoff_even,he y,vortex_eq,
    fderiv_vortex_even hw]

theorem phaseMean_even {w : ℝ → ℝ} {f : ℝ² → ℂ} (hf : Function.Even f) {r : ℝ} :
    phaseMean w f r = 0 := by
  let g (t : ℝ) := (GLSolvability.psi w f (EuclideanSpace.polar r t)).re
  have hp : Function.Periodic g (2*π) := fun t ↦
    congrArg Complex.re (GLSolvability.periodic_polar (GLSolvability.psi w f) r t)
  have he (t : ℝ) : g (t + π) = -g t := by
    have H : EuclideanSpace.polar r (t+π) = -EuclideanSpace.polar r t := by
      ext i
      fin_cases i <;> simp [EuclideanSpace.polar, Real.cos_add_pi, Real.sin_add_pi]
    simp only [g, H, GLSolvability.psi, hf (EuclideanSpace.polar r t), vortex_odd, mul_neg, div_neg, Complex.neg_re]
  have h : (∫ t in (0:ℝ)..2*π, g t) = -(∫ t in (0:ℝ)..2*π, g t) := by
    calc
      _ = ∫ t in π..π+2*π, g t := by
        simpa only [zero_add] using hp.intervalIntegral_add_eq 0 π
      _ = ∫ t in (0:ℝ)..2*π, g (t+π) := by
        simpa only [zero_add, add_comm (2*π) π] using (intervalIntegral.integral_comp_add_right g π (a := 0) (b := 2*π)).symm
      _ = _ := by simp_rw [he, intervalIntegral.integral_neg]
  change (2*π)⁻¹ * (∫ t in (0:ℝ)..2*π, g t) = 0
  rw [show (∫ t in (0:ℝ)..2*π, g t) = 0 by linarith, mul_zero]

theorem phaseMoment_even {w : ℝ → ℝ} {f : ℝ² → ℂ} (hf : Function.Even f) :
    phaseMoment w f = 0 := by
  let p (x : ℝ²) := ⟪f x, phaseField w x⟫_ℝ
  let P := (Metric.ball (0:ℝ²) 2).indicator p
  have hP (x : ℝ²) : P (-x) = -P x := by
    have hp : p (-x) = -p x := by
      simp only [p, hf x, phaseField, vortex_odd, mul_neg, inner_neg_right]
    have he : -x ∈ Metric.ball (0:ℝ²) 2 ↔ x ∈ Metric.ball (0:ℝ²) 2 := by simp
    dsimp only [P]
    by_cases h : x ∈ Metric.ball (0:ℝ²) 2
    · rw [indicator_of_mem (he.mpr h), indicator_of_mem h,hp]
    · rw [indicator_of_notMem (fun hn ↦ h (he.mp hn)), indicator_of_notMem h,neg_zero]
  have H := (Measure.measurePreserving_neg (volume : Measure ℝ²)).integral_comp'
    (f := MeasurableEquiv.neg ℝ²) P
  change (∫ y : ℝ², P (-y)) = ∫ y : ℝ², P y at H
  simp_rw [hP,integral_neg] at H
  change ∫ y in Metric.ball 0 2, p y = 0
  rw [← integral_indicator Metric.isOpen_ball.measurableSet]
  change (∫ y, P y) = 0
  linarith

theorem compact_lowGrowth {w : ℝ → ℝ} (hw : IsVortexProfile w) {f : ℝ² → ℂ}
    (hf : ContDiff ℝ ∞ f) (hf' : HasCompactSupport f) : HasLowGrowth w f := by
  let K := tsupport f ∩ {y : ℝ² | 1 ≤ ‖y‖}
  have hK : IsCompact K := hf'.inter_right (isClosed_le continuous_const continuous_norm)
  have hU : K ⊆ ({0}ᶜ : Set ℝ²) := fun y hy ↦
    mem_compl_singleton_iff.mpr (norm_pos_iff.mp (zero_lt_one.trans_le hy.2))
  have hc : ContinuousOn (GLSolvability.psi w f) K :=
    (contDiffOn_psi_smooth hw hf).continuousOn.mono hU
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hc
  let A := max 0 B
  have hA : 0 ≤ A := le_max_left ..
  refine ⟨A,fun y hy ↦ ?_⟩
  have h : ‖GLSolvability.psi w f y‖ ≤ A := by
    by_cases hz : y ∈ tsupport f
    · exact (hB y ⟨hz,hy⟩).trans (le_max_right ..)
    · have he : f y = 0 := notMem_support.mp (fun h ↦ hz (subset_tsupport _ h))
      simpa [GLSolvability.psi, he] using hA
  exact ⟨(Complex.abs_re_le_norm _ |>.trans h).trans (le_mul_of_one_le_right hA hy),
    (Complex.abs_im_le_norm _).trans h⟩

theorem cutoff_tail_inverse_split {w : ℝ → ℝ} (hw : IsVortexProfile w) {R : ℝ} (hR : 8 ≤ R) (i : Fin 2) :
    let k : ℝ² := EuclideanSpace.single i 1
    let τ := tailField w k
    let C (y : ℝ²) := (matchingCutoff R y : ℂ)
    let T (y : ℝ²) := C y * τ y
    let f (y : ℝ²) := -C y * tailRemainder w R k y
    let g (y : ℝ²) := -(GLSolvability.linearizedOp w T y - C y * GLSolvability.linearizedOp w τ y)
    ∃ (F G : planarSource), (F : ℝ² → ℂ) = globalProject w f ∧ (G : ℝ² → ℂ) = globalProject w g ∧
      GLSolvability.SatisfiesOrthogonality w F ∧ GLSolvability.SatisfiesOrthogonality w G ∧
      (∀ r > 0, phaseMean w F r = 0) ∧ firstProfile hw R i =
        T + normalizedLowInverse hw F + normalizedLowInverse hw G := by
  dsimp only
  let k : ℝ² := EuclideanSpace.single i 1
  let τ := tailField w k
  let C (y : ℝ²) := (matchingCutoff R y : ℂ)
  let T (y : ℝ²) := C y * τ y
  let f (y : ℝ²) := -C y * tailRemainder w R k y
  let g (y : ℝ²) := -(GLSolvability.linearizedOp w T y - C y * GLSolvability.linearizedOp w τ y)
  have hC : ContDiff ℝ ∞ C := Complex.ofRealCLM.contDiff.comp (Matching.cutoff_smooth R)
  have hC' : HasCompactSupport C := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℝ²) (15/16*R)) ?_
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! h
    exact hy (by simp [C,Matching.cutoff_zero (by linarith : 0 < R) h.le])
  have hsτ := tailField_smooth hw k
  have hsT : ContDiff ℝ ∞ T := hC.mul hsτ
  have hcT : HasCompactSupport T := hC'.mono (fun y hy hz ↦ hy (by simp [T,hz]))
  have hf : ContDiff ℝ ∞ f := hC.neg.mul (tailRemainder_smooth hw R k)
  have hf' : HasCompactSupport f := hC'.mono (fun y hy hz ↦ hy (by simp [f,hz]))
  have hg : ContDiff ℝ ∞ g := ((op_smooth hw hsT).sub (hC.mul (op_smooth hw hsτ))).neg
  have hg' : HasCompactSupport g := ((op_compact (w := w) hcT).sub
    (hC'.mono (fun y hy hz ↦ hy (by simp [hz])))).neg
  have hFe : Function.Even f := by
    intro y
    simp only [f,C,matchingCutoff,norm_neg,tailRemainder,op_even (tailField_even w k) y,leading_even hw R k y]
  have hTe : Function.Even T := by intro y; simp only [T,C, matchingCutoff,norm_neg, τ, tailField_even]
  let F : planarSource := ⟨globalProject w f,
    ⟨hf.sub (dualField_smooth hw _), hf'.sub (dualField_compact w _)⟩⟩
  let G : planarSource := ⟨globalProject w g,
    ⟨hg.sub (dualField_smooth hw _), hg'.sub (dualField_compact w _)⟩⟩
  let O : planarSource := ⟨GLSolvability.linearizedOp w T, ⟨op_smooth hw hsT,op_compact hcT⟩⟩
  have hT : normalizedLowInverse hw O = T := by
    apply (normalizedLowInverse_spec hw O).unique hw
    exact ⟨hsT,fun _ ↦ rfl,compact_lowGrowth hw hsT hcT,
      by simp [T, τ, tailField_zero w k (by simp : ‖(0:ℝ²)‖ ≤ 1),phaseMoment_even hTe, PlanarNormalized]⟩
  refine ⟨F,G,rfl,rfl,globalProject_orthogonal hw hf.continuous hf',
    globalProject_orthogonal hw hg.continuous hg',fun _ _ ↦ phaseMean_even (globalProject_even hw hFe),?_⟩
  obtain ⟨q,hq,hq'⟩ := firstProfile_spec hw hR i
  have he : q = O + F + G := by
    apply Subtype.ext
    have H := cutoff_tailField_split hw hR k
    change (fun y ↦ -C y * solvableSource w R (leadingSource w R k 0) y) = _ at H
    exact (funext hq').trans H
  have H := hq.unique hw (normalizedLowInverse_spec hw q)
  rw [he,map_add,map_add,hT] at H
  exact H

end LeadingProfile
end GPFilament
