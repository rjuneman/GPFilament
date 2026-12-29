/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.Matching
public import GPFilament.Phase.Projection
public import GPFilament.Phase.ResidualRadial

@[expose] public noncomputable section

open MeasureTheory Set Filter Function InnerProductSpace
open scoped ContDiff InnerProductSpace Laplacian Topology Matrix

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- A radial cutoff: `0` for `‖y‖ ≤ 1` and `1` for `‖y‖ ≥ 2`. -/
def phaseCutoff (y : ℝ²) : ℝ := Real.smoothTransition ((‖y‖ ^ 2 - 1) / 3)

/-- The first terms of the regularised relative phase, divided by `ε` (`phasejetfirstimprovement`, `core-phase-scaled-variables`). Here `k` is the normal
curvature and `b` is `log (ℓ/ε) J k` plus the normal part of the finite-part field. -/
def leadingPhase (k b y : ℝ²) : ℝ := phaseCutoff y * ((1 / 2 : ℝ) * (⟪b, y⟫_ℝ - ⟪rotPlane k, y⟫_ℝ * Real.log ‖y‖))

/-- The leading part of the source after core regularisation (`exact-core-source-expansion`), for a curve that satisfies the curve equation with the matching
radius `R`: then `|log ε|` times the normal velocity is `b + c_R J k`. -/
def leadingSource (w : ℝ → ℝ) (R : ℝ) (k b y : ℝ²) : ℂ :=
  GLSolvability.linearizedOp w (fun y ↦ Complex.I * (leadingPhase k b y : ℂ) * vortex w y) y
    - Complex.I * fderiv ℝ (vortex w) y (b + coreConstant w R • rotPlane k) - fderiv ℝ (vortex w) y k

/-- The pure phase that contains the large logarithm of the core (`core-logarithm-splitting`). -/
def corePhase (w : ℝ → ℝ) (b y : ℝ²) : ℂ := Complex.I * (((phaseCutoff y - 1) * ((1 / 2 : ℝ) * ⟪b, y⟫_ℝ) : ℝ) : ℂ) * vortex w y

/-- The compact weight of the dual sources: `1` for `‖y‖ ≤ 1` and `0` for `‖y‖ ≥ 2`. -/
def dualCutoff (y : ℝ²) : ℝ := 1 - phaseCutoff y

/-- The diagonal entry of the Gram matrix `M_tr` of the two translation fields. -/
def dualMass (w : ℝ → ℝ) : ℝ := ∫ y : ℝ², dualCutoff y * ‖fderiv ℝ (vortex w) y (EuclideanSpace.single 0 1)‖ ^ 2

/-- The coefficients `b_j` of a source on the disc of radius `R` (`translationdefectfirstimprovement`), with the smooth cutoff. -/
def dualCoefficients (w : ℝ → ℝ) (R : ℝ) (H : ℝ² → ℂ) : ℝ² :=
  (dualMass w)⁻¹ • !₂[∫ y : ℝ², matchingCutoff R y * ⟪H y, fderiv ℝ (vortex w) y (EuclideanSpace.single 0 1)⟫_ℝ,
    ∫ y : ℝ², matchingCutoff R y * ⟪H y, fderiv ℝ (vortex w) y (EuclideanSpace.single 1 1)⟫_ℝ]

/-- The source without its translation moments. The sum of the paper is the derivative of `W` in the direction of the coefficients. -/
def solvableSource (w : ℝ → ℝ) (R : ℝ) (H : ℝ² → ℂ) (y : ℝ²) : ℂ :=
  H y - (dualCutoff y : ℂ) * fderiv ℝ (vortex w) y (dualCoefficients w R H)

open Classical in
/-- The normalised planar inverse as a map on all functions; it is `0` on functions that are not smooth with compact support. -/
def innerInverse {w : ℝ → ℝ} (hw : IsVortexProfile w) (f : ℝ² → ℂ) : ℝ² → ℂ :=
  if h : f ∈ planarSource then normalizedLowInverse hw ⟨f, h⟩ else 0

/-- The planar profile of the first correction for the curvature `k = e_i`. It depends on the matching radius only. -/
def firstProfile {w : ℝ → ℝ} (hw : IsVortexProfile w) (R : ℝ) (i : Fin 2) : ℝ² → ℂ :=
  innerInverse hw fun y ↦ -(matchingCutoff R y : ℂ) * solvableSource w R (leadingSource w R (EuclideanSpace.single i 1) 0) y

/-- The first inner correction `φ₁` for the leading source: the core phase and the curvature times fixed planar profiles. -/
def firstCorrection {w : ℝ → ℝ} (hw : IsVortexProfile w) (R : ℝ) (k b y : ℝ²) : ℂ :=
  -corePhase w b y + ∑ i, (k i : ℂ) * firstProfile hw R i y

namespace LeadingProfile

theorem cutoff_zero {y : ℝ²} (h : ‖y‖ ≤ 1) : phaseCutoff y = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have H := pow_le_pow_left₀ (norm_nonneg y) h 2
  linarith

theorem cutoff_one {y : ℝ²} (h : 2 ≤ ‖y‖) : phaseCutoff y = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have H := pow_le_pow_left₀ (by norm_num) h 2
  linarith

theorem cutoff_smooth : ContDiff ℝ ∞ phaseCutoff :=
  Real.smoothTransition.contDiff.comp (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)

theorem dual_smooth : ContDiff ℝ ∞ dualCutoff := contDiff_const.sub cutoff_smooth

theorem dual_nonneg (y : ℝ²) : 0 ≤ dualCutoff y :=
  sub_nonneg.mpr (Real.smoothTransition.le_one _)

theorem dual_zero {y : ℝ²} (h : 2 ≤ ‖y‖) : dualCutoff y = 0 := by
  simp [dualCutoff, cutoff_one h]

theorem dual_support : HasCompactSupport dualCutoff :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℝ²) 2) (fun y hy ↦ by
    exact (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact le_of_not_ge (fun h ↦ hy (dual_zero h)))))

theorem cutoff_even (y : ℝ²) : phaseCutoff (-y) = phaseCutoff y := by simp [phaseCutoff]

theorem rot_smooth : ContDiff ℝ ∞ rotPlane := by
  let A : ℝ² →L[ℝ] ℝ² :=
    -((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 1)).comp (EuclideanSpace.proj 1)
      + ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 1 1)).comp (EuclideanSpace.proj 0)
  have he : (A : ℝ² → ℝ²) = rotPlane := by
    funext y
    ext j
    fin_cases j <;> simp [A,rotPlane]
  exact he ▸ A.contDiff

theorem phase_smooth : ContDiff ℝ ∞ (fun p : (ℝ² × ℝ²) × ℝ² ↦ leadingPhase p.1.1 p.1.2 p.2) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p.2 = 0
  · have H : ‖p.2‖ < 1 := by simp [hp]
    refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds H] with q hq
    simp [leadingPhase, cutoff_zero hq.le]
  · have hn : ContDiffAt ℝ ∞ (fun q : (ℝ² × ℝ²) × ℝ² ↦ ‖q.2‖) p :=
      contDiff_snd.contDiffAt.norm ℝ hp
    have hl := hn.log (norm_ne_zero_iff.mpr hp)
    exact (cutoff_smooth.contDiffAt.comp p contDiff_snd.contDiffAt).mul
      (contDiffAt_const.mul ((contDiff_fst.snd.contDiffAt.inner ℝ contDiff_snd.contDiffAt).sub
        (((rot_smooth.comp contDiff_fst.fst).contDiffAt.inner ℝ contDiff_snd.contDiffAt).mul hl)))

theorem core_smooth (w : ℝ → ℝ) (hw : IsVortexProfile w) :
    ContDiff ℝ ∞ (fun p : ℝ² × ℝ² ↦ corePhase w p.1 p.2) := by
  have H : ContDiff ℝ ∞ (fun p : ℝ² × ℝ² ↦ (phaseCutoff p.2 - 1) * ((1/2:ℝ) * ⟪p.1,p.2⟫_ℝ)) :=
    ((cutoff_smooth.comp contDiff_snd).sub contDiff_const).mul
      (contDiff_const.mul (contDiff_fst.inner ℝ contDiff_snd))
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp H)).mul
    (hw.contDiff_vortex.comp contDiff_snd)

theorem source_smooth {w : ℝ → ℝ} (hw : IsVortexProfile w) (R : ℝ) :
    ContDiff ℝ ∞ (fun p : (ℝ² × ℝ²) × ℝ² ↦ leadingSource w R p.1.1 p.1.2 p.2) := by
  let f (p : (ℝ² × ℝ²) × ℝ²) := Complex.I * (leadingPhase p.1.1 p.1.2 p.2 : ℂ) * vortex w p.2
  have hf : ContDiff ℝ ∞ f := (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp phase_smooth)).mul
    (hw.contDiff_vortex.comp contDiff_snd)
  let A : ℝ² →L[ℝ] (ℝ² × ℝ²) × ℝ² := ContinuousLinearMap.inr ℝ (ℝ² × ℝ²) ℝ²
  let B : (((ℝ² × ℝ²) × ℝ²) [×2]→L[ℝ] ℂ) →L[ℝ] ℂ :=
    ∑ i : Fin (Module.finrank ℝ ℝ²),
      ContinuousMultilinearMap.apply ℝ _ _ ![A ((stdOrthonormalBasis ℝ ℝ²) i), A ((stdOrthonormalBasis ℝ ℝ²) i)]
  have hLap (p : (ℝ² × ℝ²) × ℝ²) :
      Δ (fun y ↦ f (p.1,y)) p.2 = B (iteratedFDeriv ℝ 2 f p) := by
    rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    have H := PhaseKernel.affine_iterated (n := 2) (f := f) (S := univ) (U := univ)
      (x := p.2) (PhaseKernel.freezeLeft p.1) uniqueDiffOn_univ uniqueDiffOn_univ
        (fun _ _ ↦ mem_univ _) (mem_univ _) ((hf.of_le (by simp)).contDiffOn)
    rw [iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at H
    change iteratedFDeriv ℝ 2 (fun y ↦ f (p.1,y)) p.2 = _ at H
    change (∑ i, iteratedFDeriv ℝ 2 (fun y ↦ f (p.1,y)) p.2
      ![(stdOrthonormalBasis ℝ ℝ²) i,(stdOrthonormalBasis ℝ ℝ²) i]) = _
    rw [H]
    simp [B,A,ContinuousMultilinearMap.compContinuousLinearMap_apply]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    funext j
    fin_cases j <;> rfl
  have hL : ContDiff ℝ ∞ (fun p : (ℝ² × ℝ²) × ℝ² ↦ Δ (fun y ↦ f (p.1,y)) p.2) := by
    simp_rw [hLap]
    exact B.contDiff.comp (hf.iteratedFDeriv_right (by simp))
  have hW : ContDiff ℝ ∞ (fun p : (ℝ² × ℝ²) × ℝ² ↦ vortex w p.2) :=
    hw.contDiff_vortex.comp contDiff_snd
  have hOp : ContDiff ℝ ∞ (fun p : (ℝ² × ℝ²) × ℝ² ↦
      GLSolvability.linearizedOp w (fun y ↦ f (p.1,y)) p.2) := by
    unfold GLSolvability.linearizedOp
    exact (hL.add ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (hW.norm_sq ℝ))).mul hf)).sub
      ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hW.inner ℝ hf))).mul hW)
  have hD : ContDiff ℝ ∞ (fun p : (ℝ² × ℝ²) × ℝ² ↦ fderiv ℝ (vortex w) p.2) :=
    (hw.contDiff_vortex.fderiv_right (by simp)).comp contDiff_snd
  have hv : ContDiff ℝ ∞ (fun p : (ℝ² × ℝ²) × ℝ² ↦
      p.1.2 + coreConstant w R • rotPlane p.1.1) :=
    contDiff_fst.snd.add ((rot_smooth.comp contDiff_fst.fst).const_smul _)
  exact (hOp.sub (contDiff_const.mul (hD.clm_apply hv))).sub (hD.clm_apply contDiff_fst.fst)

theorem source_slice_smooth {w : ℝ → ℝ} (hw : IsVortexProfile w) (R : ℝ) (k b : ℝ²) :
    ContDiff ℝ ∞ (leadingSource w R k b) := by
  have H := (source_smooth hw R).comp (PhaseKernel.freezeLeft (J := ℝ²) (k,b)).contDiff
  exact H

end LeadingProfile
end GPFilament
