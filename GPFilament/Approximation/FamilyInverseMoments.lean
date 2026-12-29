/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FamilyInverseSource
import GPFilament.Phase.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Orthogonality under differentiation of a supported family -/

@[expose] public noncomputable section

open Set Metric Function Filter MeasureTheory InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.FamilyInverse

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set X} {R : ℝ}

open SymbolCalculus PhaseKernel

attribute [local instance] Measure.Subtype.measureSpace

theorem SourceFamily.derivative_orthogonal {w : ℝ → ℝ} (hw : IsVortexProfile w)
    (H : SourceFamily (X := X) U R) (hUc : Convex ℝ U) (hU : UniqueDiffOn ℝ U)
    (hH : ∀ v ∈ U, GLSolvability.SatisfiesOrthogonality w (H.source v))
    (a : X) {v : X} (hv : v ∈ U) :
    GLSolvability.SatisfiesOrthogonality w ((H.derivative hU a).source v) := by
  intro j
  let J := closedBall (0:ℝ²) R
  have hJ : IsCompact J := isCompact_closedBall _ _
  have hJm : MeasurableSet J := hJ.isClosed.measurableSet
  let : CompactSpace J := isCompact_iff_compactSpace.mp hJ
  let : IsFiniteMeasure (volume : Measure J) := ⟨by
    rw [Measure.Subtype.volume_univ hJm.nullMeasurableSet]
    exact hJ.measure_lt_top⟩
  let W (y : ℝ²) := fderiv ℝ (GLSolvability.vortex w) y (EuclideanSpace.single j 1)
  let L (y : ℝ²) : ℂ →L[ℝ] ℝ := innerSL ℝ (W y)
  have hcW : Continuous W := (ContinuousLinearMap.apply ℝ ℂ _).continuous.comp
    (hw.toGL.contDiff_vortex.continuous_fderiv (by simp))
  have hcL : Continuous L := (innerSL ℝ (E := ℂ)).continuous.comp hcW
  have he (y : ℝ²) (u : ℂ) : L y u = ⟪u,W y⟫_ℝ := by
    change ⟪W y,u⟫_ℝ = ⟪u,W y⟫_ℝ
    exact real_inner_comm u (W y)
  let M (H' : SourceFamily (X := X) U R) (x : X) (y : ℝ²) := L y (H'.eval x y)
  have hMs (H' : SourceFamily (X := X) U R) {x : X} (hx : x ∈ U) :
      Function.support (M H' x) ⊆ J := by
    intro y hy
    apply mem_closedBall_zero_iff.mpr
    by_contra! h
    exact hy (by simp [M,SourceFamily.eval,H'.support x hx y h.le])
  have hM_int (H' : SourceFamily (X := X) U R) {x : X} (hx : x ∈ U) :
      Integrable (M H' x) :=
    (hcL.clm_apply (PlanarSource.smooth (H'.source x)).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) (hMs H' hx))
  have hM_eq (H' : SourceFamily (X := X) U R) {x : X} (hx : x ∈ U) :
      (∫ y : J, M H' x y) = ∫ y, M H' x y := by
    rw [integral_subtype hJm]
    have hEq : J.indicator (M H' x) = M H' x := indicator_eq_self.mpr (hMs H' hx)
    rw [← integral_indicator hJm,hEq]
  let F (x : X) (y : J) := M H x y
  let D (x : X) (y : J) : X →L[ℝ] ℝ :=
    (L y).comp (fderivWithin ℝ (H.eval · y) U x)
  have hm : MapsTo (fun z : X × J ↦ (z.1,(z.2:ℝ²))) (U ×ˢ univ)
      (U ×ˢ univ) := fun z hz ↦ ⟨hz.1,mem_univ _⟩
  have hmc : Continuous (fun z : X × J ↦ (z.1,(z.2:ℝ²))) :=
    continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  have hc : ContinuousOn (uncurry F) (U ×ˢ univ) :=
    ((hcL.comp (continuous_subtypeVal.comp continuous_snd)).continuousOn.clm_apply
      (H.smooth.continuousOn.comp hmc.continuousOn hm))
  have hd : ContinuousOn (uncurry D) (U ×ˢ univ) :=
    ((hcL.comp (continuous_subtypeVal.comp continuous_snd)).continuousOn.clm_comp
      ((smooth_param hU isOpen_univ (f := H.eval) H.smooth).continuousOn.comp hmc.continuousOn hm))
  have hdiff (x : X) (hx : x ∈ U) (y : J) : HasFDerivWithinAt (F · y) (D x y) U x :=
    (L y).hasFDerivAt.comp_hasFDerivWithinAt x
      (((smooth_section_right (f := H.eval) H.smooth (mem_univ (y:ℝ²))).differentiableOn (by simp) x hx).hasFDerivWithinAt)
  have hInt : HasFDerivWithinAt (fun x ↦ ∫ y : J, F x y) (∫ y : J, D v y) U v := by
    simpa only [inter_univ] using integral_hasFDerivWithinAt (volume : Measure J)
      hUc ((isOpen_univ : IsOpen (univ : Set X))) (F := F) (D := D) (x := v)
      ⟨hv,mem_univ _⟩ (by simpa only [inter_univ] using hc) (by simpa only [inter_univ] using hd)
      (fun x hx y ↦ by simpa only [inter_univ] using hdiff x hx.1 y)
  have hEq : EqOn (fun x ↦ ∫ y : J, F x y) (fun _ ↦ 0) U := by
    intro x hx
    change (∫ y : J, F x y) = (0:ℝ)
    rw [show (∫ y : J, F x y) = ∫ y, M H x y from hM_eq H hx]
    simpa only [M,he,SourceFamily.eval] using (hH x hx j).2
  have hZero : (∫ y : J, D v y) = 0 := by
    rw [← hInt.fderivWithin (hU v hv),fderivWithin_congr hEq (hEq hv)]
    change fderivWithin ℝ (Function.const X (0:ℝ)) U v = 0
    simp
  have hDi : Integrable (D v) := by
    have hh : Continuous (D v) :=
      hd.comp_continuous (continuous_const.prodMk continuous_id) (fun y ↦ ⟨hv,mem_univ y⟩)
    exact hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hA := congrArg (fun A : X →L[ℝ] ℝ ↦ A a) hZero
  rw [ContinuousLinearMap.integral_apply hDi] at hA
  change (∫ y : J, D v y a) = 0 at hA
  have hFinal : (∫ y, M (H.derivative hU a) v y) = 0 := by
    rw [← hM_eq (H.derivative hU a) hv]
    refine (integral_congr_ae (.of_forall fun y ↦ ?_)).trans hA
    change L y ((H.derivative hU a).eval v y) = L y (paramOp U a H.eval v y)
    rw [H.derivative_eval hU a hv]
  exact ⟨by simpa only [M,he,SourceFamily.eval] using hM_int (H.derivative hU a) hv,
    by simpa only [M,he,SourceFamily.eval] using hFinal⟩

theorem SourceFamily.jet_orthogonal {w : ℝ → ℝ} (hw : IsVortexProfile w)
    (H : SourceFamily (X := X) U R) (hUc : Convex ℝ U) (hU : UniqueDiffOn ℝ U)
    (hH : ∀ v ∈ U, GLSolvability.SatisfiesOrthogonality w (H.source v)) (n : ℕ) (u : Fin n → X)
    {v : X} (hv : v ∈ U) :
    GLSolvability.SatisfiesOrthogonality w ((H.jet hU n u).source v) := by
  induction n generalizing H with
  | zero => exact hH v hv
  | succ n ih =>
    exact ih _ (fun x hx ↦ H.derivative_orthogonal hw hUc hU hH _ hx) (Fin.init u)

end GPFilament.FamilyInverse
