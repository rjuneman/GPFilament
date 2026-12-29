/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.Source
public import GLSolvability.Statements.LinearizedOp
import GLSolvability.Preliminaries.Analysis.InnerProductSpace.LogPotentialHolder
import GLSolvability.Preliminaries.Analysis.InnerProductSpace.Harmonic.Gradient
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! # Elliptic regularity in the core of the planar inverse -/

@[expose] public section

open MeasureTheory Set Function Metric Filter InnerProductSpace
open scoped ContDiff Convolution Topology Laplacian InnerProductSpace NNReal

set_option autoImplicit false

noncomputable section

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

private def logGradKernel (x : ℝ²) : ℝ² := (‖x‖ ^ 2)⁻¹ • x

private theorem logGradKernel_locallyIntegrable : LocallyIntegrable logGradKernel volume := by
  refine locallyIntegrable_of_norm_le_rpow (μ := volume) (C := 1) (α := 1)
    (by simp) (by simp)
    (.of_forall fun x => ?_) ?_
  · by_cases hx : x = 0
    · simp [hx, logGradKernel]
    · have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
      rw [logGradKernel, norm_smul, Real.norm_of_nonneg (by positivity), one_mul, Real.rpow_neg_one]
      exact le_of_eq (by field_simp [hp.ne'])
  · unfold logGradKernel
    exact (((continuous_norm.pow 2).measurable.inv).smul measurable_id).aestronglyMeasurable

private theorem contDiff_logPotentialGrad {g : ℝ² → ℝ} {n : ℕ} (hg : ContDiff ℝ n g)
    (hc : HasCompactSupport g) : ContDiff ℝ n (logPotentialGrad g) := by
  let L : ℝ →L[ℝ] ℝ² →L[ℝ] ℝ² := ContinuousLinearMap.lsmul ℝ ℝ
  have h := hc.contDiff_convolution_right (L.flip) logGradKernel_locallyIntegrable hg
  rw [convolution_flip L] at h
  have he : logPotentialGrad g = fun x => (2 * Real.pi)⁻¹ • (g ⋆[L, volume] logGradKernel) x := by
    funext x
    simp [logPotentialGrad, convolution, L, logGradKernel, div_eq_mul_inv, smul_smul, mul_comm]
  rw [he]
  exact (contDiff_const (c := (2 * Real.pi)⁻¹)).smul h

private theorem harmonic_smooth {u : ℝ² → ℝ} {x : ℝ²} (hu : HarmonicAt u x) :
    ContDiffAt ℝ ∞ u x := by
  let e := Complex.orthonormalBasisOneI.repr
  have h : HarmonicAt (u ∘ e) (e.symm x) := HarmonicAt.comp_linearIsometryEquiv e (by simpa using hu)
  have hc : ContDiffAt ℝ ∞ ((u ∘ e) ∘ e.symm) x :=
    (HarmonicAt.analyticAt h).contDiffAt.comp x e.symm.contDiff.contDiffAt
  have he : (u ∘ e) ∘ e.symm = u := by
    funext y
    exact congrArg u (e.apply_symm_apply y)
  rwa [he] at hc

private theorem contDiff_succ_of_laplacian_real {u g : ℝ² → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hu : ContDiff ℝ 2 u) (hg : ContDiff ℝ n g) (he : Δ u = g) : ContDiff ℝ (n + 1 : ℕ) u := by
  rw [contDiff_iff_contDiffAt]
  intro x
  let χ : ContDiffBump x := ⟨1, 2, by norm_num, by norm_num⟩
  let f : ℝ² → ℝ := χ * g
  have hf : ContDiff ℝ n f := χ.contDiff.mul hg
  have hf₁ := hf.of_le (show (1 : ℕ∞ω) ≤ n by exact_mod_cast hn)
  have hc : HasCompactSupport f := χ.hasCompactSupport.mul_right
  obtain ⟨A, hA⟩ := hc.exists_bound_of_continuous hf.continuous
  obtain ⟨R, hR⟩ := hc.isBounded.exists_norm_le
  have hs : support f ⊆ closedBall 0 R := fun y hy =>
    mem_closedBall_zero_iff.mpr (hR y (subset_tsupport f hy))
  have hm := hf.continuous.aestronglyMeasurable (μ := volume)
  have hb : ∀ y, |f y| ≤ A := fun y => by simpa only [Real.norm_eq_abs] using hA y
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hf₁ one_ne_zero
  have hP := contDiffAt_logPotential_of_holderOnWith hm hb hs (by norm_num : (0 : ℝ≥0) < 1)
    (hK.holderWith.holderOnWith (s := ball x 1))
  have hP' : ContDiff ℝ (n + 1 : ℕ) (logPotential f) := by
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨(contDiff_logPotential hm hb hs).differentiable (by simp), by simp, ?_⟩
    have hfd : fderiv ℝ (logPotential f) = fun y => toDual ℝ ℝ² (logPotentialGrad f y) :=
      funext fun y => (hasGradientAt_logPotential hm hb hs y).hasFDerivAt.fderiv
    rw [hfd]
    exact (toDual ℝ ℝ²).contDiff.comp (contDiff_logPotentialGrad hf hc)
  let v := u - logPotential f
  have hv : HarmonicAt v x := by
    refine ⟨hu.contDiffAt.sub (hP x (mem_ball_self one_pos)).1, ?_⟩
    filter_upwards [ball_mem_nhds x one_pos] with y hy
    rw [show Δ v y = Δ u y - Δ (logPotential f) y from
      hu.contDiffAt.laplacian_sub (hP y hy).1, he, (hP y hy).2]
    have hχ := χ.one_of_mem_closedBall (ball_subset_closedBall hy)
    simp [f, hχ]
  have h := ((harmonic_smooth hv).of_le (show ((n + 1 : ℕ) : ℕ∞ω) ≤ ∞ by simp)).add hP'.contDiffAt
  have hev : (fun y => v y + logPotential f y) = u := by
    funext y
    exact sub_add_cancel (u y) (logPotential f y)
  rwa [hev] at h

/-- Smooth right-hand sides and coefficients bootstrap a (C^2) planar solution. -/
theorem contDiff_of_laplacian_add_apply {u f : ℝ² → ℂ} {Q : ℝ² → ℂ →L[ℝ] ℂ}
    (hu : ContDiff ℝ 2 u) (hf : ContDiff ℝ ∞ f) (hQ : ContDiff ℝ ∞ Q)
    (he : ∀ x, Δ u x + Q x (u x) = f x) : ContDiff ℝ ∞ u := by
  have h : ∀ n : ℕ, ContDiff ℝ (n + 2 : ℕ) u := by
    intro n
    induction n with
    | zero => simpa using hu
    | succ n ih =>
      let g := fun x => f x - Q x (u x)
      have hg : ContDiff ℝ (n + 2 : ℕ) g :=
        (hf.of_le (by simp)).sub ((hQ.of_le (by simp)).clm_apply ih)
      have hΔ : Δ u = g := funext fun x => eq_sub_of_add_eq (he x)
      have hre : Δ (Complex.reCLM ∘ u) = Complex.reCLM ∘ g := by
        funext x
        rw [hu.contDiffAt.laplacian_CLM_comp_left, hΔ]
      have him : Δ (Complex.imCLM ∘ u) = Complex.imCLM ∘ g := by
        funext x
        rw [hu.contDiffAt.laplacian_CLM_comp_left, hΔ]
      have hn : 1 ≤ n + 2 := by omega
      have h₁ := contDiff_succ_of_laplacian_real hn (Complex.reCLM.contDiff.comp hu)
        (Complex.reCLM.contDiff.comp hg) hre
      have h₂ := contDiff_succ_of_laplacian_real hn (Complex.imCLM.contDiff.comp hu)
        (Complex.imCLM.contDiff.comp hg) him
      have hsum : u = fun x => ((Complex.reCLM ∘ u) x : ℂ) + ((Complex.imCLM ∘ u) x : ℂ) * Complex.I := by
        funext x
        exact (Complex.re_add_im (u x)).symm
      rw [hsum]
      exact (Complex.ofRealCLM.contDiff.comp h₁).add
        ((Complex.ofRealCLM.contDiff.comp h₂).mul contDiff_const)
  exact contDiff_infty.mpr fun n => (h n).of_le (by exact_mod_cast Nat.le_add_right n 2)

/-- The multiplication operator in the zeroth order term of the linearized equation. -/
def linearizedPotential (w : ℝ → ℝ) (x : ℝ²) : ℂ →L[ℝ] ℂ :=
  (1 - ‖GLSolvability.vortex w x‖ ^ 2) • ContinuousLinearMap.id ℝ ℂ -
    (2 : ℝ) • (innerSL ℝ (GLSolvability.vortex w x)).smulRight (GLSolvability.vortex w x)

theorem linearizedOp_eq {w : ℝ → ℝ} (u : ℝ² → ℂ) (x : ℝ²) :
    GLSolvability.linearizedOp w u x = Δ u x + linearizedPotential w x (u x) := by
  simp [GLSolvability.linearizedOp, linearizedPotential, Complex.real_smul]
  ring

theorem contDiff_linearizedPotential {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ContDiff ℝ ∞ (linearizedPotential w) := by
  unfold linearizedPotential
  have hW := hw.toGL.contDiff_vortex
  exact ((contDiff_const.sub (hW.norm_sq ℝ)).smul contDiff_const).sub
    ((contDiff_const (c := (2 : ℝ))).smul (((innerSL ℝ).contDiff.comp hW).smulRight hW))

/-- A (C^2) solution with smooth forcing is smooth, including at the origin. -/
theorem contDiff_of_linearizedOp {w : ℝ → ℝ} (hw : IsVortexProfile w) {u f : ℝ² → ℂ}
    (hu : ContDiff ℝ 2 u) (hf : ContDiff ℝ ∞ f)
    (he : ∀ x, GLSolvability.linearizedOp w u x = f x) : ContDiff ℝ ∞ u :=
  contDiff_of_laplacian_add_apply hu hf (contDiff_linearizedPotential hw)
    (fun x => (linearizedOp_eq u x).symm.trans (he x))

end GPFilament
