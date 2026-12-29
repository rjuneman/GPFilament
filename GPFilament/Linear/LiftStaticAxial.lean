/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Geometry.Coordinates
import GPFilament.Linear.ExteriorPullback
import GPFilament.Linear.MovingCalculus
import GPFilament.Linear.RegionalGeometry

/-! # Integration by parts for the horizontal tube derivative -/

@[expose] public noncomputable section

open Set Metric Function MeasureTheory Filter
open scoped ContDiff Topology

namespace GPFilament.LiftStatic

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem angular_integral_zero {f : ℝ² → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) : ∫ y, angularDeriv f y = 0 := by
  let e (i : Fin 2) : ℝ² := EuclideanSpace.single i 1
  let b₀ (y : ℝ²) : ℝ := -(y 1)
  let b₁ (y : ℝ²) : ℝ := y 0
  have hb₀ : ContDiff ℝ ∞ b₀ := (EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ).contDiff.neg
  have hb₁ : ContDiff ℝ ∞ b₁ := (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).contDiff
  have hpart (i : Fin 2) (b : ℝ² → ℝ) (hb : ContDiff ℝ ∞ b)
      (hz : ∀ y, fderiv ℝ b y (e i) = 0) :
      Integrable (fun y ↦ b y * fderiv ℝ f y (e i)) ∧
        ∫ y, b y * fderiv ℝ f y (e i) = 0 := by
    have hc : Continuous (fun y ↦ b y * fderiv ℝ f y (e i)) :=
      hb.continuous.mul ((hf.continuous_fderiv (by simp)).clm_apply continuous_const)
    have hcomp : HasCompactSupport (fun y ↦ b y * fderiv ℝ f y (e i)) :=
      (HasCompactSupport.of_support_subset_isCompact (hs.fderiv (𝕜 := ℝ))
        (fun y hy ↦ subset_closure (fun hz ↦ hy (by simp [hz])))).mul_left
    have hI := hc.integrable_of_hasCompactSupport (μ := volume) hcomp
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := e i)
      (f := b) (g := f) (by simp only [hz,zero_mul]; exact integrable_zero _ _ _)
      hI ((hb.continuous.mul hf.continuous).integrable_of_hasCompactSupport hs.mul_left)
      (fun x _ ↦ hb.differentiable (by simp) x) (fun x _ ↦ hf.differentiable (by simp) x)
    refine ⟨hI,?_⟩
    simpa only [hz,zero_mul,integral_zero,neg_zero] using h
  have hz₀ (y : ℝ²) : fderiv ℝ b₀ y (e 0) = 0 := by
    change fderiv ℝ (fun y : ℝ² ↦ -(EuclideanSpace.proj (1 : Fin 2) y)) y (e 0) = 0
    rw [fderiv_fun_neg,
      ContinuousLinearMap.fderiv]
    simp [e,EuclideanSpace.single]
  have hz₁ (y : ℝ²) : fderiv ℝ b₁ y (e 1) = 0 := by
    change fderiv ℝ (EuclideanSpace.proj (0 : Fin 2)) y (e 1) = 0
    rw [ContinuousLinearMap.fderiv]
    simp [e,EuclideanSpace.single]
  have he (y : ℝ²) : angularDeriv f y =
      b₀ y * fderiv ℝ f y (e 0) + b₁ y * fderiv ℝ f y (e 1) := by
    have hy : (!₂[-y 1,y 0] : ℝ²) = b₀ y • e 0 + b₁ y • e 1 := by
      ext k
      fin_cases k <;> simp [e,b₀,b₁]
    unfold angularDeriv
    rw [hy,map_add,map_smul,map_smul]
    rfl
  simp_rw [he]
  rw [integral_add (hpart 0 b₀ hb₀ hz₀).1 (hpart 1 b₁ hb₁ hz₁).1,
    (hpart 0 b₀ hb₀ hz₀).2,(hpart 1 b₁ hb₁ hz₁).2,add_zero]

theorem axial_integral_zero {L r R : ℝ} (hL : 0 < L) (hr : r < R) {e₁ e₂ : ℝ → ℝ³}
    {f : ℝ → ℝ² → ℝ} (hf : ContDiff ℝ ∞ (uncurry f))
    (hp : ∀ y, Periodic (fun s ↦ f s y) L)
    (hs : ∀ s y, r ≤ ‖y‖ → f s y = 0) :
    (∫ s in (0 : ℝ)..L, ∫ y in ball 0 R, horizontalDeriv e₁ e₂ f s y) = 0 := by
  let D := ball (0 : ℝ²) R
  let F (s : ℝ) (y : ℝ²) := deriv (fun u ↦ f u y) s
  have hslice (s : ℝ) : ContDiff ℝ ∞ (f s) :=
    hf.comp (contDiff_prodMk_right s)
  have hc : Continuous (uncurry F) := by
    have hF (p : ℝ × ℝ²) : F p.1 p.2 = fderiv ℝ (uncurry f) p (1,0) := by
      have h := (hf.differentiable (by simp) p).hasFDerivAt
      have hpair : HasDerivAt (fun s : ℝ ↦ (s,p.2)) (1,0) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      exact (h.comp_hasDerivAt p.1 hpair).deriv
    simp_rw [show uncurry F = (fun p ↦ fderiv ℝ (uncurry f) p (1,0)) from funext hF]
    exact (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hg (s : ℝ) : Continuous (angularDeriv (f s)) := by
    unfold angularDeriv
    apply ((hslice s).continuous_fderiv (by simp)).clm_apply
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ by
      fin_cases j
      · exact (EuclideanSpace.proj (1 : Fin 2)).continuous.neg
      · exact (EuclideanSpace.proj (0 : Fin 2)).continuous)
  have hI (s : ℝ) : IntegrableOn (F s) D :=
    ((hc.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hgI (s : ℝ) : IntegrableOn (angularDeriv (f s)) D :=
    ((hg s).continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hangular (s : ℝ) : (∫ y in D, angularDeriv (f s) y) = 0 := by
    have hcompact : HasCompactSupport (f s) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ²) r)
        (fun y hy ↦ mem_closedBall_zero_iff.mpr (le_of_not_gt fun h ↦ hy (hs s y h.le)))
    have hz : ∀ y ∉ D, angularDeriv (f s) y = 0 := by
      intro y hy
      have hR' : R ≤ ‖y‖ := le_of_not_gt fun h ↦ hy (mem_ball_zero_iff.mpr h)
      have he : f s =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (hr.trans_le hR')] with v hv
        exact hs s v hv.le
      unfold angularDeriv
      rw [he.fderiv_eq,fderiv_zero]; rfl
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz,angular_integral_zero (hslice s) hcompact]
  have hsec (s : ℝ) : (∫ y in D, horizontalDeriv e₁ e₂ f s y) = ∫ y in D, F s y := by
    unfold horizontalDeriv
    change (∫ y in D, F s y - frameConnection e₁ e₂ s * angularDeriv (f s) y) = _
    rw [integral_sub (hI s) ((hgI s).const_mul _),integral_const_mul,hangular,mul_zero,sub_zero]
  have hD : IntegrableOn (uncurry F) (uIoc 0 L ×ˢ D) :=
    (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall _ _))).mono_set
      (prod_mono (by rw [uIoc_of_le hL.le]; exact Ioc_subset_Icc_self) ball_subset_closedBall)
  rw [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict,uIoc_of_le hL.le] at hD
  change (∫ s in (0 : ℝ)..L, ∫ y in D, horizontalDeriv e₁ e₂ f s y) = 0
  simp_rw [hsec]
  rw [intervalIntegral.integral_of_le hL.le,integral_integral_swap hD]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro y _
  rw [← intervalIntegral.integral_of_le hL.le]
  have hfy : ContDiff ℝ ∞ (fun s ↦ f s y) :=
    hf.comp (contDiff_id.prodMk contDiff_const)
  have hd : Continuous (fun s ↦ deriv (fun u ↦ f u y) s) :=
    (hfy.deriv' (n := ∞)).continuous
  rw [intervalIntegral.integral_deriv_eq_sub (fun s _ ↦ hfy.differentiable (by simp) s)
    (hd.intervalIntegrable _ _),show f L y = f 0 y by simpa using hp y 0,sub_self]

end GPFilament.LiftStatic

end
