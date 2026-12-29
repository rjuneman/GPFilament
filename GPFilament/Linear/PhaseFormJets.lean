/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.PhaseFormData
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Logarithmic derivatives on the nonvanishing set -/

@[expose] public noncomputable section

open MeasureTheory Set Function Filter InnerProductSpace
open scoped ContDiff Laplacian ComplexConjugate Topology

namespace GPFilament.PhaseForm

open Moving

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e" => fun i : Fin 3 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ³)

abbrev densityWeight (V : ℝ³ → ℂ) (x : ℝ³) : ℝ := ‖V x‖ ^ 2

def logJet (V : ℝ³ → ℂ) (i : Fin 3) (x : ℝ³) : ℂ := dx i V x / V x

def logTime (T : ℝ) (V : ℝ³ → ℝ → ℂ) (x : ℝ³) (t : ℝ) : ℂ := dt T V x t / V x t

theorem real_div (v z : ℂ) : (z / v).re = ⟪v,z⟫_ℝ / ‖v‖^2 := by
  rw [Complex.div_re,← Complex.normSq_eq_norm_sq,real_inner_complex]
  ring

theorem imag_div (v z : ℂ) : (z / v).im = ⟪Complex.I * v,z⟫_ℝ / ‖v‖^2 := by
  rw [Complex.div_im,← Complex.normSq_eq_norm_sq,real_inner_complex]
  simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]
  ring

theorem modulus_eq (V : ℝ³ → ℂ) (i : Fin 3) (x : ℝ³) :
    modulusSlope V x (e i) = (logJet V i x).re := (real_div _ _).symm

theorem phase_eq (V : ℝ³ → ℂ) (i : Fin 3) (x : ℝ³) :
    phaseSlope V x (e i) = (logJet V i x).im := (imag_div _ _).symm

theorem inner_basis (v : ℝ³) (i : Fin 3) : ⟪v,e i⟫_ℝ = v i := by
  change ⟪v,EuclideanSpace.single i (1 : ℝ)⟫_ℝ = v i
  rw [real_inner_comm, ← EuclideanSpace.basisFun_apply]
  exact (EuclideanSpace.basisFun (Fin 3) ℝ).repr_apply_apply v i |>.symm

theorem drift_eq (c : ℝ) (V : ℝ³ → ℂ) (Y : ℝ³ → ℝ³) (i : Fin 3) (x : ℝ³) :
    phaseDrift c V Y x (e i) = 2 * (logJet V i x).im - c * Y x i := by
  rw [phaseDrift,phase_eq,inner_basis]

theorem smooth_divAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℂ} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (hx : g x ≠ 0) :
    ContDiffAt ℝ ∞ (fun x ↦ f x / g x) x := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.fun_inv hx)

theorem smoothAt_logJet {V : ℝ³ → ℂ} (hV : ContDiff ℝ ∞ V) {x : ℝ³} (hx : V x ≠ 0) (i : Fin 3) :
    ContDiffAt ℝ ∞ (logJet V i) x := smooth_divAt (smooth_dx hV i).contDiffAt hV.contDiffAt hx

theorem smoothAt_quotient {V h : ℝ³ → ℂ} (hV : ContDiff ℝ ∞ V) (hh : ContDiff ℝ ∞ h)
    {x : ℝ³} (hx : V x ≠ 0) : ContDiffAt ℝ ∞ (quotient V h) x :=
  smooth_divAt hh.contDiffAt (contDiffAt_const.mul hV.contDiffAt) (mul_ne_zero Complex.I_ne_zero hx)

theorem dx_mul_at {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] {f g : ℝ³ → E} {x : ℝ³}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    dx i (fun y ↦ f y * g y) x = f x * dx i g x + dx i f x * g x := by
  have hd := hf.hasFDerivAt.mul' hg.hasFDerivAt
  change HasFDerivAt (fun y ↦ f y * g y) _ x at hd
  rw [dx,hd.fderiv]
  rfl

theorem dx_re_at {f : ℝ³ → ℂ} {x : ℝ³} (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    dx i (fun y ↦ (f y).re) x = (dx i f x).re :=
  congrArg (fun A : ℝ³ →L[ℝ] ℝ ↦ A (e i)) (Complex.reCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv

theorem dx_im_at {f : ℝ³ → ℂ} {x : ℝ³} (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    dx i (fun y ↦ (f y).im) x = (dx i f x).im :=
  congrArg (fun A : ℝ³ →L[ℝ] ℝ ↦ A (e i)) (Complex.imCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv

theorem dx_inner_at {f g : ℝ³ → ℂ} {x : ℝ³}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    dx i (fun y ↦ ⟪f y,g y⟫_ℝ) x = ⟪f x,dx i g x⟫_ℝ + ⟪dx i f x,g x⟫_ℝ :=
  fderiv_inner_apply ℝ hf hg (e i)

theorem dx_weight_real {V : ℝ³ → ℂ} {x : ℝ³} (hV : DifferentiableAt ℝ V x) (i : Fin 3) :
    dx i (densityWeight V) x = 2 * ⟪V x,dx i V x⟫_ℝ := by
  have he : densityWeight V = fun y ↦ ⟪V y,V y⟫_ℝ := funext
    fun y ↦ (real_inner_self_eq_norm_sq (V y)).symm
  rw [he,dx_inner_at hV hV i,real_inner_comm (dx i V x),two_mul]

theorem dx_weight {V : ℝ³ → ℂ} {x : ℝ³} (hV : DifferentiableAt ℝ V x) (hx : V x ≠ 0) (i : Fin 3) :
    dx i (densityWeight V) x = 2 * densityWeight V x * (logJet V i x).re := by
  rw [dx_weight_real hV,logJet,real_div]
  field_simp [norm_ne_zero_iff.mpr hx]

theorem direction_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℂ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hx : g x ≠ 0) (v : E) :
    fderiv ℝ (fun x ↦ f x / g x) x v =
      fderiv ℝ f x v / g x - (f x / g x) * (fderiv ℝ g x v / g x) := by
  have hi := (hasFDerivAt_inv' (𝕜 := ℝ) hx).comp x hg.hasFDerivAt
  have hm := hf.hasFDerivAt.mul' hi
  change HasFDerivAt (fun x ↦ f x * (g x)⁻¹) _ x at hm
  simp only [div_eq_mul_inv,hm.fderiv]
  simp [ContinuousLinearMap.mulLeftRight_apply, smul_eq_mul]
  ring

theorem dx_logJet {V : ℝ³ → ℂ} (hV : ContDiff ℝ ∞ V) {x : ℝ³} (hx : V x ≠ 0) (i j : Fin 3) :
    dx i (logJet V j) x = dx i (dx j V) x / V x - logJet V i x * logJet V j x := by
  have he := direction_div ((smooth_dx hV j).differentiable (by simp) x)
    (hV.differentiable (by simp) x) hx (e i)
  change dx i (logJet V j) x = dx i (dx j V) x / V x - logJet V j x * logJet V i x at he
  rw [he,mul_comm (logJet V j x)]

theorem logJet_comm {V : ℝ³ → ℂ} (hV : ContDiff ℝ ∞ V) {x : ℝ³} (hx : V x ≠ 0) (i j : Fin 3) :
    dx i (logJet V j) x = dx j (logJet V i) x := by
  rw [dx_logJet hV hx i j,dx_logJet hV hx j i,dx_comm hV i j x,mul_comm (logJet V i x)]

theorem quotient_mul {V h : ℝ³ → ℂ} {x : ℝ³} (hx : V x ≠ 0) :
    h x = Complex.I * V x * quotient V h x := by
  rw [quotient,← mul_div_assoc,mul_comm (Complex.I * V x),mul_div_cancel_right₀ _ (mul_ne_zero Complex.I_ne_zero hx)]

theorem quotient_gradient {V h : ℝ³ → ℂ} (hV : ContDiff ℝ ∞ V) (hh : ContDiff ℝ ∞ h)
    {x : ℝ³} (hx : V x ≠ 0) (i : Fin 3) :
    dx i h x = Complex.I * V x * (dx i (quotient V h) x + logJet V i x * quotient V h x) := by
  have hne := hV.continuous.continuousAt.eventually_ne hx
  have he : h =ᶠ[𝓝 x] fun y ↦ (Complex.I * V y) * quotient V h y :=
    hne.mono fun _ hy ↦ quotient_mul hy
  have hd := congrArg (fun A : ℝ³ →L[ℝ] ℂ ↦ A (e i)) he.fderiv_eq
  change dx i h x = dx i (fun y ↦ Complex.I * V y * quotient V h y) x at hd
  have hI : Differentiable ℝ (fun y ↦ Complex.I * V y) :=
    (differentiable_const _).mul (hV.differentiable (by simp))
  rw [hd,dx_mul_at (hI x)
    ((smoothAt_quotient hV hh hx).differentiableAt (by simp)),dx_I (hV.differentiable (by simp)),logJet]
  field_simp [hx]

theorem normalized_residual {c T : ℝ} {V : ℝ³ → ℝ → ℂ} {t : ℝ}
    (hV : ContDiff ℝ ∞ (V · t)) {x : ℝ³} (hx : V x t ≠ 0) :
    rescaledResidual c T V x t / V x t = Complex.I * c * logTime T V x t +
      (∑ i, (dx i (logJet (V · t) i) x + logJet (V · t) i x ^ 2)) + (1 - (‖V x t‖ ^ 2 : ℝ)) := by
  have hLap := laplacian_eq_sum hV x
  have hi (i : Fin 3) : dx i (logJet (V · t) i) x + logJet (V · t) i x ^ 2 =
      dx i (dx i (V · t)) x / V x t := by
    rw [dx_logJet hV hx]
    ring
  simp only [rescaledResidual,hLap,hi,logTime,Complex.real_smul]
  rw [add_div,add_div,Finset.sum_div, mul_div_assoc, mul_div_cancel_right₀ _ hx]
  push_cast
  rfl

theorem residualReal_eq {c T : ℝ} {V : ℝ³ → ℝ → ℂ} {t : ℝ}
    (hV : ContDiff ℝ ∞ (V · t)) {x : ℝ³} (hx : V x t ≠ 0) :
    residualReal c T V x t = -c * (logTime T V x t).im +
      (∑ i, ((dx i (logJet (V · t) i) x).re + (logJet (V · t) i x).re^2 - (logJet (V · t) i x).im^2)) +
      1 - ‖V x t‖ ^ 2 := by
  rw [residualReal,← real_div,normalized_residual hV hx]
  simp only [Complex.add_re,Complex.sub_re,Complex.one_re,Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Fin.sum_univ_three,pow_two]
  ring

theorem residualImag_eq {c T : ℝ} {V : ℝ³ → ℝ → ℂ} {t : ℝ}
    (hV : ContDiff ℝ ∞ (V · t)) {x : ℝ³} (hx : V x t ≠ 0) :
    residualImag c T V x t = c * (logTime T V x t).re +
      ∑ i, ((dx i (logJet (V · t) i) x).im + 2 * (logJet (V · t) i x).re * (logJet (V · t) i x).im) := by
  rw [residualImag,← imag_div,normalized_residual hV hx]
  simp only [Complex.add_im,Complex.sub_im,Complex.one_im,Complex.ofReal_im,Complex.ofReal_re,
    Complex.mul_im,Complex.mul_re,Complex.I_re,Complex.I_im,Fin.sum_univ_three,pow_two]
  ring

theorem defect_div {T : ℝ} {V : ℝ³ → ℝ → ℂ} {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ} {x : ℝ³} {t : ℝ}
    (hx : V x t ≠ 0) :
    backgroundDefect T V Y θ x t / V x t = logTime T V x t +
      (∑ i, Y x t i • logJet (V · t) i x) - Complex.I * θ x t := by
  have he := along_eq_sum (fderiv ℝ (V · t) x) (Y x t)
  simp only [backgroundDefect,he,logTime,logJet,Complex.real_smul]
  rw [sub_div,add_div,Finset.sum_div,mul_div_cancel_right₀ _ hx]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  exact mul_div_assoc _ _ _

theorem motion_eq {T : ℝ} {V : ℝ³ → ℝ → ℂ} {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ} {x : ℝ³} {t : ℝ}
    (hx : V x t ≠ 0) :
    phaseMotion T V Y θ x t = (logTime T V x t).im +
      (∑ i, Y x t i * (logJet (V · t) i x).im) - θ x t ∧
    densityMotion T V Y θ x t = 2 * ((logTime T V x t).re +
      ∑ i, Y x t i * (logJet (V · t) i x).re) + fieldDivergence (Y · t) x := by
  constructor
  · rw [phaseMotion,← imag_div,defect_div hx]
    simp [Complex.mul_im]
  · rw [densityMotion,mul_div_assoc,← real_div,defect_div hx]
    simp [Complex.mul_re]

abbrev sliceEll (T : ℝ) (V : ℝ³ → ℝ → ℂ) (Y : ℝ³ → ℝ → ℝ³) (θ : ℝ³ → ℝ → ℝ)
    (t : ℝ) (x : ℝ³) := (densityMotion T V Y θ x t - fieldDivergence (Y · t) x) / 2

def rateFluxCoeff (T : ℝ) (V : ℝ³ → ℝ → ℂ) (Y : ℝ³ → ℝ → ℝ³) (θ : ℝ³ → ℝ → ℝ)
    (t : ℝ) (i : Fin 3) (x : ℝ³) : ℝ :=
  dx i (sliceEll T V Y θ t) x - ∑ j, (fderiv ℝ (Y · t) x (e i) j + fderiv ℝ (Y · t) x (e j) i) *
    modulusSlope (V · t) x (e j)

end GPFilament.PhaseForm
