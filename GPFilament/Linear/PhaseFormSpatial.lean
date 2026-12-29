/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.PhaseFormJets
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Pointwise phase identities with their spatial fluxes -/

@[expose] public noncomputable section

open MeasureTheory Set Function Filter InnerProductSpace
open scoped ContDiff Laplacian

namespace GPFilament.PhaseForm

open Moving

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e" => fun i : Fin 3 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ³)

abbrev squareNorm (z : ℂ) : ℝ := ‖z‖^2

def current (ψ : ℝ³ → ℂ) (i : Fin 3) (x : ℝ³) : ℝ := ⟪Complex.I * ψ x,dx i ψ x⟫_ℝ

def massFlux (V h : ℝ³ → ℂ) (i : Fin 3) (x : ℝ³) : ℝ := modulusSlope V x (e i) * squareNorm (h x)

def currentFlux (c : ℝ) (V : ℝ³ → ℂ) (Y : ℝ³ → ℝ³) (ψ : ℝ³ → ℂ) (i : Fin 3) (x : ℝ³) : ℝ :=
  densityWeight V x * ((ψ x).re * (ψ x).im) * phaseDrift c V Y x (e i)

def rawDensity (c T : ℝ) (V : ℝ³ → ℝ → ℂ) (Y : ℝ³ → ℝ → ℝ³) (θ : ℝ³ → ℝ → ℝ)
    (t : ℝ) (ψ : ℝ³ → ℂ) (x : ℝ³) : ℝ :=
  densityWeight (V · t) x * ((∑ i, squareNorm (dx i ψ x)) +
    (∑ i, phaseDrift c (V · t) (Y · t) x (e i) * current ψ i x) +
    2 * densityWeight (V · t) x * (ψ x).im^2 +
    (-c * phaseMotion T V Y θ x t - residualReal c T V x t) * squareNorm (ψ x))

theorem weight_smooth {V : ℝ³ → ℂ} (hV : ContDiff ℝ ∞ V) : ContDiff ℝ ∞ (densityWeight V) := by
  change ContDiff ℝ ∞ (fun x ↦ ‖V x‖^2)
  simp_rw [← real_inner_self_eq_norm_sq,real_inner_complex]
  have hr : ContDiff ℝ ∞ (fun x ↦ (V x).re) := Complex.reCLM.contDiff.comp hV
  have hi : ContDiff ℝ ∞ (fun x ↦ (V x).im) := Complex.imCLM.contDiff.comp hV
  exact (hr.mul hr).add (hi.mul hi)

theorem massFlux_dx {V h : ℝ³ → ℂ} (hV : ContDiff ℝ ∞ V) (hh : ContDiff ℝ ∞ h)
    {x : ℝ³} (hx : V x ≠ 0) (i j : Fin 3) :
    dx i (massFlux V h j) x = (logJet V j x).re * (2 * ⟪h x,dx i h x⟫_ℝ) +
      (dx i (logJet V j) x).re * ‖h x‖^2 := by
  change dx i (fun x ↦ modulusSlope V x (e j) * densityWeight h x) x = _
  simp only [modulus_eq]
  have hr : DifferentiableAt ℝ (fun x ↦ (logJet V j x).re) x :=
    Complex.reCLM.differentiableAt.comp x ((smoothAt_logJet hV hx j).differentiableAt (by simp))
  rw [dx_mul_at hr
      ((weight_smooth hh).differentiable (by simp) x),
    dx_weight_real (hh.differentiable (by simp) x),dx_re_at ((smoothAt_logJet hV hx j).differentiableAt (by simp))]

theorem drift_smoothAt {c : ℝ} {V : ℝ³ → ℂ} {Y : ℝ³ → ℝ³} (hV : ContDiff ℝ ∞ V) (hY : ContDiff ℝ ∞ Y)
    {x : ℝ³} (hx : V x ≠ 0) (i : Fin 3) : ContDiffAt ℝ ∞ (fun x ↦ phaseDrift c V Y x (e i)) x := by
  simp only [drift_eq]
  exact (contDiffAt_const.mul (Complex.imCLM.contDiff.contDiffAt.comp x (smoothAt_logJet hV hx i))).sub
    (contDiffAt_const.mul ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).contDiff.contDiffAt.comp x hY.contDiffAt))

theorem drift_dx {c : ℝ} {V : ℝ³ → ℂ} {Y : ℝ³ → ℝ³} (hV : ContDiff ℝ ∞ V) (hY : ContDiff ℝ ∞ Y)
    {x : ℝ³} (hx : V x ≠ 0) (i j : Fin 3) : dx i (fun x ↦ phaseDrift c V Y x (e j)) x =
      2 * (dx i (logJet V j) x).im - c * dx i (fun x ↦ Y x j) x := by
  have ha : DifferentiableAt ℝ (fun x ↦ (logJet V j x).im) x :=
    Complex.imCLM.differentiableAt.comp x ((smoothAt_logJet hV hx j).differentiableAt (by simp))
  have hb : DifferentiableAt ℝ (fun x ↦ Y x j) x :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) j).differentiableAt.comp x (hY.differentiable (by simp) x)
  simp only [drift_eq]
  change fderiv ℝ (fun x ↦ 2 * (logJet V j x).im - c * Y x j) x (e i) = _
  have h₁ : DifferentiableAt ℝ (fun x ↦ 2 * (logJet V j x).im) x := (differentiableAt_const _).mul ha
  have h₂ : DifferentiableAt ℝ (fun x ↦ c * Y x j) x := (differentiableAt_const _).mul hb
  rw [fderiv_fun_sub h₁ h₂]
  change dx i (fun x ↦ 2 * (logJet V j x).im) x - dx i (fun x ↦ c * Y x j) x = _
  rw [dx_mul_at (differentiableAt_const _) ha,dx_mul_at (differentiableAt_const _) hb,
    dx_im_at ((smoothAt_logJet hV hx j).differentiableAt (by simp))]
  simp [dx]

set_option maxHeartbeats 750000 in
/-- The diagonal moving density and its phase expression agree up to the modulus flux. -/
theorem density_raw_eq {c T : ℝ} {V : ℝ³ → ℝ → ℂ} {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ}
    {t : ℝ} {h : ℝ³ → ℂ} (hV : ContDiff ℝ ∞ (V · t)) (hh : ContDiff ℝ ∞ h) {x : ℝ³} (hx : V x t ≠ 0) :
    movingDensity c (V · t) (Y · t) (θ · t) h h x =
      rawDensity c T V Y θ t (quotient (V · t) h) x + ∑ i, dx i (massFlux (V · t) h i) x := by
  let ψ := quotient (V · t) h
  have hval : h x = Complex.I * V x t * ψ x := quotient_mul (V := (V · t)) (h := h) hx
  have hd (i : Fin 3) : dx i h x = Complex.I * V x t * (dx i ψ x + logJet (V · t) i x * ψ x) :=
    quotient_gradient hV hh hx i
  have he (i : Fin 3) : fderiv ℝ h x (e i) =
      Complex.I * V x t * (dx i ψ x + logJet (V · t) i x * ψ x) := hd i
  have hY : fderiv ℝ h x (Y x t) = ∑ i, Y x t i • dx i h x := along_eq_sum _ _
  change _ = rawDensity c T V Y θ t ψ x + _
  simp only [massFlux_dx hV hh hx]
  simp only [movingDensity,rawDensity,current,drift_eq,residualReal_eq hV hx,(motion_eq hx).1,
    hY,he,hd,hval,Fin.sum_univ_three,← real_inner_self_eq_norm_sq]
  simp only [real_inner_complex,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.smul_re,Complex.smul_im]
  ring

theorem drift_continuity {c T : ℝ} {V : ℝ³ → ℝ → ℂ} {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ}
    {t : ℝ} (hV : ContDiff ℝ ∞ (V · t)) (hY : ContDiff ℝ ∞ (Y · t)) {x : ℝ³} (hx : V x t ≠ 0) :
    (∑ i, dx i (fun x ↦ densityWeight (V · t) x * phaseDrift c (V · t) (Y · t) x (e i)) x) =
      densityWeight (V · t) x * (2 * residualImag c T V x t - c * densityMotion T V Y θ x t) := by
  have hd (i : Fin 3) := dx_mul_at ((weight_smooth hV).differentiable (by simp) x)
    ((drift_smoothAt (c := c) hV hY hx i).differentiableAt (by simp)) i
  simp only [hd]
  simp only [dx_weight (hV.differentiable (by simp) x) hx,drift_dx hV hY hx]
  simp only [drift_eq,
    residualImag_eq hV hx,(motion_eq hx).2,div_eq_sum (hY.differentiable (by simp)),Fin.sum_univ_three]
  ring

theorem currentFlux_dx {c : ℝ} {V : ℝ³ → ℂ} {Y : ℝ³ → ℝ³} {ψ : ℝ³ → ℂ}
    (hV : ContDiff ℝ ∞ V) (hY : ContDiff ℝ ∞ Y) {x : ℝ³} (hx : V x ≠ 0)
    (hψ : DifferentiableAt ℝ ψ x) (i j : Fin 3) :
    dx i (currentFlux c V Y ψ j) x = densityWeight V x * phaseDrift c V Y x (e j) *
      ((ψ x).re * (dx i ψ x).im + (dx i ψ x).re * (ψ x).im) +
      dx i (fun y ↦ densityWeight V y * phaseDrift c V Y y (e j)) x * ((ψ x).re * (ψ x).im) := by
  have he : currentFlux c V Y ψ j = fun y ↦ (densityWeight V y * phaseDrift c V Y y (e j)) *
      ((ψ y).re * (ψ y).im) := funext fun _ ↦ by unfold currentFlux; ring
  have hr : DifferentiableAt ℝ (fun y ↦ (ψ y).re) x := Complex.reCLM.differentiableAt.comp x hψ
  have hi : DifferentiableAt ℝ (fun y ↦ (ψ y).im) x := Complex.imCLM.differentiableAt.comp x hψ
  have h₁ : DifferentiableAt ℝ (fun y ↦ densityWeight V y * phaseDrift c V Y y (e j)) x :=
    ((weight_smooth hV).differentiable (by simp) x).mul ((drift_smoothAt hV hY hx j).differentiableAt (by simp))
  have h₂ : DifferentiableAt ℝ (fun y ↦ (ψ y).re * (ψ y).im) x := hr.mul hi
  rw [he,dx_mul_at h₁ h₂,
    dx_mul_at hr hi,dx_re_at hψ,dx_im_at hψ]

theorem raw_phase_eq {c T : ℝ} {V : ℝ³ → ℝ → ℂ} {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ}
    {t : ℝ} {ψ : ℝ³ → ℂ} (hV : ContDiff ℝ ∞ (V · t)) (hY : ContDiff ℝ ∞ (Y · t))
    {x : ℝ³} (hx : V x t ≠ 0) (hψ : DifferentiableAt ℝ ψ x) :
    rawDensity c T V Y θ t ψ x = phaseDensity c T V Y θ t ψ x + ∑ i, dx i (currentFlux c (V · t) (Y · t) ψ i) x := by
  have he (i : Fin 3) := currentFlux_dx (c := c) hV hY hx hψ i i
  simp only [rawDensity,phaseDensity,current,he]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,drift_continuity (c := c) (T := T) (θ := θ) hV hY hx]
  simp only [Fin.sum_univ_three,real_inner_complex,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,dx]
  ring

end GPFilament.PhaseForm
