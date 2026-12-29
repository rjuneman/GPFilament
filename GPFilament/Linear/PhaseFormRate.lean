/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.PhaseFormCoefficientBridge
public import GPFilament.Linear.PhaseFormFlux
import all GPFilament.Linear.PhaseFormFlux

/-! # The pointwise rate in phase and amplitude -/

@[expose] public noncomputable section

open MeasureTheory Set Function Filter InnerProductSpace
open scoped ContDiff Laplacian Topology

namespace GPFilament.PhaseForm

open Moving

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e" => fun i : Fin 3 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ³)

abbrev yij (Y : ℝ³ → ℝ → ℝ³) (t : ℝ) (i j : Fin 3) (x : ℝ³) := fderiv ℝ (Y · t) x (e i) j
abbrev dX (Y : ℝ³ → ℝ → ℝ³) (t : ℝ) (i : Fin 3) (x : ℝ³) := dx i (fieldDivergence (Y · t)) x
abbrev aX (V : ℝ³ → ℝ → ℂ) (t : ℝ) (i : Fin 3) (x : ℝ³) := modulusSlope (V · t) x (e i)
abbrev bX (V : ℝ³ → ℝ → ℂ) (t : ℝ) (i : Fin 3) (x : ℝ³) := phaseSlope (V · t) x (e i)

def rawPotential (c T : ℝ) (V : ℝ³ → ℝ → ℂ) (Y : ℝ³ → ℝ → ℝ³) (θ : ℝ³ → ℝ → ℝ)
    (t : ℝ) (x : ℝ³) : ℝ :=
  c * dt T θ x t + 2 * ‖V x t‖^2 * sliceEll T V Y θ t x +
    (∑ i, ((2 * dx i (θ · t) x - c * dt T Y x t i) * bX V t i x - dX Y t i x * aX V t i x)) -
    2 * (∑ i, ∑ j, yij Y t i j x * (aX V t i x * aX V t j x + bX V t i x * bX V t j x))

def rawRate (c T : ℝ) (V : ℝ³ → ℝ → ℂ) (Y : ℝ³ → ℝ → ℝ³) (θ : ℝ³ → ℝ → ℝ)
    (t : ℝ) (ψ : ℝ³ → ℂ) (x : ℝ³) : ℝ :=
  ‖V x t‖ ^ 2 * (-2 * (∑ i, ∑ j, yij Y t i j x * ⟪dx i ψ x,dx j ψ x⟫_ℝ) +
    (∑ i, ((-2 * ∑ j, (yij Y t i j x + yij Y t j i x) * aX V t j x) - dX Y t i x) * ⟪ψ x,dx i ψ x⟫_ℝ) -
    (∑ i, driftRate c T V Y θ x t (e i) * current ψ i x) + rawPotential c T V Y θ t x * ‖ψ x‖^2 +
    4 * ‖V x t‖^2 * sliceEll T V Y θ t x * (ψ x).im^2 -
    4 * ‖V x t‖^2 * phaseMotion T V Y θ x t * ((ψ x).re * (ψ x).im))

private theorem ell_defect {T : ℝ} {V : ℝ³ → ℝ → ℂ} {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ}
    {t : ℝ} {x : ℝ³} : sliceEll T V Y θ t x = (backgroundDefect T V Y θ x t / V x t).re := by
  unfold sliceEll densityMotion
  rw [real_div]
  ring

private theorem phase_defect {T : ℝ} {V : ℝ³ → ℝ → ℂ} {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ}
    {t : ℝ} {x : ℝ³} : phaseMotion T V Y θ x t = (backgroundDefect T V Y θ x t / V x t).im :=
  (imag_div _ _).symm

private theorem defect_eq {T : ℝ} {V : ℝ³ → ℝ → ℂ} {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ}
    {t : ℝ} {x : ℝ³} (hx : V x t ≠ 0) : backgroundDefect T V Y θ x t =
      V x t * ((sliceEll T V Y θ t x : ℂ) + Complex.I * phaseMotion T V Y θ x t) := by
  rw [ell_defect,phase_defect,mul_comm Complex.I,Complex.re_add_im,mul_comm (V x t),div_mul_cancel₀ _ hx]

set_option maxHeartbeats 1500000 in
/-- Expansion of the Eulerian rate before the last spatial integrations by parts. -/
theorem rate_raw_eq {c T : ℝ} {V : ℝ³ → ℝ → ℂ} {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ}
    {t : ℝ} {h : ℝ³ → ℂ} (hV : ContDiff ℝ ∞ (V · t)) (hh : ContDiff ℝ ∞ h) {x : ℝ³} (hx : V x t ≠ 0) :
    rateDensity c T V Y θ t h x = rawRate c T V Y θ t (quotient (V · t) h) x := by
  let ψ := quotient (V · t) h
  have hval : h x = Complex.I * V x t * ψ x := quotient_mul (V := (V · t)) (h := h) hx
  have hgrad (i : Fin 3) : fderiv ℝ h x (e i) =
      Complex.I * V x t * (dx i ψ x + logJet (V · t) i x * ψ x) := quotient_gradient hV hh hx i
  have hY : fderiv ℝ h x (dt T Y x t) = ∑ i, dt T Y x t i • fderiv ℝ h x (e i) := along_eq_sum _ _
  have hDef := defect_eq (Y := Y) (θ := θ) (T := T) hx
  change _ = rawRate c T V Y θ t ψ x
  simp only [rateDensity,rawRate,rawPotential,current,driftRate,yij,dX,aX,bX,modulus_eq,phase_eq,
    inner_basis,hY,hgrad,hval,hDef,Fin.sum_univ_three,← real_inner_self_eq_norm_sq,dx,dt]
  simp only [real_inner_complex,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,Complex.smul_re,Complex.smul_im]
  ring

private theorem smoothAt_densityMotion {T : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ}
    {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ} (H : IsMovingData T V Y θ)
    {t : ℝ} (ht : t ∈ Icc 0 T) {x : ℝ³} (hx : V x t ≠ 0) :
    ContDiffAt ℝ ∞ (densityMotion T V Y θ · t) x := by
  have hV := smooth_at_time H.field.1 ht
  have hY := smooth_velocity H ht
  have hθ : ContDiff ℝ ∞ (fun x ↦ (θ x t : ℂ)) := smooth_at_time (f := fun x t ↦ (θ x t : ℂ)) H.phase.1 ht
  have hdt : ContDiff ℝ ∞ (dt T V · t) := by
    rw [← funext (time_eq hT H.field.1 ht)]
    exact smooth_at_time (dir_bounded hT H.field (0,1)).1 ht
  have hDef : ContDiff ℝ ∞ (backgroundDefect T V Y θ · t) :=
    (hdt.add ((hV.fderiv_right (m := ∞) (by simp)).clm_apply hY)).sub ((contDiff_const.mul hθ).mul hV)
  have he : (densityMotion T V Y θ · t) = fun x ↦
      2 * (backgroundDefect T V Y θ x t / V x t).re + fieldDivergence (Y · t) x := by
    funext y
    rw [real_div]
    unfold densityMotion
    ring
  rw [he]
  exact (contDiffAt_const.mul (Complex.reCLM.contDiff.contDiffAt.comp x
    (smooth_divAt hDef.contDiffAt hV.contDiffAt hx))).add (smooth_div hY).contDiffAt

theorem dx_sliceEll_difference {T : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ} {Y : ℝ³ → ℝ → ℝ³}
    {θ : ℝ³ → ℝ → ℝ} (H : IsMovingData T V Y θ) {t : ℝ} (ht : t ∈ Icc 0 T)
    {x : ℝ³} (hx : V x t ≠ 0) (i : Fin 3) :
    dx i (sliceEll T V Y θ t) x =
      fderiv ℝ (fun y ↦ densityMotion T V Y θ y t - fieldDivergence (Y · t) y) x (e i) / 2 := by
  have hk := (smoothAt_densityMotion hT H ht hx).differentiableAt (by simp)
  have hd := (smooth_div (smooth_velocity H ht)).differentiable (by simp) x
  have hkd : DifferentiableAt ℝ (fun y ↦ densityMotion T V Y θ y t - fieldDivergence (Y · t) y) x := hk.sub hd
  change dx i (fun y ↦ (densityMotion T V Y θ y t - fieldDivergence (Y · t) y) * (2 : ℝ)⁻¹) x = _
  rw [dx_mul_at hkd (differentiableAt_const _)]
  simp [dx,div_eq_mul_inv]

private theorem dx_sliceEll {T : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ} {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ}
    (H : IsMovingData T V Y θ) {t : ℝ} (ht : t ∈ Icc 0 T) {x : ℝ³} (hx : V x t ≠ 0) (i : Fin 3) :
    dx i (sliceEll T V Y θ t) x =
      (dx i (densityMotion T V Y θ · t) x - dX Y t i x) / 2 := by
  have hk := (smoothAt_densityMotion hT H ht hx).differentiableAt (by simp)
  have hd := (smooth_div (smooth_velocity H ht)).differentiable (by simp) x
  rw [dx_sliceEll_difference hT H ht hx]
  rw [fderiv_fun_sub hk hd]
  simp [dX,dx,div_eq_mul_inv]

private theorem dx_rateFlux {c T : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ}
    {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ} (H : IsMovingData T V Y θ) {t : ℝ} (ht : t ∈ Icc 0 T)
    {h : ℝ³ → ℂ} (hh : IsSobolevSmooth h) {x : ℝ³} (hx : V x t ≠ 0) (i : Fin 3) :
    let ψ := quotient (V · t) h
    let F := fun x ↦ driftRate c T V Y θ x t (e i)
    let C := rateFluxCoeff T V Y θ t i
    dx i (rateFlux c T V Y θ t h i) x = ‖V x t‖^2 *
      ((dx i C x + 2 * aX V t i x * C x) * ‖ψ x‖^2 + 2 * C x * ⟪ψ x,dx i ψ x⟫_ℝ -
        (dx i F x + 2 * aX V t i x * F x) * ((ψ x).re * (ψ x).im) -
        F x * ((ψ x).re * (dx i ψ x).im + (dx i ψ x).re * (ψ x).im)) := by
  intro ψ F C
  have hn : ∀ z ∈ ({x} : Set ℝ³), ‖V x t‖ ≤ ‖V z t‖ := fun z hz ↦ (mem_singleton_iff.mp hz) ▸ le_rfl
  have hm := norm_pos_iff.mpr hx
  have hC : DifferentiableAt ℝ C x := (rateC_coefficient hT H ht hm hn i).diff x (mem_singleton x)
  have hF : DifferentiableAt ℝ F x := (rateF_coefficient hT H ht hm hn i).diff x (mem_singleton x)
  have hv := smooth_at_time H.field.1 ht
  have hψ := (smoothAt_quotient hv hh.1 hx).differentiableAt (by simp)
  have hr : DifferentiableAt ℝ (fun x ↦ (ψ x).re) x := Complex.reCLM.differentiableAt.comp x hψ
  have hi : DifferentiableAt ℝ (fun x ↦ (ψ x).im) x := Complex.imCLM.differentiableAt.comp x hψ
  have hw (z : ℝ³) (hz : V z t ≠ 0) : densityWeight h z = densityWeight (V · t) z * densityWeight ψ z := by
    have he : h z = Complex.I * V z t * ψ z := quotient_mul (V := (V · t)) (h := h) hz
    simp only [densityWeight,he,norm_mul,Complex.norm_I,one_mul,mul_pow]
  have hwl : densityWeight h =ᶠ[𝓝 x] fun z ↦ densityWeight (V · t) z * densityWeight ψ z :=
    (hv.continuous.continuousAt.eventually_ne hx).mono hw
  have hψw : DifferentiableAt ℝ (densityWeight ψ) x := by
    have h : densityWeight ψ = fun x ↦ ⟪ψ x,ψ x⟫_ℝ := funext fun _ ↦ (real_inner_self_eq_norm_sq _).symm
    rw [h]; exact hψ.inner ℝ hψ
  have hdw := congrArg (fun A : ℝ³ →L[ℝ] ℝ ↦ A (e i)) hwl.fderiv_eq
  change dx i (densityWeight h) x = dx i (fun z ↦ densityWeight (V · t) z * densityWeight ψ z) x at hdw
  rw [dx_mul_at ((weight_smooth hv).differentiable (by simp) x) hψw,dx_weight_real hψ,
    dx_weight (hv.differentiable (by simp) x) hx,← modulus_eq] at hdw
  have he : rateFlux c T V Y θ t h i = fun z ↦ C z * densityWeight h z -
      densityWeight (V · t) z * ((ψ z).re * (ψ z).im) * F z := rfl
  have hg₁ : DifferentiableAt ℝ (fun z ↦ C z * densityWeight h z) x :=
    hC.mul ((weight_smooth hh.1).differentiable (by simp) x)
  have hn₁ : DifferentiableAt ℝ (fun z ↦ densityWeight (V · t) z * ((ψ z).re * (ψ z).im)) x :=
    ((weight_smooth hv).differentiable (by simp) x).mul (hr.mul hi)
  have hg₂ : DifferentiableAt ℝ (fun z ↦ densityWeight (V · t) z * ((ψ z).re * (ψ z).im) * F z) x := hn₁.mul hF
  rw [he]
  have hSub : dx i (fun z ↦ C z * densityWeight h z - densityWeight (V · t) z * ((ψ z).re * (ψ z).im) * F z) x =
      dx i (fun z ↦ C z * densityWeight h z) x -
        dx i (fun z ↦ densityWeight (V · t) z * ((ψ z).re * (ψ z).im) * F z) x := by
    unfold dx; rw [fderiv_fun_sub hg₁ hg₂]; rfl
  erw [hSub,dx_mul_at hC ((weight_smooth hh.1).differentiable (by simp) x),dx_mul_at hn₁ hF,
    dx_mul_at ((weight_smooth hv).differentiable (by simp) x) (hr.mul hi),dx_mul_at hr hi,
    dx_re_at hψ,dx_im_at hψ,hdw,hw x hx,dx_weight (hv.differentiable (by simp) x) hx,← modulus_eq]
  simp only [Pi.mul_apply,ψ]
  ring

set_option maxHeartbeats 1500000 in
/-- The coefficient rate agrees with the phase rate up to the differentiated flux. -/
theorem rate_phase_eq {c T : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ} {Y : ℝ³ → ℝ → ℝ³}
    {θ : ℝ³ → ℝ → ℝ} (H : IsMovingData T V Y θ) {t : ℝ} (ht : t ∈ Icc 0 T)
    {h : ℝ³ → ℂ} (hh : IsSobolevSmooth h) {x : ℝ³} (hx : V x t ≠ 0) :
    rateDensity c T V Y θ t h x = phaseRateDensity c T V Y θ t (quotient (V · t) h) x +
      ∑ i, dx i (rateFlux c T V Y θ t h i) x := by
  have hc := coefficient_bridge (c := c) hT H ht hx
  have hP : potentialRate c T V Y θ x t = rawPotential c T V Y θ t x -
      ∑ i, (dx i (rateFluxCoeff T V Y θ t i) x + 2 * aX V t i x * rateFluxCoeff T V Y θ t i x) := hc.2
  rw [rate_raw_eq (smooth_at_time H.field.1 ht) hh.1 hx]
  simp only [dx_rateFlux hT H ht hh hx,rawRate,phaseRateDensity,current,yij,hP,hc.1]
  simp only [rateFluxCoeff]
  simp only [dx_sliceEll hT H ht hx]
  simp only [sliceEll,dX,aX,Fin.sum_univ_three,real_inner_complex,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,dx]
  ring

end GPFilament.PhaseForm
