/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.DiscSlices

/-! # The angular energy and the removal of its mean phase -/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Real Set
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.DiscCoercivity

open EuclideanSpace
open GLSolvability (frequency)

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

def kinetic (u : ℝ × ℝ → ℂ) (r t : ℝ) : ℝ := ‖radial u r t‖ ^ 2 + ‖angular u r t‖ ^ 2 / r ^ 2

def polarForm (w : ℝ → ℝ) (u : ℝ × ℝ → ℂ) (r t : ℝ) : ℝ :=
  kinetic u r t - (1 - w r ^ 2) * ‖u (r,t)‖ ^ 2 + 2 * w r ^ 2 * (u (r,t)).im ^ 2

def polarEnergy (w : ℝ → ℝ) (u : ℝ × ℝ → ℂ) (r t : ℝ) : ℝ :=
  kinetic u r t + ‖u (r,t)‖ ^ 2 / (1 + r ^ 2) + w r ^ 2 * (u (r,t)).im ^ 2

theorem norm_slice (z : ℝ² → ℂ) (r t : ℝ) : ‖slice z (r,t)‖ = ‖z (polar r t)‖ := by
  simp [slice,gauge_norm]

theorem norm_square (v : ℂ) : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

theorem inner_components (x y : ℂ) : ⟪x,y⟫_ℝ = x.re * y.re + x.im * y.im := by
  rw [Complex.inner]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem inner_gauge (t : ℝ) (x y : ℂ) : ⟪gauge t * x,gauge t * y⟫_ℝ = ⟪x,y⟫_ℝ := by
  rw [Complex.inner,Complex.inner,map_mul]
  have he : gauge t * y * (starRingEnd ℂ (gauge t) * starRingEnd ℂ x) =
      (gauge t * starRingEnd ℂ (gauge t)) * (y * starRingEnd ℂ x) := by ring
  rw [he,Complex.mul_conj,Complex.normSq_eq_norm_sq,gauge_norm,one_pow,Complex.ofReal_one,one_mul]

theorem gauge_phase {w : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (t : ℝ) :
    gauge t * phaseField w (polar r t) = (w r : ℂ) := by
  have h : frequency (-1) t * frequency 1 t = 1 := by rw [← frequency_add]; norm_num
  rw [phaseField,GLSolvability.vortex_polar w hr t]
  rw [show cexp ((t : ℂ) * Complex.I) = frequency 1 t by simp [frequency]]
  change (-Complex.I * frequency (-1) t) * (Complex.I * ((w r : ℂ) * frequency 1 t)) = _
  calc
    _ = -(Complex.I ^ 2) * (w r : ℂ) * (frequency (-1) t * frequency 1 t) := by ring
    _ = _ := by simp [Complex.I_sq,h]

theorem gauge_vortex {w : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (t : ℝ) :
    gauge t * vortex w (polar r t) = -Complex.I * (w r : ℂ) := by
  have h := gauge_phase (w := w) hr t
  change gauge t * (Complex.I * vortex w (polar r t)) = _ at h
  linear_combination -Complex.I * h + (gauge t * vortex w (polar r t)) * Complex.I_sq

theorem inner_phase_slice {w : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (z : ℝ² → ℂ) (t : ℝ) :
    ⟪phaseField w (polar r t),z (polar r t)⟫_ℝ = w r * (slice z (r,t)).re := by
  rw [← inner_gauge t,gauge_phase hr]
  change ⟪(w r : ℂ),slice z (r,t)⟫_ℝ = _
  simp [mul_comm]

theorem inner_vortex_slice {w : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (z : ℝ² → ℂ) (t : ℝ) :
    ⟪vortex w (polar r t),z (polar r t)⟫_ℝ = -w r * (slice z (r,t)).im := by
  rw [← inner_gauge t,gauge_vortex hr]
  change ⟪-Complex.I * (w r : ℂ),slice z (r,t)⟫_ℝ = _
  simp [Complex.mul_re,Complex.mul_im,mul_comm]

theorem kinetic_polar {z : ℝ² → ℂ} {r t : ℝ} (hr : 0 < r)
    (hz : DifferentiableAt ℝ z (polar r t)) : planarGradSq z (polar r t) = kinetic (slice z) r t := by
  let Dz := fderiv ℝ z (polar r t)
  let x := Dz (single 0 1)
  let y := Dz (single 1 1)
  let c := Real.cos t
  let s := Real.sin t
  have hR := hasDerivAt_comp_polar_radial hz
  have hT := hasDerivAt_comp_polar_angular hz
  have hrV : (!₂[Real.cos t,Real.sin t] : ℝ²) = c • single 0 1 + s • single 1 1 := by
    ext j
    fin_cases j <;> simp [c,s]
  have htV : (!₂[-(r * Real.sin t),r * Real.cos t] : ℝ²) = r • ((-s) • single 0 1 + c • single 1 1) := by
    ext j
    fin_cases j <;> simp [c,s]
  rw [hrV] at hR
  rw [htV] at hT
  simp only [map_add,map_smul] at hR hT
  have hu : DifferentiableAt ℝ (slice z) (r,t) :=
    (gauge_smooth.differentiable (by simp) t |>.comp (r,t) differentiableAt_snd).mul
      (hz.comp (r,t) ((contDiff_polarMap.differentiable (by simp)) (r,t)))
  have hrad : radial (slice z) r t = gauge t * (c • x + s • y) :=
    (radial_hasDerivAt hu).unique (hR.const_mul (gauge t))
  have hang' := (gauge_deriv t).mul hT
  change HasDerivAt (fun a ↦ slice z (r,a)) _ t at hang'
  have hang : angular (slice z) r t = gauge t * (r • ((-s) • x + c • y)) := by
    unfold angular
    rw [(angular_hasDerivAt hu).unique hang']
    unfold slice
    ring
  unfold planarGradSq kinetic
  rw [Fin.sum_univ_two,hrad,hang,norm_mul,norm_mul,gauge_norm,one_mul,one_mul,
    norm_smul,Real.norm_of_nonneg hr.le,mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero _ hr.ne')]
  change ‖x‖ ^ 2 + ‖y‖ ^ 2 = ‖c • x + s • y‖ ^ 2 + ‖(-s) • x + c • y‖ ^ 2
  simp only [norm_square,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  have ht : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq t
  linear_combination -(x.re ^ 2 + x.im ^ 2 + y.re ^ 2 + y.im ^ 2) * ht

theorem densities_polar {w : ℝ → ℝ} {z : ℝ² → ℂ} {r t : ℝ} (hr : 0 < r)
    (hz : DifferentiableAt ℝ z (polar r t)) :
    planarFormDensity w z (polar r t) = polarForm w (slice z) r t ∧
      planarEnergyDensity w z (polar r t) = polarEnergy w (slice z) r t := by
  have hnorm := norm_polar_of_pos (θ := t) hr
  simp only [planarFormDensity,planarEnergyDensity,polarForm,polarEnergy,hnorm,
    ← norm_slice z r t,kinetic_polar hr hz,inner_vortex_slice hr,neg_mul,pow_two]
  constructor <;> ring

theorem zeroPhase_eq {w : ℝ → ℝ} (hw : IsVortexProfile w) {z : ℝ² → ℂ} (hz : Continuous z)
    {r : ℝ} (hr : 0 < r) : zeroPhase w z r = meanPhase (slice z) r / w r := by
  have hp : Periodic (fun t ↦ (slice z (r,t)).re) (2 * Real.pi) := (slice_periodic z r).comp Complex.re
  have h := hp.intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring,zero_add] at h
  have hc : Continuous (fun t ↦ slice z (r,t)) :=
    (gauge_smooth.continuous.mul (hz.comp (continuous_polar.comp (continuous_const.prodMk continuous_id))))
  unfold zeroPhase meanPhase radialCoeff
  simp_rw [inner_phase_slice hr,intervalIntegral.integral_const_mul,← h,coeff_zero,average,Complex.smul_re]
  have hRe : (∫ t in -Real.pi..Real.pi, slice z (r,t)).re = ∫ t in -Real.pi..Real.pi, (slice z (r,t)).re :=
    (Complex.reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)).symm
  rw [hRe,smul_eq_mul]
  field_simp [Real.pi_pos.ne',(hw.pos hr).ne']

def removeMean (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ := u p - (meanPhase u p.1 : ℂ)

theorem removeMean_smooth {u : ℝ × ℝ → ℂ} (hu : ContDiff ℝ 1 u) : ContDiff ℝ 1 (removeMean u) :=
  hu.sub (Complex.ofRealCLM.contDiff.comp ((meanPhase_smooth hu).comp contDiff_fst))

theorem slice_without_eq {w : ℝ → ℝ} (hw : IsVortexProfile w) {z : ℝ² → ℂ} (hz : Continuous z) :
    EqOn (slice (withoutZeroPhase w z)) (removeMean (slice z)) polarDomain := by
  intro p hp
  have hr : 0 < p.1 := hp
  have hnorm := norm_polar_of_pos (θ := p.2) hr
  have he := zeroPhase_eq hw hz hr
  change gauge p.2 * (z (polar p.1 p.2) - zeroPhase w z ‖polar p.1 p.2‖ • phaseField w (polar p.1 p.2)) =
    gauge p.2 * z (polar p.1 p.2) - (meanPhase (slice z) p.1 : ℂ)
  rw [hnorm,he,mul_sub,Complex.real_smul,mul_left_comm (gauge p.2),gauge_phase hr]
  push_cast
  field_simp [(hw.pos hr).ne']

theorem without_differentiable {w : ℝ → ℝ} (hw : IsVortexProfile w) {z : ℝ² → ℂ} (hz : ContDiff ℝ 1 z)
    {y : ℝ²} (hy : y ≠ 0) : DifferentiableAt ℝ (withoutZeroPhase w z) y := by
  have hy₀ : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hU : {y : ℝ² | y ≠ 0} ∈ 𝓝 y := isOpen_ne.mem_nhds hy
  have he : withoutZeroPhase w z =ᶠ[𝓝 y]
      fun x ↦ z x - (meanPhase (slice z) ‖x‖ / w ‖x‖) • phaseField w x := by
    filter_upwards [hU] with x hx
    rw [withoutZeroPhase,zeroPhase_eq hw hz.continuous (norm_pos_iff.mpr hx)]
  apply DifferentiableAt.congr_of_eventuallyEq _ he
  have hnorm : ContDiffAt ℝ 1 (fun x : ℝ² ↦ ‖x‖) y := contDiffAt_norm ℝ hy
  have hm : ContDiffAt ℝ 1 (fun x : ℝ² ↦ meanPhase (slice z) ‖x‖) y :=
    (meanPhase_smooth (slice_smooth hz)).contDiffAt.comp y hnorm
  have hwc : ContDiffAt ℝ 1 (fun x : ℝ² ↦ w ‖x‖) y :=
    ((hw.contDiffOn_infty.contDiffAt (Ioi_mem_nhds hy₀)).of_le (by simp)).comp y hnorm
  have hp : DifferentiableAt ℝ (phaseField w) y :=
    (hw.toGL.contDiff_vortex.differentiable (by simp) y).const_mul _
  have hq : DifferentiableAt ℝ (fun x : ℝ² ↦ meanPhase (slice z) ‖x‖ / w ‖x‖) y :=
    (hm.fun_div hwc (hw.pos hy₀).ne').differentiableAt (by simp)
  exact (hz.differentiable (by simp) y).sub (hq.smul hp)

theorem energy_without {w : ℝ → ℝ} (hw : IsVortexProfile w) {z : ℝ² → ℂ} (hz : ContDiff ℝ 1 z)
    {r t : ℝ} (hr : 0 < r) :
    planarEnergyDensity w (withoutZeroPhase w z) (polar r t) = polarEnergy w (removeMean (slice z)) r t := by
  have hy : polar r t ≠ (0 : ℝ²) := norm_ne_zero_iff.mp ((norm_polar_of_pos (θ := t) hr).trans_ne hr.ne')
  rw [(densities_polar hr (without_differentiable hw hz hy)).2]
  have he := (slice_without_eq hw hz.continuous).eventuallyEq_of_mem (isOpen_polarDomain.mem_nhds (show (r,t) ∈ polarDomain from hr))
  have hval := he.eq_of_nhds
  simp only [polarEnergy,kinetic,radial,angular,polarPartial,he.fderiv_eq,hval]

end GPFilament.DiscCoercivity
