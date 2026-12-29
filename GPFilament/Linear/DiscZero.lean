/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.DiscMean
public import Mathlib.Analysis.Calculus.DSlope

/-! # The exact boundary subtraction in the zero mode -/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Real Set
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.DiscCoercivity

open PlanarCoercivity

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

def phaseMeanDensity (w : ℝ → ℝ) (z : ℝ² → ℂ) (r : ℝ) : ℝ :=
  (w r * deriv (zeroPhase w z) r) ^ 2 * r

def amplitudeMeanDensity (w : ℝ → ℝ) (a : ℝ → ℝ) (r : ℝ) : ℝ :=
  ((deriv a r - logDeriv w r * a r) ^ 2 + 2 * w r ^ 2 * a r ^ 2) * r

theorem shift_mean_eq {w : ℝ → ℝ} (hw : IsVortexProfile w) {z : ℝ² → ℂ} (hz : ContDiff ℝ 1 z)
    {r : ℝ} (hr : 0 < r) :
    w r * deriv (zeroPhase w z) r = deriv (meanPhase (slice z)) r - logDeriv w r * meanPhase (slice z) r := by
  have he : zeroPhase w z =ᶠ[𝓝 r] fun s ↦ meanPhase (slice z) s / w s := by
    filter_upwards [Ioi_mem_nhds hr] with s hs using zeroPhase_eq hw hz.continuous hs
  have hm := (((meanPhase_smooth (slice_smooth hz)).differentiable (by simp) r).hasDerivAt.div
    (hw.toGL.hasDerivAt hr) (hw.pos hr).ne').deriv
  have hm' : deriv (fun s ↦ meanPhase (slice z) s / w s) r = _ := hm
  rw [he.deriv_eq,hm',logDeriv_apply]
  field_simp [(hw.pos hr).ne']

theorem amplitude_left_integrable {w a : ℝ → ℝ} (hw : IsVortexProfile w) (ha : ContDiff ℝ 1 a)
    (ha₀ : a 0 = 0) {R : ℝ} (hR : 0 ≤ R) :
    IntervalIntegrable (fun r ↦ (deriv a r ^ 2 + a r ^ 2 / r ^ 2 + a r ^ 2 / w r ^ 2) * r) volume 0 R := by
  -- A positive extension of `w/r` supplies the continuous value of the quotient at zero.
  obtain ⟨q,_,hq,_,hp⟩ := QuadraticGround.exists_extensions hw
  let d := dslope a 0
  have hd : Continuous d := continuousOn_univ.1 ((continuousOn_dslope (by simp : (univ : Set ℝ) ∈ 𝓝 (0 : ℝ))).2
    ⟨ha.continuous.continuousOn,ha.differentiable (by simp) 0⟩)
  have hqC : ContinuousOn q (Icc 0 R) := fun r hr ↦ (hp r hr.1).1.continuousAt.continuousWithinAt
  have hquot : ContinuousOn (fun r ↦ d r / q r) (Icc 0 R) :=
    hd.continuousOn.div hqC fun r hr ↦ (hp r hr.1).2.2.1.ne'
  have hi : ContinuousOn (fun r ↦ (deriv a r ^ 2 + d r ^ 2 + (d r / q r) ^ 2) * r) (Icc 0 R) :=
    (((ha.continuous_deriv_one.continuousOn.pow 2).add (hd.continuousOn.pow 2)).add (hquot.pow 2)).mul continuousOn_id
  refine (hi.intervalIntegrable_of_Icc hR).congr fun r hr ↦ ?_
  rw [uIoc_of_le hR] at hr
  simp only [d,dslope_of_ne _ hr.1.ne',slope_def_field,sub_zero,ha₀,hq hr.1,QuadraticGround.radial]
  field_simp [hr.1.ne',(hw.pos hr.1).ne']

theorem mean_disc_identity {w : ℝ → ℝ} (hw : IsVortexProfile w) {z : ℝ² → ℂ} (hz : ContDiff ℝ 1 z)
    {R : ℝ} (hR : 0 < R) (hi : IntervalIntegrable (modeForm w (slice z) 0) volume 0 R) :
    IntervalIntegrable (phaseMeanDensity w z) volume 0 R ∧
      IntervalIntegrable (amplitudeMeanDensity w (meanAmplitude (slice z))) volume 0 R ∧
      (∫ r in (0 : ℝ)..R, modeForm w (slice z) 0 r) - R * logDeriv w R * modeMass (slice z) 0 R =
        (∫ r in (0 : ℝ)..R, phaseMeanDensity w z r) + ∫ r in (0 : ℝ)..R, amplitudeMeanDensity w (meanAmplitude (slice z)) r := by
  let m := meanPhase (slice z)
  let a := meanAmplitude (slice z)
  have hm := meanPhase_smooth (slice_smooth hz)
  have ha := meanAmplitude_smooth (slice_smooth hz)
  have hD (r : ℝ) : blockDensity w 0 m a r = modeForm w (slice z) 0 r := by
    rw [modeForm,mean_kinetic (slice_smooth hz),mean_mass,mean_amplitude]
    simp [blockDensity,m,a]
  obtain ⟨b,_,hb,_,hB⟩ := QuadraticGround.exists_extensions hw
  let J (r : ℝ) := (1 + r * logDeriv b r) * (m r ^ 2 + a r ^ 2)
  have hJ (r : ℝ) (hr : 0 ≤ r) : ContDiffAt ℝ 1 J r := by
    have hb' := (hB r hr).1
    have hbd : ContDiffAt ℝ 1 (deriv b) r := hb'.derivWithin (by simp)
    exact (contDiffAt_const.add (contDiffAt_id.mul (hbd.div (hb'.of_le (by simp)) (hB r hr).2.2.1.ne'))).mul
      ((hm.contDiffAt.pow 2).add (ha.contDiffAt.pow 2))
  have hJd : ContinuousOn (deriv J) (Icc 0 R) := fun r hr ↦ ((hJ r hr.1).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hJi : IntervalIntegrable (deriv J) volume 0 R := hJd.intervalIntegrable_of_Icc hR.le
  have hflux (r : ℝ) (hr : 0 < r) : flux w m a r = J r := by
    have hbe : w =ᶠ[𝓝 r] fun t ↦ t * b t := by
      filter_upwards [Ioi_mem_nhds hr] with t ht
      have hb₀ : b t = w t / t := hb ht
      rw [hb₀,mul_comm t,div_mul_cancel₀ _ ht.ne']
    have hbd := ((hasDerivAt_id' r).fun_mul ((hB r hr.le).1.differentiableAt (by simp)).hasDerivAt).deriv
    change deriv (fun t ↦ t * b t) r = _ at hbd
    have hbr : b r = w r / r := hb hr
    unfold flux J mass
    rw [logDeriv_apply,logDeriv_apply,hbe.deriv_eq,hbd, hbe.eq_of_nhds]
    field_simp [hr.ne',(hB r hr.le).2.2.1.ne']
  have hJ₀ : J 0 = 0 := by simp [J,m,a,(mean_origin z).1,(mean_origin z).2]
  have hFTC : (∫ r in (0 : ℝ)..R, deriv J r) = J R := by
    rw [intervalIntegral.integral_deriv_eq_sub _ hJi,hJ₀,sub_zero]
    rw [uIcc_of_le hR.le]
    exact fun r hr ↦ (hJ r hr.1).differentiableAt (by simp)
  have H (r : ℝ) (hr : 0 < r) :
      modeForm w (slice z) 0 r = phaseMeanDensity w z r + amplitudeMeanDensity w a r + deriv J r := by
    have he : flux w m a =ᶠ[𝓝 r] J := by
      filter_upwards [Ioi_mem_nhds hr] with s hs using hflux s hs
    rw [← hD,phase_identity hw 0 hm ha hr,he.deriv_eq]
    have hshift := shift_mean_eq hw hz hr
    unfold phase phaseMeanDensity amplitudeMeanDensity
    rw [hshift]
    dsimp only [m,a]
    norm_num
    ring
  have hboth : IntervalIntegrable (fun r ↦ phaseMeanDensity w z r + amplitudeMeanDensity w a r) volume 0 R := by
    refine (hi.sub hJi).congr fun r hr ↦ ?_
    rw [uIoc_of_le hR.le] at hr
    linarith [H r hr.1]
  have hP₀ (r : ℝ) (hr : 0 ≤ r) : 0 ≤ phaseMeanDensity w z r := by unfold phaseMeanDensity; positivity
  have hA₀ (r : ℝ) (hr : 0 ≤ r) : 0 ≤ amplitudeMeanDensity w a r := by unfold amplitudeMeanDensity; positivity
  have hAm : ContinuousOn (amplitudeMeanDensity w a) (Ioc 0 R) := by
    have hwc := hw.continuousOn.mono (show Ioc (0 : ℝ) R ⊆ Ici 0 from fun _ hr ↦ hr.1.le)
    have hl : ContinuousOn (logDeriv w) (Ioc 0 R) :=
      hw.toGL.contDiffOn_logDeriv.continuousOn.mono (show Ioc (0 : ℝ) R ⊆ Ioi 0 from fun _ hr ↦ hr.1)
    have ha' := ha.continuous_deriv_one.continuousOn (s := Ioc 0 R)
    have hac := ha.continuous.continuousOn (s := Ioc 0 R)
    change ContinuousOn (fun r ↦ ((deriv a r - logDeriv w r * a r) ^ 2 + 2 * w r ^ 2 * a r ^ 2) * r) _
    fun_prop
  have hAmI : IntervalIntegrable (amplitudeMeanDensity w a) volume 0 R := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le]
    refine hboth.1.mono' (hAm.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_of_nonneg (hA₀ r hr.1.le)]
    linarith [hP₀ r hr.1.le]
  have hPhI : IntervalIntegrable (phaseMeanDensity w z) volume 0 R :=
    (hboth.sub hAmI).congr fun r _ ↦ by simp
  refine ⟨hPhI,hAmI,?_⟩
  have hEq : (∫ r in (0 : ℝ)..R, modeForm w (slice z) 0 r) =
      (∫ r in (0 : ℝ)..R, phaseMeanDensity w z r) + (∫ r in (0 : ℝ)..R, amplitudeMeanDensity w a r) + J R := by
    rw [← hFTC,← intervalIntegral.integral_add hPhI hAmI,← intervalIntegral.integral_add hboth hJi]
    exact intervalIntegral.integral_congr_Ioo_of_le hR.le fun r hr ↦ H r hr.1
  rw [hEq,← hflux R hR,flux,mean_mass,mass]
  dsimp only [m,a]
  ring

end GPFilament.DiscCoercivity
