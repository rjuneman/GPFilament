/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.DiscFourier

/-! # Polar slices and their Fourier coefficients as functions of the radius -/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Real Set
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.DiscCoercivity

open EuclideanSpace
open GLSolvability (frequency continuous_frequency norm_frequency)

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

def gauge (t : ℝ) : ℂ := -Complex.I * frequency (-1) t

def slice (z : ℝ² → ℂ) (p : ℝ × ℝ) : ℂ := gauge p.2 * z (polar p.1 p.2)

def radial (u : ℝ × ℝ → ℂ) (r t : ℝ) : ℂ := polarPartial 0 u (r,t)

def angular (u : ℝ × ℝ → ℂ) (r t : ℝ) : ℂ := polarPartial 1 u (r,t) + Complex.I * u (r,t)

def radialCoeff (u : ℝ × ℝ → ℂ) (n : ℤ) (r : ℝ) : ℂ := coeff (fun t ↦ u (r,t)) n

theorem gauge_smooth : ContDiff ℝ 1 gauge := by
  unfold gauge frequency
  have ho : ContDiff ℝ 1 (fun t : ℝ ↦ (t : ℂ)) := Complex.ofRealCLM.contDiff
  have he : ContDiff ℂ 1 Complex.exp := Complex.contDiff_exp
  exact contDiff_const.mul ((he.restrict_scalars ℝ).comp ((contDiff_const.mul ho).mul contDiff_const))

theorem gauge_norm (t : ℝ) : ‖gauge t‖ = 1 := by simp [gauge,norm_frequency]

theorem gauge_deriv (t : ℝ) : HasDerivAt gauge (-Complex.I * gauge t) t := by
  have h := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id' t)).const_mul (-1 : ℂ)).mul_const Complex.I
  have h' := h.cexp.const_mul (-Complex.I)
  unfold gauge frequency
  convert h' using 1
  · push_cast
    rfl
  · simp only [Function.comp_apply,Complex.ofRealCLM_apply]
    push_cast
    ring

theorem slice_smooth {z : ℝ² → ℂ} (hz : ContDiff ℝ 1 z) : ContDiff ℝ 1 (slice z) :=
  (gauge_smooth.comp contDiff_snd).mul (hz.comp (contDiff_polarMap.of_le (by simp)))

theorem slice_periodic (z : ℝ² → ℂ) (r : ℝ) : Periodic (fun t ↦ slice z (r,t)) (2 * Real.pi) := by
  intro t
  simp [slice,gauge,frequency_periodic (-1) t,polar,Real.sin_add_two_pi,Real.cos_add_two_pi]

theorem radial_hasDerivAt {u : ℝ × ℝ → ℂ} {r t : ℝ} (hu : DifferentiableAt ℝ u (r,t)) :
    HasDerivAt (fun s : ℝ ↦ u (s,t)) (radial u r t) r :=
  hu.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id' r).prodMk (hasDerivAt_const r t))

theorem angular_hasDerivAt {u : ℝ × ℝ → ℂ} {r t : ℝ} (hu : DifferentiableAt ℝ u (r,t)) :
    HasDerivAt (fun s : ℝ ↦ u (r,s)) (polarPartial 1 u (r,t)) t :=
  hu.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t r).prodMk (hasDerivAt_id' t))

theorem partial_continuous {u : ℝ × ℝ → ℂ} (hu : ContDiff ℝ 1 u) (j : Fin 2) :
    Continuous (polarPartial j u) := hu.continuous_fderiv (by simp) |>.clm_apply continuous_const

theorem contDiff_radialCoeff {u : ℝ × ℝ → ℂ} (hu : ContDiff ℝ 1 u) (n : ℤ) :
    ContDiff ℝ 1 (radialCoeff u n) ∧
      ∀ r, deriv (radialCoeff u n) r = coeff (radial u r) n := by
  let F (r t : ℝ) := frequency (-n) t * u (r,t)
  let D (r t : ℝ) := frequency (-n) t * radial u r t
  have hFc : Continuous F.uncurry := ((continuous_frequency _).comp continuous_snd).mul hu.continuous
  have hDc : Continuous D.uncurry := ((continuous_frequency _).comp continuous_snd).mul (partial_continuous hu 0)
  have hI : Continuous (fun r ↦ ∫ t in -Real.pi..Real.pi, D r t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hDc _ _
  have hd (r : ℝ) : HasDerivAt (radialCoeff u n) (coeff (radial u r) n) r := by
    have hJ : Icc (r-1) (r+1) ∈ 𝓝 r := Icc_mem_nhds (by linarith) (by linarith)
    obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Icc (r-1) (r+1) ×ˢ Icc (-Real.pi) Real.pi) hDc.continuousOn
    have hFc' (s : ℝ) : Continuous (F s) := hFc.comp (continuous_const.prodMk continuous_id)
    have hDc' (s : ℝ) : Continuous (D s) := hDc.comp (continuous_const.prodMk continuous_id)
    have hdiff (s t : ℝ) : HasDerivAt (fun a ↦ F a t) (D s t) s :=
      (radial_hasDerivAt (hu.differentiable (by simp) (s,t))).const_mul _
    have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (a := -Real.pi) (b := Real.pi) (F := F) (F' := D) (bound := fun _ ↦ B) hJ
      (.of_forall fun s ↦ (hFc' s).aestronglyMeasurable) ((hFc' r).intervalIntegrable _ _)
      (hDc' r).aestronglyMeasurable (ae_of_all _ fun t ht s hs ↦ by
        rw [uIoc_of_le (neg_le_self Real.pi_pos.le)] at ht
        exact hB (s,t) ⟨hs,Ioc_subset_Icc_self ht⟩) intervalIntegrable_const
      (ae_of_all _ fun t _ s _ ↦ hdiff s t)
    have hh := h.2.const_smul ((2 * Real.pi)⁻¹ : ℝ)
    have hev : radialCoeff u n = fun s ↦ (2 * Real.pi)⁻¹ • ∫ t in -Real.pi..Real.pi, F s t := funext fun s ↦ coeff_eq _ _
    rw [hev,coeff_eq,average]
    exact hh
  have he (r : ℝ) : deriv (radialCoeff u n) r = coeff (radial u r) n := (hd r).deriv
  refine ⟨contDiff_one_iff_deriv.2 ⟨fun r ↦ (hd r).differentiableAt,?_⟩,he⟩
  change Continuous (fun r ↦ deriv (radialCoeff u n) r)
  simp_rw [he,coeff_eq,average]
  exact continuous_const.smul hI

theorem angular_coeff {u : ℝ × ℝ → ℂ} (hu : ContDiff ℝ 1 u) {r : ℝ}
    (hp : Periodic (fun t ↦ u (r,t)) (2 * Real.pi)) (n : ℤ) :
    coeff (angular u r) n = ((n : ℂ) + 1) * Complex.I * radialCoeff u n r := by
  have he : (fun t ↦ polarPartial 1 u (r,t)) = deriv (fun t ↦ u (r,t)) :=
    funext fun t ↦ (angular_hasDerivAt (hu.differentiable (by simp) (r,t))).deriv.symm
  have hf : ContDiff ℝ 1 (fun t ↦ u (r,t)) := hu.comp (contDiff_const.prodMk contDiff_id)
  change coeff (fun t ↦ polarPartial 1 u (r,t) + Complex.I * u (r,t)) n = _
  have ha : Continuous (fun t ↦ polarPartial 1 u (r,t)) := (partial_continuous hu 1).comp (continuous_const.prodMk continuous_id)
  have hb : Continuous (fun t ↦ Complex.I * u (r,t)) := continuous_const.mul hf.continuous
  rw [coeff_add ha hb,he,coeff_deriv hf hp,coeff_const_mul,radialCoeff]
  ring

/-- The two real blocks indexed by the predecessor of their positive frequency. -/
def alpha (u : ℝ × ℝ → ℂ) (n : ℕ) (j : Fin 2) (r : ℝ) : ℝ :=
  let p := radialCoeff u ((n : ℤ) + 1) r
  let q := radialCoeff u (-((n : ℤ) + 1)) r
  if j = 0 then (p + q).re else (q - p).im

def beta (u : ℝ × ℝ → ℂ) (n : ℕ) (j : Fin 2) (r : ℝ) : ℝ :=
  let p := radialCoeff u ((n : ℤ) + 1) r
  let q := radialCoeff u (-((n : ℤ) + 1)) r
  if j = 0 then (q - p).re else (p + q).im

def meanPhase (u : ℝ × ℝ → ℂ) (r : ℝ) : ℝ := (radialCoeff u 0 r).re

def meanAmplitude (u : ℝ × ℝ → ℂ) (r : ℝ) : ℝ := (radialCoeff u 0 r).im

theorem alpha_smooth {u : ℝ × ℝ → ℂ} (hu : ContDiff ℝ 1 u) (n : ℕ) (j : Fin 2) : ContDiff ℝ 1 (alpha u n j) := by
  have hp := (contDiff_radialCoeff hu (n + 1)).1
  have hq := (contDiff_radialCoeff hu (-(n + 1))).1
  by_cases hj : j = 0
  · rw [show alpha u n j = fun r ↦ (radialCoeff u (n + 1) r + radialCoeff u (-(n + 1)) r).re from
      funext fun r ↦ by simp [alpha,hj]]
    exact Complex.reCLM.contDiff.comp (hp.add hq)
  · rw [show alpha u n j = fun r ↦ (radialCoeff u (-(n + 1)) r - radialCoeff u (n + 1) r).im from
      funext fun r ↦ by simp [alpha,hj]]
    exact Complex.imCLM.contDiff.comp (hq.sub hp)

theorem beta_smooth {u : ℝ × ℝ → ℂ} (hu : ContDiff ℝ 1 u) (n : ℕ) (j : Fin 2) : ContDiff ℝ 1 (beta u n j) := by
  have hp := (contDiff_radialCoeff hu (n + 1)).1
  have hq := (contDiff_radialCoeff hu (-(n + 1))).1
  by_cases hj : j = 0
  · rw [show beta u n j = fun r ↦ (radialCoeff u (-(n + 1)) r - radialCoeff u (n + 1) r).re from
      funext fun r ↦ by simp [beta,hj]]
    exact Complex.reCLM.contDiff.comp (hq.sub hp)
  · rw [show beta u n j = fun r ↦ (radialCoeff u (n + 1) r + radialCoeff u (-(n + 1)) r).im from
      funext fun r ↦ by simp [beta,hj]]
    exact Complex.imCLM.contDiff.comp (hp.add hq)

theorem meanPhase_smooth {u : ℝ × ℝ → ℂ} (hu : ContDiff ℝ 1 u) : ContDiff ℝ 1 (meanPhase u) :=
  Complex.reCLM.contDiff.comp (contDiff_radialCoeff hu 0).1

theorem meanAmplitude_smooth {u : ℝ × ℝ → ℂ} (hu : ContDiff ℝ 1 u) : ContDiff ℝ 1 (meanAmplitude u) :=
  Complex.imCLM.contDiff.comp (contDiff_radialCoeff hu 0).1

theorem slice_origin (z : ℝ² → ℂ) (n : ℤ) :
    radialCoeff (slice z) n 0 = if n = -1 then -Complex.I * z 0 else 0 := by
  have hp (t : ℝ) : polar 0 t = (0 : ℝ²) := by ext i; fin_cases i <;> simp [polar]
  simp only [radialCoeff,slice,gauge,hp]
  have he : (fun t ↦ -Complex.I * frequency (-1) t * z 0) = fun t ↦ frequency (-1) t * (-Complex.I * z 0) := by
    ext t
    ring
  simp only [he,coeff_frequency_mul,coeff_constant,sub_eq_zero]

theorem mean_origin (z : ℝ² → ℂ) : meanPhase (slice z) 0 = 0 ∧ meanAmplitude (slice z) 0 = 0 := by
  simp [meanPhase,meanAmplitude,slice_origin]

theorem block_origin (z : ℝ² → ℂ) (n : ℕ) (j : Fin 2) :
    alpha (slice z) n j 0 = beta (slice z) n j 0 ∧ (n ≠ 0 → alpha (slice z) n j 0 = 0) := by
  have hp : (n : ℤ) + 1 ≠ -1 := by omega
  by_cases hn : n = 0 <;> by_cases hj : j = 0 <;> simp [alpha,beta,slice_origin,hn,hj,hp]

end GPFilament.DiscCoercivity
