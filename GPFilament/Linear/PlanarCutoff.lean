/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.PlanarDensities
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # A logarithmic partition for localising the planar energy -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace GPFilament.PlanarCoercivity

def angle (ρ r : ℝ) : ℝ := Real.pi / 2 * Real.smoothTransition (Real.log (max 1 r / ρ) / Real.log ρ)

theorem angle_zero {ρ r : ℝ} (hρ : 1 < ρ) (hr : r ≤ ρ) : angle ρ r = 0 := by
  have hρ₀ : 0 < ρ := zero_lt_one.trans hρ
  have hmax : max 1 r ≤ ρ := max_le hρ.le hr
  have hlog := Real.log_nonpos (show 0 ≤ max 1 r / ρ by positivity) ((div_le_one hρ₀).2 hmax)
  simp [angle,Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hlog (Real.log_pos hρ).le)]

theorem angle_end {ρ r : ℝ} (hρ : 1 < ρ) (hr : ρ ^ 2 ≤ r) : angle ρ r = Real.pi / 2 := by
  have hρ₀ : 0 < ρ := zero_lt_one.trans hρ
  have ha : ρ ≤ max 1 r / ρ := (le_div_iff₀ hρ₀).2 (by simpa only [pow_two] using hr.trans (le_max_right 1 r))
  have hlog := Real.log_le_log hρ₀ ha
  simp [angle,Real.smoothTransition.one_of_one_le ((le_div_iff₀ (Real.log_pos hρ)).2 (by simpa using hlog))]

theorem angle_smooth {ρ : ℝ} (hρ : 1 < ρ) : ContDiff ℝ 1 (angle ρ) := by
  apply contDiff_iff_contDiffAt.2
  intro r
  by_cases hr : r < ρ
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hr] with x hx using angle_zero hρ hx.le
  · have hr' : 1 < r := hρ.trans_le (le_of_not_gt hr)
    have he : angle ρ =ᶠ[𝓝 r] fun x ↦ Real.pi / 2 * Real.smoothTransition (Real.log (x / ρ) / Real.log ρ) := by
      filter_upwards [Ioi_mem_nhds hr'] with x hx using by simp [angle,max_eq_right hx.le]
    have hne : r / ρ ≠ 0 := div_ne_zero (zero_lt_one.trans hr').ne' (zero_lt_one.trans hρ).ne'
    have hc : ContDiffAt ℝ 1 (fun x ↦ Real.pi / 2 * Real.smoothTransition (Real.log (x / ρ) / Real.log ρ)) r := by
      fun_prop (discharger := exact hne)
    exact hc.congr_of_eventuallyEq he

theorem angle_deriv_zero {ρ r : ℝ} (hρ : 1 < ρ) (hr : r < ρ) : deriv (angle ρ) r = 0 := by
  have he : angle ρ =ᶠ[𝓝 r] fun _ ↦ 0 := by
    filter_upwards [Iio_mem_nhds hr] with x hx using angle_zero hρ hx.le
  rw [he.deriv_eq,deriv_const]

theorem exists_angle_bound : ∃ K > (0 : ℝ), ∀ ρ > 1, ∀ r ≥ ρ,
    |deriv (angle ρ) r| ≤ K / (r * Real.log ρ) := by
  have hc : Continuous (deriv Real.smoothTransition) := Real.smoothTransition.contDiff.continuous_deriv_one
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) (hc.abs.continuousOn :
    ContinuousOn (fun t ↦ |deriv Real.smoothTransition t|) (Icc 0 1))
  let C := 1 + |deriv Real.smoothTransition x|
  have hC : 0 < C := by dsimp [C]; positivity
  have hu (t : ℝ) : |deriv Real.smoothTransition t| ≤ C := by
    rcases lt_or_ge t 0 with ht | ht
    · have he : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ 0 := by
        filter_upwards [Iio_mem_nhds ht] with y hy using Real.smoothTransition.zero_of_nonpos hy.le
      rw [he.deriv_eq,deriv_const,abs_zero]
      exact hC.le
    · rcases le_or_gt t 1 with ht' | ht'
      · exact (hx ⟨ht,ht'⟩).trans (by dsimp [C]; linarith)
      · have he : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ 1 := by
          filter_upwards [Ioi_mem_nhds ht'] with y hy using Real.smoothTransition.one_of_one_le hy.le
        rw [he.deriv_eq,deriv_const,abs_zero]
        exact hC.le
  refine ⟨Real.pi / 2 * C,by positivity,?_⟩
  intro ρ hρ r hr
  have hr' := hρ.trans_le hr
  have hr₀ := zero_lt_one.trans hr'
  have hρ₀ := zero_lt_one.trans hρ
  have ht := ((Real.hasDerivAt_log (div_ne_zero hr₀.ne' hρ₀.ne')).comp r ((hasDerivAt_id' r).div_const ρ)).div_const (Real.log ρ)
  have hstep := (Real.smoothTransition.contDiff.differentiable (n := 1) (by simp)
    (Real.log (r / ρ) / Real.log ρ)).hasDerivAt
  have h := (hstep.comp r ht).const_mul (Real.pi / 2)
  change HasDerivAt (fun x ↦ Real.pi / 2 * Real.smoothTransition (Real.log (x / ρ) / Real.log ρ)) _ r at h
  have he : angle ρ =ᶠ[𝓝 r] fun x ↦ Real.pi / 2 * Real.smoothTransition (Real.log (x / ρ) / Real.log ρ) := by
    filter_upwards [Ioi_mem_nhds hr'] with x hx using by simp [angle,max_eq_right hx.le]
  rw [he.deriv_eq,h.deriv]
  have hlog : 0 < Real.log ρ := Real.log_pos hρ
  have hd : (r / ρ)⁻¹ * (1 / ρ) / Real.log ρ = 1 / (r * Real.log ρ) := by
    field_simp [hr₀.ne',hρ₀.ne',hlog.ne']
  simp only [hd,abs_mul,abs_of_pos (show 0 < Real.pi / 2 by positivity),
    abs_of_pos (show 0 < 1 / (r * Real.log ρ) by positivity)]
  calc
    _ ≤ Real.pi / 2 * (C * (1 / (r * Real.log ρ))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hu _) (by positivity)) (by positivity)
    _ = _ := by ring

def innerCut (ρ : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ := Real.cos (angle ρ r) * f r

def outerCut (ρ : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ := Real.sin (angle ρ r) * f r

def cutError (ρ : ℝ) (α β : ℝ → ℝ) (r : ℝ) : ℝ := deriv (angle ρ) r ^ 2 * mass α β r * r

theorem innerCut_smooth {ρ : ℝ} (hρ : 1 < ρ) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (innerCut ρ f) := ((Real.contDiff_cos.comp (angle_smooth hρ)).mul hf)

theorem outerCut_smooth {ρ : ℝ} (hρ : 1 < ρ) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (outerCut ρ f) := ((Real.contDiff_sin.comp (angle_smooth hρ)).mul hf)

theorem cut_deriv_sq {ρ : ℝ} (hρ : 1 < ρ) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (r : ℝ) :
    deriv (innerCut ρ f) r ^ 2 + deriv (outerCut ρ f) r ^ 2 =
      deriv f r ^ 2 + deriv (angle ρ) r ^ 2 * f r ^ 2 := by
  have ha := ((angle_smooth hρ).differentiable (by simp) r).hasDerivAt
  have hd := (hf.differentiable (by simp) r).hasDerivAt
  have h₁ := ((Real.hasDerivAt_cos (angle ρ r)).comp r ha).fun_mul hd
  have h₂ := ((Real.hasDerivAt_sin (angle ρ r)).comp r ha).fun_mul hd
  change HasDerivAt (innerCut ρ f) _ r at h₁
  change HasDerivAt (outerCut ρ f) _ r at h₂
  rw [h₁.deriv,h₂.deriv]
  simp only [Function.comp_apply]
  have ht := Real.sin_sq_add_cos_sq (angle ρ r)
  nlinarith [congrArg (· * deriv f r ^ 2) ht,congrArg (· * (deriv (angle ρ) r ^ 2 * f r ^ 2)) ht]

theorem cut_mass (ρ : ℝ) (α β : ℝ → ℝ) (r : ℝ) :
    mass (innerCut ρ α) (innerCut ρ β) r + mass (outerCut ρ α) (outerCut ρ β) r = mass α β r := by
  unfold mass innerCut outerCut
  have ht := Real.sin_sq_add_cos_sq (angle ρ r)
  nlinarith [congrArg (· * (α r ^ 2 + β r ^ 2)) ht]

theorem cut_product (ρ : ℝ) (α β : ℝ → ℝ) (r : ℝ) :
    innerCut ρ α r * innerCut ρ β r + outerCut ρ α r * outerCut ρ β r = α r * β r := by
  unfold innerCut outerCut
  nlinarith [congrArg (· * (α r * β r)) (Real.sin_sq_add_cos_sq (angle ρ r))]

theorem cut_identities {ρ : ℝ} (hρ : 1 < ρ) (w : ℝ → ℝ) (k : ℕ) {α β : ℝ → ℝ}
    (hα : ContDiff ℝ 1 α) (hβ : ContDiff ℝ 1 β) (r : ℝ) :
    blockDensity w k (innerCut ρ α) (innerCut ρ β) r + blockDensity w k (outerCut ρ α) (outerCut ρ β) r =
        blockDensity w k α β r + cutError ρ α β r ∧
      blockEnergy w k (innerCut ρ α) (innerCut ρ β) r + blockEnergy w k (outerCut ρ α) (outerCut ρ β) r =
        blockEnergy w k α β r + cutError ρ α β r := by
  have hda := cut_deriv_sq hρ hα r
  have hdb := cut_deriv_sq hρ hβ r
  have hm := cut_mass ρ α β r
  have hp := cut_product ρ α β r
  have hb := cut_product ρ β β r
  simp only [← pow_two] at hb
  have hθ :
      (((k : ℝ) ^ 2 + 1) * mass (innerCut ρ α) (innerCut ρ β) r - 4 * (k : ℝ) * (innerCut ρ α r * innerCut ρ β r)) / r ^ 2 +
      (((k : ℝ) ^ 2 + 1) * mass (outerCut ρ α) (outerCut ρ β) r - 4 * (k : ℝ) * (outerCut ρ α r * outerCut ρ β r)) / r ^ 2 =
      (((k : ℝ) ^ 2 + 1) * mass α β r - 4 * (k : ℝ) * (α r * β r)) / r ^ 2 := by
    rw [← add_div,← add_sub_add_comm,← mul_add,← mul_add,hm,hp]
  have hM := congrArg (· / (1 + r ^ 2)) hm
  rw [add_div] at hM
  unfold mass at hm hθ hM
  constructor
  · simp only [blockDensity,cutError,mass]
    linear_combination r * hda + r * hdb + r * hθ - (1 - w r ^ 2) * r * hm + 2 * w r ^ 2 * r * hb
  · simp only [blockEnergy,cutError,mass]
    linear_combination r * hda + r * hdb + r * hθ + r * hM + w r ^ 2 * r * hb

theorem cut_error_bound {ρ K : ℝ} (hρ : 1 < ρ) (hK : 0 < K)
    (hbound : ∀ r ≥ ρ, |deriv (angle ρ) r| ≤ K / (r * Real.log ρ))
    (w : ℝ → ℝ) (k : ℕ) (α β : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    cutError ρ α β r ≤ (2 * K ^ 2 / (Real.log ρ) ^ 2) * blockEnergy w k α β r := by
  rcases lt_or_ge r ρ with hr' | hr'
  · rw [cutError,angle_deriv_zero hρ hr']
    simpa using mul_nonneg (by positivity : 0 ≤ 2 * K ^ 2 / (Real.log ρ) ^ 2) (blockEnergy_nonneg w k α β hr)
  have hr₀ : 0 < r := (zero_lt_one.trans hρ).trans_le hr'
  have hl : 0 < Real.log ρ := Real.log_pos hρ
  have hM : 0 ≤ mass α β r := by unfold mass; positivity
  have h := pow_le_pow_left₀ (abs_nonneg _) (hbound r hr') 2
  rw [sq_abs] at h
  have hmass := energy_mass (w := w) (k := k) (α := α) (β := β) (hρ.le.trans hr')
  calc
    _ ≤ (K / (r * Real.log ρ)) ^ 2 * (mass α β r * r) := by
      rw [cutError,mul_assoc]
      exact mul_le_mul_of_nonneg_right h (mul_nonneg hM hr)
    _ = (2 * K ^ 2 / (Real.log ρ) ^ 2) * (mass α β r / (2 * r)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hmass (by positivity)

end GPFilament.PlanarCoercivity
