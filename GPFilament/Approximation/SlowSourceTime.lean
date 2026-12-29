/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.SlowSourceKernel
import GPFilament.Approximation.FarSourceAnalytic

@[expose] public noncomputable section

open Set Function MeasureTheory
open scoped ContDiff

namespace GPFilament.SlowExterior

open FarSource
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def fastTime (c : ℝ) (f : Field) : Field := fun x τ ↦ f x (c*τ)

def timeLinear (c : ℝ) : (ℝ³ × ℝ) →L[ℝ] (ℝ³ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ³ ℝ).prod (c • ContinuousLinearMap.snd ℝ ℝ³ ℝ)

theorem physical_mem {T c τ : ℝ} (hc : 0 < c) (hτ : τ ∈ Icc 0 (T/c)) :
    c*τ ∈ Icc 0 T := ⟨mul_nonneg hc.le hτ.1,by
      rw [mul_comm]; exact (le_div_iff₀ hc).mp hτ.2⟩

theorem timeLinear_le {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) : ‖timeLinear c‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  change ‖(z.1,c*z.2)‖ ≤ 1*‖z‖
  simp only [Prod.norm_def,norm_mul,Real.norm_of_nonneg hc,one_mul]
  exact max_le (le_max_left _ _) ((mul_le_of_le_one_left (norm_nonneg _) hc').trans (le_max_right _ _))

theorem weighted_time {T c A : ℝ} {m : ℕ} {w : ℝ³ → ℝ} {f : Field}
    (hT : 0 < T) (hc : 0 < c) (hc' : c ≤ 1) (hf : Weighted T m A w f) :
    Weighted (T/c) m A w (fastTime c f) := by
  let Q := (timeLinear c).toContinuousAffineMap
  have hm : MapsTo Q (slab (T/c)) (slab T) := fun _ hz ↦ ⟨mem_univ _,physical_mem hc hz.2⟩
  have h := (show FarPhase.Bounds m (slab T) (uncurry f) (fun z ↦ A*w z.1) from
    ⟨hf.1,fun k hk z hz ↦ hf.2.2 k hk z.1 z.2 hz.2⟩).affine Q
      (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT))
      (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc (div_pos hT hc))) hm (timeLinear_le hc.le hc')
  exact ⟨h.smooth,hf.2.1,fun k hk x τ hτ ↦ h.bound k hk _ ⟨mem_univ _,hτ⟩⟩

theorem rate_fastTime {T c : ℝ} {f : Field} (hT : 0 < T) (hc : 0 < c)
    (hf : Smooth T f) (x : ℝ³) {τ : ℝ} (hτ : τ ∈ Icc 0 (T/c)) :
    rate (T/c) (fastTime c f) x τ = c * rate T f x (c*τ) := by
  have H := time_derivative hT hf x (physical_mem hc hτ)
  have hc' : HasDerivWithinAt (fun τ : ℝ ↦ c*τ) c (Icc 0 (T/c)) τ := by
    simpa using ((hasDerivAt_id τ).const_mul c).hasDerivWithinAt
  have hm : MapsTo (fun τ ↦ c*τ) (Icc 0 (T/c)) (Icc 0 T) := fun _ h ↦ physical_mem hc h
  have D := (H.comp τ hc' hm).derivWithin (uniqueDiffOn_Icc (div_pos hT hc) τ hτ)
  change derivWithin (fun u ↦ f x (c*u)) (Icc 0 (T/c)) τ = c * derivWithin (f x) (Icc 0 T) (c*τ)
  simpa only [mul_comm,Function.comp_def,rate,slabRate] using D

theorem weighted_scaled_fast {T c a A : ℝ} {n : ℕ} {w : ℝ³ → ℝ} {f F : Field}
    (hT : 0 < T) (hc : 0 < c) (hc' : c ≤ 1) (ha : 0 ≤ a)
    (hw : ∀ x, 0 ≤ w x) (h : Weighted T (n+1) A w f)
    (he : ∀ x τ, τ ∈ Icc 0 (T/c) → F x τ = a*f x (c*τ)) :
    Weighted (T/c) (n+1) (a*A) w F ∧ Weighted (T/c) n (a*c*A) w (rate (T/c) F) := by
  have ht := div_pos hT hc
  have H := weighted_time hT hc hc' h
  have HF := weighted_scale ht a H
  refine ⟨(HF.congr he).mono le_rfl (by rw [abs_of_nonneg ha]) hw,?_⟩
  have HR := weighted_scale ht (a*c) (weighted_time hT hc hc' (h.rate hT))
  refine (HR.congr (g := rate (T/c) F) (fun x τ hτ ↦ ?_)).mono le_rfl
    (by rw [abs_of_nonneg (mul_nonneg ha hc.le)]) hw
  have he' : ∀ x τ, τ ∈ Icc 0 (T/c) → F x τ = (a • fastTime c f) x τ := he
  rw [rate_congr he' x hτ,rate_scale ht a H.1 x hτ,rate_fastTime hT hc h.1 x hτ]
  exact (mul_assoc _ _ _).symm

theorem fast_factor {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    0 < ε * |Real.log ε| / √2 ∧ ε * |Real.log ε| / √2 ≤ 1 := by
  have hl := Real.log_neg hε (by linarith : ε < 1)
  have hs : (1:ℝ) ≤ √2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hl' := Real.log_le_sub_one_of_pos (inv_pos.mpr hε)
  rw [Real.log_inv] at hl'
  have H := mul_le_mul_of_nonneg_left hl' hε.le
  rw [mul_sub,mul_inv_cancel₀ hε.ne',mul_one] at H
  refine ⟨div_pos (mul_pos hε (abs_pos.mpr hl.ne)) (by positivity),?_⟩
  rw [div_le_one (by positivity),abs_of_neg hl]
  linarith

end GPFilament.SlowExterior
