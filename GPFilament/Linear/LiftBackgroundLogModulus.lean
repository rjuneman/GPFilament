/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftBackgroundScalar
public import GPFilament.Linear.LiftBackgroundLogSlope
import GPFilament.Linear.PhaseFormJets
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # The real material logarithmic derivative and the density rate -/

@[expose] public noncomputable section

open Set Metric Function Filter ContinuousLinearMap
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.LiftBackground

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ³ × ℝ
local notation "Slab" T => Set.prod (univ : Set ℝ³) (Icc (0 : ℝ) T)

def logModulus (B : FilamentData) (x : ℝ³) (t : ℝ) : ℝ := Real.log ‖B.V x t‖

theorem logModulus_smooth_at {B : FilamentData} {t : ℝ} {x : ℝ³} (ht : t ∈ Icc 0 B.T)
    (hV : ContDiffOn ℝ ∞ (uncurry B.V) (Slab B.T)) (hx : B.V x t ≠ 0) :
    ContDiffWithinAt ℝ ∞ (uncurry (logModulus B)) (Slab B.T) (x,t) := by
  have H := (hV (x,t) ⟨mem_univ _,ht⟩).norm ℝ hx
  exact (Real.contDiffAt_log.mpr (norm_ne_zero_iff.mpr hx)).comp_contDiffWithinAt (x,t) H

theorem logModulus_at {w : ℝ → ℝ} {K : ℝ} {P : ℕ} {B : FilamentData}
    {μ : ℝ → ℝ² → ℝ → ℂ} {t s : ℝ} {y : ℝ²}
    (hw : IsVortexProfile w) (h : IsTubeBackground w K P B μ t)
    (hr : B.r₁ / 2 < ‖y‖) (hy : ‖y‖ < 8 * B.d / B.ε) :
    logModulus B (B.point t s y) t = Real.log (w ‖y‖) + (μ s y t).re := by
  have hr₀ := (div_pos (zero_lt_one.trans_le h.scales.2.1) (by norm_num)).trans hr
  rw [logModulus,norm_field_at hw h s hr hy,Real.log_mul (hw.pos hr₀).ne' (Real.exp_pos _).ne',
    Real.log_exp]

theorem log_norm_fderivWithin {S : Set Q} {p : Q} {v : Q → ℂ}
    (hS : UniqueDiffWithinAt ℝ S p) (hv : DifferentiableWithinAt ℝ v S p) (hn : v p ≠ 0)
    (u : Q) :
    fderivWithin ℝ (fun p ↦ Real.log ‖v p‖) S p u =
      ((fderivWithin ℝ v S p u) / v p).re := by
  have hd := hv.hasFDerivWithinAt.norm_sq
  have hrad : 0 < ‖v p‖ ^ 2 := pow_pos (norm_pos_iff.mpr hn) 2
  have hlog := (Real.hasDerivAt_log hrad.ne').comp_hasFDerivWithinAt p hd
  have hf := hlog.const_smul (1/2 : ℝ)
  have he : (fun p ↦ (1/2 : ℝ) * Real.log (‖v p‖ ^ 2)) = (fun p ↦ Real.log ‖v p‖) := by
    funext p
    rw [Real.log_pow]
    ring
  change HasFDerivWithinAt (fun p ↦ (1/2 : ℝ) * Real.log (‖v p‖ ^ 2)) _ S p at hf
  rw [he] at hf
  rw [hf.fderivWithin hS,PhaseForm.real_div]
  simp only [smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,innerSL_apply_apply]
  ring

theorem scalar_density_identity {B : FilamentData} {t : ℝ} {x : ℝ³} (hT : 0 < B.T)
    (ht : t ∈ Icc 0 B.T) (hV : ContDiffOn ℝ ∞ (uncurry B.V) (Slab B.T))
    (hx : B.V x t ≠ 0) :
    densityMotion B.T B.V B.Y B.θ x t =
      2 * scalarMotion B.T B.Y (logModulus B) x t + fieldDivergence (B.Y · t) x := by
  let S := Slab B.T
  have hu := (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)) (x,t) ⟨mem_univ _,ht⟩
  have hV' := hV (x,t) ⟨mem_univ _,ht⟩
  have h := log_norm_fderivWithin hu (hV'.differentiableWithinAt (by simp)) hx (B.Y x t,1)
  change fderivWithin ℝ (uncurry (logModulus B)) S (x,t) (B.Y x t,1) =
    (fderivWithin ℝ (uncurry B.V) S (x,t) (B.Y x t,1) / B.V x t).re at h
  rw [material_direction hT ht (logModulus_smooth_at ht hV hx),
    material_direction hT ht hV'] at h
  unfold scalarMotion densityMotion backgroundDefect at *
  rw [mul_div_assoc, ← PhaseForm.real_div,h]
  rw [sub_div,mul_div_cancel_right₀ _ hx]
  simp [Complex.sub_re]

theorem material_field_direction_bound {B : FilamentData} {t : ℝ} {x : ℝ³} (hT : 0 < B.T)
    (ht : t ∈ Icc 0 B.T) (hV : ContDiffOn ℝ ∞ (uncurry B.V) (Slab B.T))
    (hx : B.V x t ≠ 0) {A C H : ℝ}
    (hA : |scalarMotion B.T B.Y (logModulus B) x t| ≤ A)
    (hC : |phaseMotion B.T B.V B.Y B.θ x t| ≤ C) (hH : |B.θ x t| ≤ H) :
    ‖fderivWithin ℝ (uncurry B.V) (Slab B.T) (x,t) (B.Y x t,1) / B.V x t‖ ≤ A+C+H := by
  let W := fderivWithin ℝ (uncurry B.V) (Slab B.T) (x,t) (B.Y x t,1) / B.V x t
  have hV' := hV (x,t) ⟨mem_univ _,ht⟩
  have hu := (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)) (x,t) ⟨mem_univ _,ht⟩
  have hRe : W.re = scalarMotion B.T B.Y (logModulus B) x t := by
    unfold scalarMotion
    rw [← material_direction hT ht (logModulus_smooth_at ht hV hx)]
    exact (log_norm_fderivWithin hu (hV'.differentiableWithinAt (by simp)) hx _).symm
  have hIm : W.im = phaseMotion B.T B.V B.Y B.θ x t + B.θ x t := by
    rw [phaseMotion,← PhaseForm.imag_div,backgroundDefect,sub_div,
      mul_div_cancel_right₀ _ hx]
    unfold W
    rw [material_direction hT ht hV']
    simp [Complex.sub_im]
  have hW : W = (W.re : ℂ) + (W.im : ℂ) * Complex.I := Complex.re_add_im W |>.symm
  change ‖W‖ ≤ _
  rw [hW]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,hRe,hIm]
  exact (add_le_add hA ((abs_add_le ..).trans (add_le_add hC hH))).trans_eq (by ring)

end GPFilament.LiftBackground
