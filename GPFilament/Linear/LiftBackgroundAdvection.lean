/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftBackgroundScalar
import GPFilament.Phase.Derivatives
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-! # Bounds for the gradient and time rate of an advected scalar -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.LiftBackground

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ³ × ℝ
local notation "Slab" T => Set.prod (univ : Set ℝ³) (Icc (0 : ℝ) T)

def slabMotion (T : ℝ) (W : Q → ℝ³) (g : Q → ℝ) (p : Q) : ℝ :=
  fderivWithin ℝ g (Slab T) p (W p,1)

theorem slab_fderiv_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T t : ℝ} {g : ℝ³ → ℝ → E} {x : ℝ³} (hT : 0 < T)
    (ht : t ∈ Icc 0 T) (hg : ContDiffWithinAt ℝ ∞ (uncurry g) (Slab T) (x,t)) (v : Q) :
    fderivWithin ℝ (uncurry g) (Slab T) (x,t) v =
      fderiv ℝ (g · t) x v.1 + v.2 • derivWithin (g x) (Icc 0 T) t := by
  rw [← space_fderivWithin ht hg,← time_fderivWithin hT ht hg,← map_smul,← map_add]
  congr 1
  ext <;> simp

theorem slab_motion_smooth {T : ℝ} (hT : 0 < T) {W : Q → ℝ³} {g : Q → ℝ}
    {p : Q} (hp : p ∈ Slab T)
    (hg : ContDiffWithinAt ℝ ∞ g (Slab T) p) (hW : ContDiffWithinAt ℝ ∞ W (Slab T) p) :
    ContDiffWithinAt ℝ ∞ (slabMotion T W g) (Slab T) p :=
  (hg.fderivWithin_right (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)) (by simp) hp).clm_apply
    (hW.prodMk contDiffWithinAt_const)

theorem slab_motion_bounds {T : ℝ} (hT : 0 < T) {W : Q → ℝ³} {g : Q → ℝ}
    {p : Q} (hp : p ∈ Slab T)
    (hg : ContDiffWithinAt ℝ ∞ g (Slab T) p) (hW : ContDiffWithinAt ℝ ∞ W (Slab T) p)
    {G₁ G₂ W₀ W₁ : ℝ} (hW₀ : ‖W p‖ ≤ W₀)
    (hW₁ : ‖fderivWithin ℝ W (Slab T) p‖ ≤ W₁)
    (hG₁ : ‖fderivWithin ℝ g (Slab T) p‖ ≤ G₁)
    (hG₂ : ‖iteratedFDerivWithin ℝ 2 g (Slab T) p‖ ≤ G₂) :
    |slabMotion T W g p| ≤ G₁ * max W₀ 1 ∧
      ‖fderivWithin ℝ (slabMotion T W g) (Slab T) p‖ ≤ G₂ * max W₀ 1 + G₁*W₁ := by
  let S := Slab T
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have hV : ‖(W p,(1:ℝ))‖ ≤ max W₀ 1 := by rw [Prod.norm_def,norm_one]; exact max_le_max hW₀ le_rfl
  have hd := ((hg.fderivWithin_right hS (by simp : (∞:ℕ∞ω)+1 ≤ ∞) hp).differentiableWithinAt
    (by simp)).hasFDerivWithinAt
  have hw := (hW.differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hD₁ : 0 ≤ G₁ := (norm_nonneg _).trans hG₁
  have hD₂ : ‖fderivWithin ℝ (fderivWithin ℝ g S) S p‖ ≤ G₂ := by
    rw [← norm_iteratedFDerivWithin_one _ (hS p hp),norm_iteratedFDerivWithin_fderivWithin hS hp]
    exact hG₂
  constructor
  · rw [← Real.norm_eq_abs,slabMotion]
    exact ((fderivWithin ℝ g S p).le_opNorm _).trans
      (mul_le_mul hG₁ hV (norm_nonneg _) hD₁)
  · have H := (hd.clm_apply (hw.prodMk (hasFDerivWithinAt_const (1:ℝ) p S))).fderivWithin (hS p hp)
    change fderivWithin ℝ (slabMotion T W g) S p = _ at H
    rw [H]
    have hG₂₀ := (norm_nonneg _).trans hG₂
    have hW₁₀ := (norm_nonneg _).trans hW₁
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    change ‖fderivWithin ℝ g S p (fderivWithin ℝ W S p u,0) +
      fderivWithin ℝ (fderivWithin ℝ g S) S p u (W p,1)‖ ≤ _
    have hwu : ‖(fderivWithin ℝ W S p u,(0:ℝ))‖ ≤ W₁*‖u‖ := by
      rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
      exact ((fderivWithin ℝ W S p).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right hW₁ (norm_nonneg _))
    have hgu : ‖fderivWithin ℝ (fderivWithin ℝ g S) S p u‖ ≤ G₂*‖u‖ :=
      ((fderivWithin ℝ (fderivWithin ℝ g S) S p).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right hD₂ (norm_nonneg _))
    refine ((norm_add_le ..).trans (add_le_add
      (((fderivWithin ℝ g S p).le_opNorm _).trans (mul_le_mul hG₁ hwu (norm_nonneg _) hD₁))
      (((fderivWithin ℝ (fderivWithin ℝ g S) S p u).le_opNorm _).trans
        (mul_le_mul hgu hV (norm_nonneg _) (by positivity))))).trans_eq (by ring)

end GPFilament.LiftBackground
