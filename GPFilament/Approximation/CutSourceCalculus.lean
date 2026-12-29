/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FarResidualPhase

/-! # Joint smoothness of the partial derivatives on the time slab -/

@[expose] public noncomputable section

open Set Filter Function InnerProductSpace
open scoped ContDiff Topology InnerProductSpace Laplacian

namespace GPFilament.CutSource

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ³ × ℝ
local notation "e" => fun j : Fin 3 ↦ (EuclideanSpace.single j 1 : ℝ³)

open FarResidual (slab time_slice space_slice)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Smooth (T : ℝ) (f : ℝ³ → ℝ → E) := ContDiffOn ℝ ∞ (uncurry f) (slab T)

def direction (T : ℝ) (w : Q) (f : ℝ³ → ℝ → E) (x : ℝ³) (t : ℝ) : E :=
  fderivWithin ℝ (uncurry f) (slab T) (x,t) w

theorem partial_smooth {T : ℝ} (hT : 0 < T) {f : ℝ³ → ℝ → E} (hf : Smooth T f) (w : Q) :
    Smooth T (direction T w f) :=
  (hf.fderivWithin (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)) (by simp)).clm_apply contDiffOn_const

theorem partial_time {T t : ℝ} (hT : 0 < T) {f : ℝ³ → ℝ → E} (hf : Smooth T f) (x : ℝ³)
    (ht : t ∈ Icc 0 T) : direction T (0,1) f x t = derivWithin (f x) (Icc 0 T) t := by
  have H := (hf.differentiableOn (by simp) (x,t) ⟨mem_univ _,ht⟩).hasFDerivWithinAt
  have h := (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  exact ((H.comp_hasDerivWithinAt t h.hasDerivWithinAt
    (fun _ hv ↦ ⟨mem_univ _,hv⟩)).derivWithin (uniqueDiffOn_Icc hT t ht)).symm

theorem partial_space {T t : ℝ} {f : ℝ³ → ℝ → E} (hf : Smooth T f) (x w : ℝ³)
    (ht : t ∈ Icc 0 T) : direction T (w,0) f x t = fderiv ℝ (f · t) x w := by
  have H := (hf.differentiableOn (by simp) (x,t) ⟨mem_univ _,ht⟩).hasFDerivWithinAt
  have h := hasFDerivAt_prodMk_left (𝕜 := ℝ) x t
  have hmap : MapsTo (fun y : ℝ³ ↦ (y,t)) univ (slab T) := fun _ _ ↦ ⟨mem_univ _,ht⟩
  have hd := H.comp x h.hasFDerivWithinAt hmap
  rw [hasFDerivWithinAt_univ] at hd
  exact (congrArg (fun A : ℝ³ →L[ℝ] E ↦ A w) hd.fderiv).symm

theorem rate_smooth {T : ℝ} (hT : 0 < T) {f : ℝ³ → ℝ → E} (hf : Smooth T f) :
    Smooth T (fun x t ↦ derivWithin (f x) (Icc 0 T) t) :=
  (partial_smooth hT hf (0,1)).congr (fun p hp ↦ (partial_time hT hf p.1 hp.2).symm)

theorem space_smooth {T : ℝ} (hT : 0 < T) {f : ℝ³ → ℝ → E} (hf : Smooth T f) (w : ℝ³) :
    Smooth T (fun x t ↦ fderiv ℝ (f · t) x w) :=
  (partial_smooth hT hf (w,0)).congr (fun p hp ↦ (partial_space hf p.1 w hp.2).symm)

private theorem laplacian_slice {f : ℝ³ → E} (hf : ContDiff ℝ ∞ f) (x : ℝ³) :
    (Δ f) x = ∑ j : Fin 3, fderiv ℝ (fun y ↦ fderiv ℝ f y (e j)) x (e j) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin 3) ℝ)]
  apply Finset.sum_congr rfl
  intro j _
  rw [EuclideanSpace.basisFun_apply,iteratedFDeriv_two_apply]
  have H := ((ContinuousLinearMap.apply ℝ E (e j)).hasFDerivAt.comp x
    ((hf.fderiv_right (m := 1) (by simp)).differentiable (by simp) x).hasFDerivAt).fderiv
  have H' := (congrArg (fun D : ℝ³ →L[ℝ] E ↦ D (e j)) H).symm
  change fderiv ℝ (fderiv ℝ f) x (e j) (e j) = fderiv ℝ (fun y ↦ fderiv ℝ f y (e j)) x (e j) at H'
  simpa only [Matrix.cons_val_zero,Matrix.cons_val_one] using H'

theorem laplacian_smooth {T : ℝ} (hT : 0 < T) {f : ℝ³ → ℝ → E} (hf : Smooth T f) :
    Smooth T (fun x t ↦ (Δ (f · t)) x) := by
  have H : ContDiffOn ℝ ∞
      (fun p : Q ↦ ∑ j : Fin 3, fderiv ℝ (fun y ↦ fderiv ℝ (f · p.2) y (e j)) p.1 (e j)) (slab T) :=
    ContDiffOn.sum (fun j _ ↦ space_smooth hT (space_smooth hT hf (e j)) (e j))
  exact H.congr (fun p hp ↦ laplacian_slice (space_slice hf hp.2) p.1)

theorem residual_smooth {ε T : ℝ} (hT : 0 < T) {u : ℝ³ → ℝ → ℂ} (hu : Smooth T u) :
    Smooth T (gpResidual ε T u) := by
  have hnorm := (contDiff_norm_sq (𝕜 := ℝ) (E := ℂ)).comp_contDiffOn hu
  exact (((rate_smooth hT hu).const_smul Complex.I).const_smul (ε ^ 2 * |Real.log ε|)).add
    ((laplacian_smooth hT hu).const_smul (ε ^ 2)) |>.add ((contDiffOn_const.sub hnorm).smul hu)

end GPFilament.CutSource
