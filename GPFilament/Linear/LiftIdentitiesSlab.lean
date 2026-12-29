/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.PhaseFormData
import all GPFilament.Analysis.Sobolev
import all GPFilament.Analysis.SchrodingerCauchy
import all GPFilament.Conclusion.NonlinearAlgebra

/-! # The moving operator preserves the smooth Sobolev slab class -/

@[expose] public noncomputable section

open Set
open scoped ContDiff ComplexConjugate InnerProductSpace Laplacian

namespace GPFilament.LiftIdentities

open Moving Sobolev Schrodinger

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "U" => ℝ³ → ℝ → ℂ

theorem slab_add {T : ℝ} (hT : 0 < T) {F G : U}
    (hF : IsSlabSobolev T F) (hG : IsSlabSobolev T G) : IsSlabSobolev T (F + G) := by
  simpa only [sub_neg_eq_add] using slab_sub hT hF (Conclusion.slab_neg hT hG)

private theorem slab_sum {T : ℝ} (hT : 0 < T) {F : Fin 3 → U}
    (hF : ∀ i, IsSlabSobolev T (F i)) : IsSlabSobolev T (∑ i, F i) := by
  rw [Fin.sum_univ_three]
  exact slab_add hT (slab_add hT (hF 0) (hF 1)) (hF 2)

private theorem coefficient_mul {T : ℝ} (hT : 0 < T) {A F : U}
    (hA : IsSlabBounded T A) (hF : IsSlabSobolev T F) : IsSlabSobolev T (A * F) :=
  (slab_products hT hA hF hF).1

private theorem scale {T : ℝ} (hT : 0 < T) (z : ℂ) {F : U}
    (hF : IsSlabSobolev T F) : IsSlabSobolev T ((fun _ _ ↦ z) * F) :=
  coefficient_mul hT (scale_bounded T z) hF

theorem operator_sobolev {c T : ℝ} (hT : 0 < T) {V : U} {Y : ℝ³ → ℝ → ℝ³}
    {θ : ℝ³ → ℝ → ℝ} (H : IsMovingData T V Y θ) {h : U} (hh : IsSlabSobolev T h) :
    IsSlabSobolev T (fun x t ↦ movingOperator c (V · t) (Y · t) (θ · t) (h · t) x) := by
  let Yi (i : Fin 3) : U := fun x t ↦ (Y x t i : ℂ)
  let th : U := fun x t ↦ (θ x t : ℂ)
  let lap : U := ∑ i, space T i (space T i h)
  let along : U := ∑ i, Yi i * space T i h
  let divTerm : U := ∑ i, space T i (Yi i) * h
  let tr := along + (fun _ _ ↦ (1/2 : ℂ)) * divTerm - (fun _ _ ↦ Complex.I) * (th * h)
  let B := V * ((fun x t ↦ conj (V x t)) * h)
  let C := V * (V * fun x t ↦ conj (h x t))
  have hlap : IsSlabSobolev T lap := slab_sum hT (fun i ↦ space_sobolev hT (space_sobolev hT hh i) i)
  have halong : IsSlabSobolev T along := slab_sum hT
    (fun i ↦ coefficient_mul hT (H.velocity i) (space_sobolev hT hh i))
  have hdiv : IsSlabSobolev T divTerm := slab_sum hT (fun i ↦
    coefficient_mul hT (dir_bounded hT (H.velocity i) (EuclideanSpace.single i 1, 0)) hh)
  have htr : IsSlabSobolev T tr := slab_sub hT (slab_add hT halong (scale hT (1/2) hdiv))
    (scale hT Complex.I (coefficient_mul hT H.phase hh))
  have hB : IsSlabSobolev T B := coefficient_mul hT H.field
    (coefficient_mul hT (Conclusion.bounded_conj hT H.field) hh)
  have hC : IsSlabSobolev T C := coefficient_mul hT H.field
    (coefficient_mul hT H.field (Conclusion.slab_conj hT hh))
  have hpoly : IsSlabSobolev T
      (((fun _ _ ↦ (2 : ℂ)) * B - h - lap) + C + (fun _ _ ↦ Complex.I * c) * tr) :=
    slab_add hT (slab_add hT (slab_sub hT (slab_sub hT (scale hT 2 hB) hh) hlap) hC)
      (scale hT (Complex.I * c) htr)
  apply SlabEq.sobolev _ hpoly
  intro x t ht
  have he (i : Fin 3) : space T i (Yi i) x t =
      (dx (E := ℝ) i (fun x ↦ Y x t i) x : ℂ) :=
    congrFun ((space_eq hT (H.velocity i).1 i ht).trans (dx_ofReal
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).differentiable.comp
        ((smooth_velocity H ht).differentiable (by simp))) i)) x
  have hs (i : Fin 3) : space T i h x t = dx i (h · t) x :=
    congrFun (space_eq hT hh.1 i ht) x
  have htEq : tr x t = transport (Y · t) (θ · t) (h · t) x := by
    rw [transport_eq_sum]
    simp only [transportWeight, div_eq_sum ((smooth_velocity H ht).differentiable (by simp)),
      tr, along, divTerm, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
      hs, he, Yi, th, Fin.sum_univ_three, Complex.ofReal_add, Complex.ofReal_div,
      Complex.ofReal_ofNat]
    ring
  have hlEq : lap x t = (Δ (h · t)) x := by
    rw [laplacian_eq_sum (slab_smooth_slice hT hh ht).1]
    simp only [lap, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [congrFun (space_eq hT (space_sobolev hT hh i).1 i ht) x, space_eq hT hh.1 i ht]
  simp only [movingOperator, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, hlEq, htEq, B, C]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  apply Complex.ext <;>
    simp only [real_inner_complex, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im] <;> norm_num <;> ring

end GPFilament.LiftIdentities
