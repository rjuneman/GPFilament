/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Conclusion.Higher
import all GPFilament.Conclusion.HigherCommutation
import all GPFilament.Analysis.SchrodingerCauchy
import all GPFilament.Analysis.SchrodingerPicard
import all GPFilament.Analysis.SchrodingerJets
import all GPFilament.Analysis.FreeEnergy

/-! # The rescaled residual and its exact polynomial remainder -/

@[expose] public section

open MeasureTheory Set Function
open scoped ContDiff ComplexConjugate Laplacian

noncomputable section

namespace GPFilament

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => ℝ³ × ℝ
local notation "U" => ℝ³ → ℝ → ℂ
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Icc (0 : ℝ) T)

/-- The residual of the rescaled Gross–Pitaevskii equation. -/
def rescaledResidual (c T : ℝ) (v : U) (x : ℝ³) (t : ℝ) : ℂ :=
  Complex.I * c * derivWithin (v x) (Icc 0 T) t + (Δ (v · t)) x + (1 - ‖v x t‖^2) • v x t

namespace Conclusion

open Sobolev Schrodinger

private theorem slab_neg {T : ℝ} (hT : 0 < T) {W : U} (hW : IsSlabSobolev T W) :
    IsSlabSobolev T (-W) := by
  simpa only [zero_sub] using slab_sub hT (zero_sobolev T) hW

private theorem slab_mul {T : ℝ} (hT : 0 < T) {F G : U} (hF : IsSlabSobolev T F) (hG : IsSlabSobolev T G) :
    IsSlabSobolev T (F*G) := (slab_products hT (scale_bounded T 0) hF hG).2.1

private theorem slab_conj {T : ℝ} (hT : 0 < T) {W : U} (hW : IsSlabSobolev T W) :
    IsSlabSobolev T (conjugate W) := (slab_products hT (scale_bounded T 0) hW hW).2.2.1

private theorem bounded_conj {T : ℝ} (hT : 0 < T) {W : U} (hW : IsSlabBounded T W) :
    IsSlabBounded T (conjugate W) := by
  refine ⟨Complex.conjLIE.toContinuousLinearEquiv.contDiff.comp_contDiffOn hW.1,fun k ↦ ?_⟩
  obtain ⟨A,hA⟩ := hW.2 k
  refine ⟨A, fun x t ht ↦ ?_⟩
  have hh := Complex.conjLIE.norm_iteratedFDerivWithin_comp_left (uncurry W) (slab_uniqueDiff hT)
    (show (x,t) ∈ slab T from ⟨mem_univ _,ht⟩) k
  exact hh.trans_le (hA x t ht)

private theorem bounded_sub {T : ℝ} (hT : 0 < T) {F G : U} (hF : IsSlabBounded T F)
    (hG : IsSlabBounded T G) : IsSlabBounded T (F-G) := by
  refine ⟨hF.1.sub hG.1,fun k ↦ ?_⟩
  obtain ⟨A,hA⟩ := hF.2 k
  obtain ⟨B,hB⟩ := hG.2 k
  refine ⟨A+B,fun x t ht ↦ ?_⟩
  rw [slabJet_sub hT hF.1 hG.1 k x ht]
  exact (norm_sub_le _ _).trans (add_le_add (hA x t ht) (hB x t ht))

private theorem bounded_mul {T : ℝ} (hT : 0 < T) {F G : U} (hF : IsSlabBounded T F)
    (hG : IsSlabBounded T G) : IsSlabBounded T (F*G) := by
  refine ⟨hF.1.mul hG.1,fun k ↦ ?_⟩
  choose A hA using hF.2
  choose B hB using hG.2
  refine ⟨∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * |A j| * |B (k-j)|,fun x t ht ↦ ?_⟩
  change ‖iteratedFDerivWithin ℝ k (uncurry F * uncurry G) (slab T) (x,t)‖ ≤ _
  refine (norm_iteratedFDerivWithin_mul_le hF.1 hG.1 (slab_uniqueDiff hT)
    (show (x,t) ∈ slab T from ⟨mem_univ _,ht⟩) (by simp)).trans ?_
  apply Finset.sum_le_sum
  intro j hj
  change (k.choose j : ℝ) * ‖slabJet T j F x t‖ * ‖slabJet T (k-j) G x t‖ ≤ _
  exact mul_le_mul (mul_le_mul_of_nonneg_left ((hA j x t ht).trans (le_abs_self _)) (Nat.cast_nonneg _))
    ((hB (k-j) x t ht).trans (le_abs_self _)) (norm_nonneg _) (by positivity)

private def linearA (V : U) : U := 1 - (fun _ _ ↦ (2:ℂ))*(V*conjugate V)

private def linearB (V : U) : U := 0 - V*V

private def remainder (V W : U) : U :=
  -(conjugate V * (W*W) + (fun _ _ ↦ (2:ℂ))*V*(conjugate W*W) + (conjugate W*W)*W)

private theorem linearA_eq (V : U) : linearA V = fun x t ↦ (1:ℂ) - 2*(↑‖V x t‖ : ℂ)^2 := by
  funext x t
  change 1 - 2*(V x t * conj (V x t)) = _
  rw [Complex.mul_conj']

private theorem linearB_eq (V : U) : linearB V = fun x t ↦ -V x t^2 := by
  funext x t
  change (0:ℂ) - V x t * V x t = _
  ring

private theorem linear_coeff_bounded {T : ℝ} (hT : 0 < T) {V : U} (hV : IsSlabBounded T V) :
    IsSlabBounded T (linearA V) ∧ IsSlabBounded T (linearB V) :=
  ⟨bounded_sub hT (scale_bounded T 1) (bounded_mul hT (scale_bounded T 2)
    (bounded_mul hT hV (bounded_conj hT hV))),
   bounded_sub hT (scale_bounded T 0) (bounded_mul hT hV hV)⟩

private theorem remainder_sobolev {T : ℝ} (hT : 0 < T) {V W : U}
    (hV : IsSlabBounded T V) (hW : IsSlabSobolev T W) : IsSlabSobolev T (remainder V W) := by
  have hP := slab_mul hT (slab_conj hT hW) hW
  exact slab_neg hT (slab_add hT
    (slab_add hT (slab_products hT (bounded_conj hT hV) (slab_mul hT hW hW) hW).1
      (slab_products hT (bounded_mul hT (scale_bounded T 2) hV) hP hW).1)
    (slab_mul hT hP hW))

private theorem exact_of_remainder {c T : ℝ} (hT : 0 < T) {V W : U}
    (hV : IsSlabBounded T V) (hW : IsSlabSobolev T W)
    (he : IsSchrodingerSolution c T (linearA V) (linearB V)
      (-(rescaledResidual c T V + remainder V W)) W) {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ³) :
    rescaledResidual c T (V+W) x t = 0 := by
  have hv : ContDiff ℝ ∞ (V · t) := contDiffOn_univ.mp
    (hV.1.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun x _ ↦ ⟨mem_univ x,ht⟩))
  have hw := (space_slice_smooth hT hW ht).1
  have hh := he x t ht
  change Complex.I * c * derivWithin (W x) (Icc 0 T) t + (Δ (W · t)) x +
    (1-2*(V x t*conj (V x t))) * W x t + (0-V x t*V x t)*conj (W x t) =
      -(rescaledResidual c T V x t + - (conj (V x t)*(W x t*W x t) +
        2*V x t*(conj (W x t)*W x t) + (conj (W x t)*W x t)*W x t)) at hh
  unfold rescaledResidual at hh ⊢
  change Complex.I * c * derivWithin (V x + W x) (Icc 0 T) t + (Δ ((V · t)+(W · t))) x +
    (1-‖V x t+W x t‖^2) • (V x t+W x t) = 0
  rw [derivWithin_add (time_hasDeriv hT hV.1 x ht).differentiableWithinAt
    (time_hasDeriv hT hW.1 x ht).differentiableWithinAt,
    ContDiffAt.laplacian_add ((hv.of_le (by simp)).contDiffAt) ((hw.of_le (by simp)).contDiffAt)]
  simp only [Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_pow,
    ← Complex.mul_conj',map_add] at hh ⊢
  linear_combination hh

end Conclusion

end GPFilament

end
