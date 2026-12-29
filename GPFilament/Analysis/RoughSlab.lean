/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.RoughSobolev
import all GPFilament.Analysis.FreeEnergy
import all GPFilament.Analysis.Sobolev

/-! # Continuous Sobolev paths from smooth slabs -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Function FourierTransform TemperedDistribution InnerProductSpace
open scoped ContDiff Topology ComplexConjugate Laplacian BesselPotentialSpace SchwartzMap Real

namespace GPFilament.Rough

open Schrodinger Sobolev

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => ℝ³ × ℝ
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Set.Icc (0 : ℝ) T)

private theorem constant_slab {T : ℝ} (hT : 0 < T) {f : ℝ³ → ℂ}
    (hf : IsSobolevSmooth f) : IsSlabSobolev T (fun x _ ↦ f x) := by
  let L : P →L[ℝ] ℝ³ := ContinuousLinearMap.fst ℝ ℝ³ ℝ
  have hc : ContDiff ℝ ∞ (f ∘ L) := hf.1.comp L.contDiff
  refine ⟨hc.contDiffOn, fun k ↦ ?_⟩
  let C := ‖L‖ ^ k
  refine ⟨C^2 * ∫ x, ‖iteratedFDeriv ℝ k f x‖^2, fun t ht ↦ ?_⟩
  have hB (x : ℝ³) : ‖slabJet T k (fun y _ ↦ f y) x t‖^2 ≤
      C^2 * ‖iteratedFDeriv ℝ k f x‖^2 := by
    change ‖iteratedFDerivWithin ℝ k (f ∘ L) (slab T) (x,t)‖^2 ≤ _
    rw [iteratedFDerivWithin_eq_iteratedFDeriv (slab_uniqueDiff hT) (hc.of_le (by simp)).contDiffAt
      ⟨mem_univ _,ht⟩, L.iteratedFDeriv_comp_right hf.1 (x,t) (by simp)]
    have hh := (iteratedFDeriv ℝ k f x).norm_compContinuousLinearMap_le (fun _ ↦ L)
    simp only [Finset.prod_const, Finset.card_univ,Fintype.card_fin] at hh
    rw [mul_comm] at hh
    exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans_eq (mul_pow _ _ _)
  have h := square_integral_comparison (slice_continuous (F := fun x _ ↦ f x) hT hc.contDiffOn k ht).aestronglyMeasurable
    ((hf.2 k).const_mul (C^2)) hB
  exact ⟨h.1, by simpa only [integral_const_mul] using h.2⟩

theorem smooth_slab_slice {T : ℝ} (hT : 0 < T) {F : ℝ³ → ℝ → ℂ}
    (hF : IsSlabSobolev T F) {t : ℝ} (ht : t ∈ Icc 0 T) : IsSobolevSmooth (F · t) :=
  space_slice_smooth hT hF ht

/-- View the spatial slices of a smooth slab as an H¹-valued function. -/
def slabSobolev {T : ℝ} (hT : 0 < T) {F : ℝ³ → ℝ → ℂ}
    (hF : IsSlabSobolev T F) (t : ℝ) : H^{1}(ℝ³) :=
  open Classical in if ht : t ∈ Icc 0 T then smoothSobolev (smooth_slab_slice hT hF ht) else 0

theorem slabSobolev_apply {T : ℝ} (hT : 0 < T) {F : ℝ³ → ℝ → ℂ}
    (hF : IsSlabSobolev T F) {t : ℝ} (ht : t ∈ Icc 0 T) :
    slabSobolev hT hF t = smoothSobolev (smooth_slab_slice hT hF ht) := by
  rw [slabSobolev,dite_eq_left ht]

theorem continuousOn_slabSobolev {T : ℝ} (hT : 0 < T) {F : ℝ³ → ℝ → ℂ}
    (hF : IsSlabSobolev T F) : ContinuousOn (slabSobolev hT hF) (Icc 0 T) := by
  intro t ht
  rw [ContinuousWithinAt,tendsto_iff_norm_sub_tendsto_zero]
  let G (x : ℝ³) (_ : ℝ) := F x t
  have hG := constant_slab hT (smooth_slab_slice hT hF ht)
  have hFG : IsSlabSobolev T (F-G) := slab_sub hT hF hG
  have hlim := (hNorm_continuous hT hFG 1) t ht
  change Tendsto (fun s ↦ hNorm 1 ((F-G) · s)) (𝓝[Icc 0 T] t) (𝓝 (hNorm 1 ((F-G) · t))) at hlim
  have h₀ : (fun x ↦ (F-G) x t) = 0 := by ext x; exact sub_self _
  rw [h₀] at hlim
  have hz : hNorm 1 (0 : ℝ³ → ℂ) = 0 := by simp [hNorm]
  rw [hz] at hlim
  apply squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) _ hlim
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [slabSobolev_apply hT hF hs,slabSobolev_apply hT hF ht]
  have h := smoothSobolev_sub (smooth_slab_slice hT hF hs) (smooth_slab_slice hT hF ht)
    (smooth_slab_slice hT hFG hs)
  rw [← h]
  exact (norm_comparison_smooth (smooth_slab_slice hT hFG hs)).1

end GPFilament.Rough

end
