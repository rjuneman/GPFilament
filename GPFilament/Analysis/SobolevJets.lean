/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.SobolevCutoff
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Spatial slices and estimates of higher jets -/

@[expose] public section

open MeasureTheory Set Function
open scoped ContDiff

noncomputable section

namespace GPFilament.Sobolev

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => ℝ³ × ℝ
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Set.Icc (0 : ℝ) T)

theorem norm_jet_jet {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set E} (hs : UniqueDiffOn ℝ s)
    (f : E → F) {p : E} (hp : p ∈ s) (k j : ℕ) :
    ‖iteratedFDerivWithin ℝ j (iteratedFDerivWithin ℝ k f s) s p‖ =
      ‖iteratedFDerivWithin ℝ (k+j) f s p‖ := by
  induction j generalizing k with
  | zero => simp
  | succ j ih =>
    rw [← norm_iteratedFDerivWithin_fderivWithin hs hp, fderivWithin_iteratedFDerivWithin]
    rw [LinearIsometryEquiv.norm_iteratedFDerivWithin_comp_left _ _ hs hp, ih]
    rw [Nat.add_zero, Nat.succ_add, Nat.add_succ]

private def timeSlice (t : ℝ) : ℝ³ →ᴬ[ℝ] P :=
  (ContinuousLinearMap.id ℝ ℝ³).toContinuousAffineMap.prod (ContinuousAffineMap.const ℝ ℝ³ t)

private theorem timeSlice_norm (t : ℝ) : ‖(timeSlice t).contLinear‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  change ‖(x, (0 : ℝ))‖ ≤ 1 * ‖x‖
  simp [Prod.norm_def]

private theorem timeSlice_preimage {T t : ℝ} (ht : t ∈ Icc 0 T) :
    timeSlice t ⁻¹' (slab T) = univ := eq_univ_iff_forall.mpr fun x ↦ ⟨mem_univ x,ht⟩

private theorem norm_slice_jet {T t : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : P → E} (hf : ContDiffOn ℝ ∞ f (slab T))
    (j : ℕ) (x : ℝ³) :
    ‖iteratedFDeriv ℝ j (fun y : ℝ³ ↦ f (y,t)) x‖ ≤ ‖iteratedFDerivWithin ℝ j f (slab T) (x,t)‖ := by
  have hp := timeSlice_preimage ht
  have h := (hf.ftaylorSeriesWithin (slab_uniqueDiff hT)).comp_continuousAffineMap (timeSlice t)
  rw [hp] at h
  have he := h.eq_iteratedFDerivWithin_of_uniqueDiffOn (by simp : (j : ℕ∞ω) ≤ ∞)
    uniqueDiffOn_univ (mem_univ x)
  rw [iteratedFDerivWithin_univ] at he
  change ‖iteratedFDeriv ℝ j (f ∘ timeSlice t) x‖ ≤ _
  rw [← he]
  exact ((iteratedFDerivWithin ℝ j f (slab T) (x,t)).norm_compContinuousLinearMap_le
    (fun _ ↦ (timeSlice t).contLinear)).trans
      (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ timeSlice_norm t)))

private theorem eval_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} (u : Fin k → E) :
    ‖ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ E) ℂ u‖ ≤ ∏ i, ‖u i‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun L ↦ ?_
  exact (L.le_opNorm u).trans_eq (mul_comm _ _)

private theorem norm_eval_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    (u : Fin k → E) {s : Set E} (hs : UniqueDiffOn ℝ s) {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f s)
    {p : E} (hp : p ∈ s) (j : ℕ) :
    ‖iteratedFDerivWithin ℝ j (fun y ↦ iteratedFDerivWithin ℝ k f s y u) s p‖ ≤
      (∏ i, ‖u i‖) * ‖iteratedFDerivWithin ℝ (k+j) f s p‖ := by
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ E) ℂ u
  change ‖iteratedFDerivWithin ℝ j (L ∘ iteratedFDerivWithin ℝ k f s) s p‖ ≤ _
  refine (L.norm_iteratedFDerivWithin_comp_left
    ((hf p hp).iteratedFDerivWithin_right (m := ∞) hs (by simp) hp) hs hp (by simp)).trans ?_
  rw [norm_jet_jet hs f hp]
  exact mul_le_mul_of_nonneg_right (eval_norm u) (norm_nonneg _)

theorem evaluated_spatial_jet {f : ℝ³ → ℂ} (hf : IsSobolevSmooth f) {k : ℕ} (u : Fin k → ℝ³) :
    IsSobolevSmooth (fun x ↦ iteratedFDeriv ℝ k f x u) ∧
    ∀ j, (∫ x, ‖iteratedFDeriv ℝ j (fun y ↦ iteratedFDeriv ℝ k f y u) x‖^2) ≤
      (∏ i, ‖u i‖)^2 * ∫ x, ‖iteratedFDeriv ℝ (k+j) f x‖^2 := by
  let g (x : ℝ³) := iteratedFDeriv ℝ k f x u
  let M := ∏ i, ‖u i‖
  have hg : ContDiff ℝ ∞ g :=
    (ContinuousMultilinearMap.apply ℝ _ ℂ u).contDiff.comp (hf.1.iteratedFDeriv_right (by simp))
  have h (j : ℕ) (x : ℝ³) : ‖iteratedFDeriv ℝ j g x‖ ≤ M * ‖iteratedFDeriv ℝ (k+j) f x‖ := by
    simpa only [iteratedFDerivWithin_univ] using
      norm_eval_jet u uniqueDiffOn_univ hf.1.contDiffOn (mem_univ x) j
  have hi (j : ℕ) := square_integral_comparison
    (hg.continuous_iteratedFDeriv (m := j) (by simp)).aestronglyMeasurable
    ((hf.2 (k+j)).const_mul (M^2)) (fun x ↦
      (pow_le_pow_left₀ (norm_nonneg _) (h j x) 2).trans_eq (by rw [mul_pow]))
  exact ⟨⟨hg, fun j ↦ (hi j).1⟩, fun j ↦ (hi j).2.trans_eq (integral_const_mul _ _)⟩

private theorem evaluated_slab_jet {T t : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T)
    {F : ℝ³ → ℝ → ℂ} (hF : IsSlabSobolev T F) {k : ℕ} (u : Fin k → P) :
    IsSobolevSmooth (fun x ↦ slabJet T k F x t u) ∧
    ∀ j, (∫ x, ‖iteratedFDeriv ℝ j (fun y ↦ slabJet T k F y t u) x‖^2) ≤
      (∏ i, ‖u i‖)^2 * ∫ x, ‖slabJet T (k+j) F x t‖^2 := by
  let f (p : P) := iteratedFDerivWithin ℝ k (uncurry F) (slab T) p u
  let g (x : ℝ³) := f (x,t)
  let M := ∏ i, ‖u i‖
  have hf : ContDiffOn ℝ ∞ f (slab T) := by
    intro p hp
    have hj := (hF.1 p hp).iteratedFDerivWithin_right (i := k) (m := ∞) (slab_uniqueDiff hT) (by simp) hp
    exact hj.continuousLinearMap_comp (ContinuousMultilinearMap.apply ℝ _ ℂ u)
  have hg : ContDiff ℝ ∞ g := contDiffOn_univ.mp (hf.comp (by fun_prop)
    (fun x _ ↦ ⟨mem_univ x,ht⟩))
  have h (j : ℕ) (x : ℝ³) : ‖iteratedFDeriv ℝ j g x‖ ≤ M * ‖slabJet T (k+j) F x t‖ :=
    (norm_slice_jet hT ht hf j x).trans
      (norm_eval_jet u (slab_uniqueDiff hT) hF.1 (show (x,t) ∈ slab T from ⟨mem_univ x,ht⟩) j)
  have hi (j : ℕ) := square_integral_comparison
    (hg.continuous_iteratedFDeriv (m := j) (by simp)).aestronglyMeasurable
    (((hF.2 (k+j)).choose_spec t ht).1.const_mul (M^2)) (fun x ↦
      (pow_le_pow_left₀ (norm_nonneg _) (h j x) 2).trans_eq (by rw [mul_pow]))
  exact ⟨⟨hg, fun j ↦ (hi j).1⟩, fun j ↦ (hi j).2.trans_eq (integral_const_mul _ _)⟩

theorem spatial_jet_sup : ∃ C ≥ 0, ∀ {f : ℝ³ → ℂ}, IsSobolevSmooth f → ∀ k m,
    k+2 ≤ m → ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ C*hNorm m f := by
  obtain ⟨K,hK⟩ := sobolev_sup
  let B := max K 0
  have hB : 0 ≤ B := le_max_right _ _
  refine ⟨3*B, by positivity, ?_⟩
  intro f hf k m hk x
  have hnon := hNorm_nonneg m f
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun u ↦ ?_
  let g (y : ℝ³) := iteratedFDeriv ℝ k f y u
  let M := ∏ i, ‖u i‖
  obtain ⟨hg,h⟩ := evaluated_spatial_jet hf u
  have hN : hNorm 2 g ≤ 3*(M*hNorm m f) := by
    rw [← show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num]
    apply hNorm_le_of_jets (m := 2) (f := g) (by positivity)
    intro j hj
    rw [mul_pow]
    exact (h j).trans (mul_le_mul_of_nonneg_left (jet_integral_le_hNorm_sq (by omega) f) (sq_nonneg _))
  calc
    ‖g x‖ ≤ K * hNorm 2 g := hK hg x
    _ ≤ B * (3*(M*hNorm m f)) := mul_le_mul (le_max_left _ _) hN (hNorm_nonneg _ _) hB
    _ = _ := by ring

theorem slab_jet_sup : ∃ C ≥ 0, ∀ {T A : ℝ} {F : ℝ³ → ℝ → ℂ}, 0 < T → IsSlabSobolev T F →
    ∀ k, (∀ j ≤ 2, SlabBound T (k+j) A F) → ∀ x t, t ∈ Icc 0 T →
      ‖slabJet T k F x t‖ ≤ C*√A := by
  obtain ⟨K,hK⟩ := sobolev_sup
  let B := max K 0
  have hB : 0 ≤ B := le_max_right _ _
  refine ⟨3*B, by positivity, ?_⟩
  intro T A F hT hF k hA x t ht
  have hA₀ : 0 ≤ A := (integral_nonneg (fun _ ↦ sq_nonneg _)).trans (hA 0 (by decide) t ht).2
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun u ↦ ?_
  let g (y : ℝ³) := slabJet T k F y t u
  let M := ∏ i, ‖u i‖
  obtain ⟨hg,h⟩ := evaluated_slab_jet hT ht hF u
  have hN : hNorm 2 g ≤ 3*(M*√A) := by
    rw [← show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num]
    apply hNorm_le_of_jets (m := 2) (f := g) (by positivity)
    intro j hj
    rw [mul_pow, Real.sq_sqrt hA₀]
    exact (h j).trans (mul_le_mul_of_nonneg_left (hA j hj t ht).2 (sq_nonneg _))
  calc
    ‖g x‖ ≤ K * hNorm 2 g := hK hg x
    _ ≤ B * (3*(M*√A)) := mul_le_mul (le_max_left _ _) hN (hNorm_nonneg _ _) hB
    _ = _ := by ring

end GPFilament.Sobolev

end
