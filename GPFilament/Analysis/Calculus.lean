/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.Sobolev
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Data.Nat.Choose.Bounds

/-! # Products in the smooth Sobolev classes -/

@[expose] public section

open MeasureTheory Set Function
open scoped ContDiff ComplexConjugate

noncomputable section

namespace GPFilament

open Sobolev

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Set.Icc (0 : ℝ) T)

private theorem square_sum_bound {X E ι : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {f : X → E} {g : ι → X → ℝ} (s : Finset ι) {A : ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : ∀ i ∈ s, Integrable (fun x ↦ g i x ^ 2) μ ∧
      (∫ x, g i x ^ 2 ∂μ) ≤ A^2) (h : ∀ x, ‖f x‖ ≤ ∑ i ∈ s, g i x) :
    Integrable (fun x ↦ ‖f x‖^2) μ ∧ (∫ x, ‖f x‖^2 ∂μ) ≤ ((s.card : ℝ)*A)^2 := by
  have hi := (integrable_finsetSum s fun i hi ↦ (hg i hi).1).const_mul (s.card : ℝ)
  obtain ⟨hj,hj'⟩ := square_integral_comparison hf hi (fun x ↦
    (pow_le_pow_left₀ (norm_nonneg _) (h x) 2).trans (sq_sum_le_card_mul_sum_sq (s := s) (f := fun i ↦ g i x)))
  refine ⟨hj, hj'.trans ?_⟩
  rw [integral_const_mul, integral_finsetSum s (fun i hi ↦ (hg i hi).1)]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ (hg i hi).2) (Nat.cast_nonneg _)).trans_eq ?_
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

private theorem square_bound_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b : X → ℝ} {M A : ℝ} (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ)
    (ha₀ : ∀ x, 0 ≤ a x) (hb₀ : ∀ x, 0 ≤ b x) (haM : ∀ x, a x ≤ M)
    (hbi : Integrable (fun x ↦ b x^2) μ) (hbA : (∫ x, b x^2 ∂μ) ≤ A^2) :
    Integrable (fun x ↦ (a x * b x)^2) μ ∧ (∫ x, (a x * b x)^2 ∂μ) ≤ (M*A)^2 := by
  have hnorm (x : X) : ‖a x * b x‖ = a x * b x := Real.norm_of_nonneg (mul_nonneg (ha₀ x) (hb₀ x))
  have hh (x : X) : ‖a x * b x‖^2 ≤ M^2 * b x^2 := by
    rw [hnorm, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ha₀ x) (haM x) 2) (sq_nonneg _)
  have he := square_integral_comparison (ha.mul hb) (hbi.const_mul (M^2)) hh
  have hfun : (fun x ↦ ‖(a * b) x‖^2) = (fun x ↦ (a x * b x)^2) :=
    funext fun x ↦ congrArg (fun y : ℝ ↦ y^2) (hnorm x)
  rw [hfun] at he
  refine ⟨he.1, he.2.trans ?_⟩
  rw [integral_const_mul, mul_pow]
  exact mul_le_mul_of_nonneg_left hbA (sq_nonneg _)

private theorem choose_bound {i k m : ℕ} (hk : k ≤ m) : (k.choose i : ℝ) ≤ 2^m := by
  exact_mod_cast (Nat.choose_le_two_pow k i).trans (Nat.pow_le_pow_right (by decide) hk)

private theorem spatial_product_estimate {f g : ℝ³ → ℂ} (hf : IsSobolevSmooth f) (hg : IsSobolevSmooth g)
    {m r : ℕ} (hr : ∀ k ≤ m, ∀ i ≤ k, i+2 ≤ r ∨ (k-i)+2 ≤ r)
    {C : ℝ} (hC : 0 ≤ C)
    (hs : ∀ {f : ℝ³ → ℂ}, IsSobolevSmooth f → ∀ k m, k+2 ≤ m →
      ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ C*hNorm m f) :
    ∀ k ≤ m, Integrable (fun x ↦ ‖iteratedFDeriv ℝ k (f*g) x‖^2) ∧
      (∫ x, ‖iteratedFDeriv ℝ k (f*g) x‖^2) ≤
        (((m:ℝ)+1) * ((2:ℝ)^m*C*(hNorm m f*hNorm r g + hNorm r f*hNorm m g)))^2 := by
  intro k hk
  let B := (2:ℝ)^m*C*(hNorm m f*hNorm r g + hNorm r f*hNorm m g)
  have hfm := hNorm_nonneg m f
  have hfr := hNorm_nonneg r f
  have hgm := hNorm_nonneg m g
  have hgr := hNorm_nonneg r g
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let a (i : ℕ) (x : ℝ³) := ‖iteratedFDeriv ℝ i f x‖
  let b (i : ℕ) (x : ℝ³) := ‖iteratedFDeriv ℝ (k-i) g x‖
  let q (i : ℕ) (x : ℝ³) := (k.choose i : ℝ)*a i x*b i x
  have ha (i : ℕ) : Continuous (a i) := (hf.1.continuous_iteratedFDeriv (by simp)).norm
  have hb (i : ℕ) : Continuous (b i) := (hg.1.continuous_iteratedFDeriv (by simp)).norm
  have hq (i : ℕ) (hi : i ∈ Finset.range (k+1)) :
      Integrable (fun x ↦ q i x^2) ∧ (∫ x, q i x^2) ≤ B^2 := by
    have hi' : i ≤ k := by simpa using Finset.mem_range.mp hi
    have hbnd (s t : ℝ) (ht : 0 ≤ t) (h : s ≤ t) (hs : 0 ≤ s) : s^2 ≤ t^2 :=
      (sq_le_sq₀ hs ht).mpr h
    rcases hr k hk i hi' with hlow | hlow
    · have hM (x : ℝ³) : (k.choose i : ℝ)*a i x ≤ (2:ℝ)^m*C*hNorm r f := by
        rw [mul_assoc]
        exact mul_le_mul (choose_bound hk) (hs hf i r hlow x) (norm_nonneg _) (by positivity)
      obtain ⟨hI,hE⟩ := square_bound_mul ((ha i).const_mul _).aestronglyMeasurable
        (hb i).aestronglyMeasurable (fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
        (fun _ ↦ norm_nonneg _) hM (hg.2 (k-i)) (jet_integral_le_hNorm_sq (m := m) (by omega) g)
      exact ⟨hI,hE.trans (hbnd _ _ hB (by
        dsimp [B]
        nlinarith only [show 0 ≤ (2:ℝ)^m*C*hNorm m f*hNorm r g by positivity]) (by positivity))⟩
    · have hM (x : ℝ³) : (k.choose i : ℝ)*b i x ≤ (2:ℝ)^m*C*hNorm r g := by
        rw [mul_assoc]
        exact mul_le_mul (choose_bound hk) (hs hg (k-i) r hlow x) (norm_nonneg _) (by positivity)
      obtain ⟨hI,hE⟩ := square_bound_mul ((hb i).const_mul _).aestronglyMeasurable
        (ha i).aestronglyMeasurable (fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
        (fun _ ↦ norm_nonneg _) hM (hf.2 i) (jet_integral_le_hNorm_sq (m := m) (by omega) f)
      have heq : (fun x ↦ ((k.choose i : ℝ)*b i x*a i x)^2) = (fun x ↦ q i x^2) := by
        funext x
        dsimp [q]
        ring
      rw [heq] at hI hE
      exact ⟨hI,hE.trans (hbnd _ _ hB (by
        dsimp [B]
        nlinarith only [show 0 ≤ (2:ℝ)^m*C*hNorm r f*hNorm m g by positivity]) (by positivity))⟩
  obtain ⟨hI,hE⟩ := square_sum_bound (Finset.range (k+1))
    (((hf.1.mul hg.1).continuous_iteratedFDeriv (m := k) (by simp)).aestronglyMeasurable)
    hq (fun x ↦ norm_iteratedFDeriv_mul_le hf.1 hg.1 x (by simp))
  refine ⟨hI,hE.trans (pow_le_pow_left₀ (by positivity) ?_ 2)⟩
  simp only [Finset.card_range, Nat.cast_add, Nat.cast_one]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hk) hB

private theorem spatial_product_norm {m r : ℕ} (hr : ∀ k ≤ m, ∀ i ≤ k, i+2 ≤ r ∨ (k-i)+2 ≤ r) :
    ∃ C : ℝ, ∀ {f g : ℝ³ → ℂ}, IsSobolevSmooth f → IsSobolevSmooth g →
      IsSobolevSmooth (f*g) ∧
      hNorm m (f*g) ≤ C*(hNorm m f*hNorm r g + hNorm r f*hNorm m g) := by
  obtain ⟨C,hC,hs⟩ := spatial_jet_sup
  refine ⟨((m:ℝ)+1)^2 * ((2:ℝ)^m*C), fun {f g} hf hg ↦ ?_⟩
  refine ⟨⟨hf.1.mul hg.1, fun k ↦ (spatial_product_estimate hf hg (m := k) (r := k+2)
    (fun j hj i hi ↦ Or.inl (by omega)) hC hs k le_rfl).1⟩, ?_⟩
  have hfm := hNorm_nonneg m f
  have hfr := hNorm_nonneg r f
  have hgm := hNorm_nonneg m g
  have hgr := hNorm_nonneg r g
  have hh := hNorm_le_of_jets (m := m) (f := f*g)
    (show 0 ≤ ((m:ℝ)+1)*((2:ℝ)^m*C*(hNorm m f*hNorm r g + hNorm r f*hNorm m g)) by positivity)
    (fun k hk ↦ (spatial_product_estimate hf hg hr hC hs k hk).2)
  exact hh.trans_eq (by ring)

/-- Tame product estimate with one fewer derivative on the lower-order factor. -/
theorem tame_products {m : ℕ} (hm : 5 ≤ m) : ∃ C : ℝ, ∀ {f g : ℝ³ → ℂ}, IsSobolevSmooth f →
    IsSobolevSmooth g → IsSobolevSmooth (f * g) ∧
      hNorm m (f * g) ≤ C * (hNorm m f * hNorm (m - 1) g + hNorm (m - 1) f * hNorm m g) :=
  spatial_product_norm (fun k hk i hi ↦ by omega)

/-- The algebra estimate in each order at least three. -/
theorem sobolev_algebra {m : ℕ} (hm : 3 ≤ m) : ∃ C : ℝ, ∀ {f g : ℝ³ → ℂ}, IsSobolevSmooth f →
    IsSobolevSmooth g → hNorm m (f * g) ≤ C * (hNorm m f * hNorm m g) := by
  obtain ⟨C,h⟩ := spatial_product_norm (m := m) (r := m) (fun k hk i hi ↦ by omega)
  exact ⟨2*C, fun hf hg ↦ (h hf hg).2.trans_eq (by ring)⟩

/-- Smooth coefficients with bounded derivatives act on the Sobolev norms. -/
theorem sobolev_multiplier (m : ℕ) : ∃ C : ℝ, ∀ {a f : ℝ³ → ℂ} {A : ℝ}, ContDiff ℝ ∞ a →
    (∀ k ≤ m, ∀ x, ‖iteratedFDeriv ℝ k a x‖ ≤ A) → IsSobolevSmooth f →
      hNorm m (a * f) ≤ C * (A * hNorm m f) := by
  refine ⟨((m:ℝ)+1)^2 * (2:ℝ)^m, ?_⟩
  intro a f A ha hb hf
  let B := (2:ℝ)^m*A*hNorm m f
  have hA := (norm_nonneg _).trans (hb 0 (Nat.zero_le m) 0)
  have hN := hNorm_nonneg m f
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hh : hNorm m (a*f) ≤ ((m:ℝ)+1)*(((m:ℝ)+1)*B) := by
    apply hNorm_le_of_jets (m := m) (f := a*f) (by positivity)
    intro k hk
    let u (i : ℕ) (x : ℝ³) := (k.choose i : ℝ)*‖iteratedFDeriv ℝ i a x‖
    let v (i : ℕ) (x : ℝ³) := ‖iteratedFDeriv ℝ (k-i) f x‖
    have hq (i : ℕ) (hi : i ∈ Finset.range (k+1)) :
        Integrable (fun x ↦ (u i x*v i x)^2) ∧ (∫ x, (u i x*v i x)^2) ≤ B^2 := by
      have hi' : i ≤ k := by simpa using Finset.mem_range.mp hi
      have hu : Continuous (u i) := ((ha.continuous_iteratedFDeriv (by simp)).norm).const_mul _
      have hv : Continuous (v i) := (hf.1.continuous_iteratedFDeriv (by simp)).norm
      exact square_bound_mul hu.aestronglyMeasurable hv.aestronglyMeasurable
        (fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) (fun _ ↦ norm_nonneg _)
        (fun x ↦ mul_le_mul (choose_bound hk) (hb i (hi'.trans hk) x) (norm_nonneg _) (by positivity))
        (hf.2 _) (jet_integral_le_hNorm_sq (m := m) (by omega) f)
    have hE := (square_sum_bound (Finset.range (k+1))
      (((ha.mul hf.1).continuous_iteratedFDeriv (m := k) (by simp)).aestronglyMeasurable)
      hq (fun x ↦ norm_iteratedFDeriv_mul_le ha hf.1 x (by simp))).2
    refine hE.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    simp only [Finset.card_range, Nat.cast_add, Nat.cast_one]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hk) hB
  exact hh.trans_eq (by dsimp [B]; ring)

private theorem slab_multiplier {T : ℝ} (hT : 0 < T) {a F : ℝ³ → ℝ → ℂ}
    (ha : IsSlabBounded T a) (hF : IsSlabSobolev T F) : IsSlabSobolev T (a*F) := by
  refine ⟨ha.1.mul hF.1, fun k ↦ ?_⟩
  choose B hB using ha.2
  choose A hA using hF.2
  let D := 1 + ∑ j ∈ Finset.range (k+1), |B j|
  let E := 1 + ∑ j ∈ Finset.range (k+1), |A j|
  let M := (2:ℝ)^k * D * √E
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  refine ⟨(((k:ℝ)+1)*M)^2, fun t ht ↦ ?_⟩
  let u (i : ℕ) (x : ℝ³) := (k.choose i : ℝ)*‖slabJet T i a x t‖
  let v (i : ℕ) (x : ℝ³) := ‖slabJet T (k-i) F x t‖
  have hq (i : ℕ) (hi : i ∈ Finset.range (k+1)) :
      Integrable (fun x ↦ (u i x*v i x)^2) ∧ (∫ x, (u i x*v i x)^2) ≤ M^2 := by
    have hi' : i ≤ k := by simpa using Finset.mem_range.mp hi
    have hD' : B i ≤ D := (le_abs_self _).trans
      ((Finset.single_le_sum (f := fun j ↦ |B j|) (fun _ _ ↦ abs_nonneg _) hi).trans (by dsimp [D]; linarith))
    have hi'' : k-i ∈ Finset.range (k+1) := Finset.mem_range.mpr (by omega)
    have hE' : A (k-i) ≤ E := (le_abs_self _).trans
      ((Finset.single_le_sum (f := fun j ↦ |A j|) (fun _ _ ↦ abs_nonneg _) hi'').trans (by dsimp [E]; linarith))
    have hu : Continuous (u i) := ((slice_continuous hT ha.1 i ht).norm).const_mul _
    have hv : Continuous (v i) := (slice_continuous hT hF.1 (k-i) ht).norm
    exact square_bound_mul hu.aestronglyMeasurable hv.aestronglyMeasurable
      (fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) (fun _ ↦ norm_nonneg _)
      (fun x ↦ mul_le_mul (choose_bound le_rfl) ((hB i x t ht).trans hD') (norm_nonneg _) (by positivity))
      (hA (k-i) t ht).1 (((hA (k-i) t ht).2.trans hE').trans_eq (Real.sq_sqrt hE).symm)
  obtain ⟨hi,hb⟩ := square_sum_bound (Finset.range (k+1))
    ((slice_continuous (F := a*F) hT (ha.1.mul hF.1) k ht).aestronglyMeasurable)
    hq (fun x ↦ norm_iteratedFDerivWithin_mul_le ha.1 hF.1 (slab_uniqueDiff hT)
      (show (x,t) ∈ slab T from ⟨mem_univ _,ht⟩) (by simp))
  exact ⟨hi, hb.trans_eq (by rw [Finset.card_range, Nat.cast_add, Nat.cast_one])⟩

/-- Products and complex conjugation preserve the indicated slab classes. -/
theorem slab_products {T : ℝ} (hT : 0 < T) {a F G : ℝ³ → ℝ → ℂ} (ha : IsSlabBounded T a)
    (hF : IsSlabSobolev T F) (hG : IsSlabSobolev T G) :
    IsSlabSobolev T (a * F) ∧ IsSlabSobolev T (F * G) ∧
      IsSlabSobolev T (fun x t ↦ conj (F x t)) ∧ IsSlabBounded T F := by
  obtain ⟨C,hC,h⟩ := slab_jet_sup
  choose A hA using hF.2
  have hFb : IsSlabBounded T F := by
    refine ⟨hF.1, fun k ↦ ?_⟩
    let M := |A (k+0)| + |A (k+1)| + |A (k+2)|
    refine ⟨C*√M, fun x t ht ↦ h hT hF k (fun j hj t ht ↦ ?_) x t ht⟩
    refine ⟨(hA (k+j) t ht).1,(hA (k+j) t ht).2.trans ?_⟩
    interval_cases j <;> dsimp [M] <;> linarith [le_abs_self (A k), le_abs_self (A (k+1)),
      le_abs_self (A (k+2)), abs_nonneg (A k), abs_nonneg (A (k+1)), abs_nonneg (A (k+2))]
  refine ⟨slab_multiplier hT ha hF, slab_multiplier hT hFb hG, ?_, hFb⟩
  refine ⟨Complex.conjLIE.toContinuousLinearEquiv.contDiff.comp_contDiffOn hF.1, fun k ↦ ?_⟩
  refine ⟨A k, fun t ht ↦ ?_⟩
  have he (x : ℝ³) : ‖slabJet T k (fun y r ↦ conj (F y r)) x t‖ = ‖slabJet T k F x t‖ :=
    Complex.conjLIE.norm_iteratedFDerivWithin_comp_left (uncurry F) (slab_uniqueDiff hT)
      (show (x,t) ∈ slab T from ⟨mem_univ _,ht⟩) k
  simp_rw [he]
  exact hA k t ht

end GPFilament

end
