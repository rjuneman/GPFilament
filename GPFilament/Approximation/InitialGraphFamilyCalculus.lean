/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.Quantitative
public import GPFilament.Phase.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # Integration of the bounded jets of the initial curve -/

@[expose] public noncomputable section

open Set Function MeasureTheory
open scoped ContDiff

namespace GPFilament.InitialGraphFamily

open PhaseKernel

variable {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Fixed-interval integration preserves a common bound for the joint jets, up to interval length. -/
theorem integral_bound {S : Set H} (hS : IsOpen S) (hSc : Convex ℝ S)
    {a b C : ℝ} (hab : a < b) {F : H → ℝ → E} {N : ℕ}
    (hF : JetBound N (S ×ˢ Icc a b) (uncurry F) C) :
    JetBound N S (fun x ↦ ∫ t in a..b, F x t) ((b-a)*C) := by
  let I := Icc a b
  have hu : UniqueDiffOn ℝ (S ∩ univ) := by simpa only [inter_univ] using hS.uniqueDiffOn
  have hs : ContDiffOn ℝ ∞ (uncurry F) ((S ∩ univ) ×ˢ I) := by
    simpa only [inter_univ] using hF.smooth
  refine ⟨mul_nonneg (sub_nonneg.mpr hab.le) hF.nonneg,?_,?_⟩
  · simpa only [inter_univ] using interval_integral_contDiffOn hSc isOpen_univ hu hab hs
  intro j hj x hx
  have he := interval_integral_iterated hSc isOpen_univ hu hab
    (hs.of_le (show (j : ℕ∞ω) ≤ ∞ by simp)) (x := x) (by simpa only [inter_univ] using hx)
  simp only [inter_univ] at he
  rw [he]
  refine intervalIntegral.norm_integral_le_of_norm_le_const (C := C) ?_ |>.trans_eq ?_
  · intro t ht
    rw [uIoc_of_le hab.le] at ht
    let A : H →ᴬ[ℝ] H × ℝ :=
      { toFun := fun y ↦ (y,t)
        linear := LinearMap.inl ℝ H ℝ
        map_vadd' := fun p q ↦ by simp
        cont := by fun_prop }
    have hA : ‖A.contLinear‖ ≤ 1 := ContinuousLinearMap.norm_inl_le_one ℝ H ℝ
    have hm : MapsTo A S (S ×ˢ I) := fun y hy ↦ ⟨hy,ht.1.le,ht.2⟩
    exact (hF.affine A (hS.uniqueDiffOn.prod (uniqueDiffOn_Icc hab)) hS.uniqueDiffOn hm hA).bound j hj x hx
  · rw [abs_of_pos (sub_pos.mpr hab),mul_comm]

/-- Only the positive-order derivatives of the inner map enter this composition bound. -/
theorem comp_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set H} {U : Set X} {g : X → E} {f : H → X} {N : ℕ} {C D : ℝ}
    (hS : UniqueDiffOn ℝ S) (hU : UniqueDiffOn ℝ U) (hf : ContDiffOn ℝ ∞ f S)
    (hg : JetBound N U g C) (hm : MapsTo f S U) (hD : 1 ≤ D)
    (hd : ∀ j ≤ N, 1 ≤ j → ∀ x ∈ S, ‖iteratedFDerivWithin ℝ j f S x‖ ≤ D) :
    JetBound N S (g ∘ f) (N.factorial*C*D^N) := by
  refine ⟨by positivity [hg.nonneg, zero_lt_one.trans_le hD],hg.smooth.comp hf hm,?_⟩
  intro j hj x hx
  refine (norm_iteratedFDerivWithin_comp_le hg.smooth hf (by simp : (j : ℕ∞ω) ≤ ∞)
    hU hS hm hx (D := D) (fun i hi ↦ hg.bound i (hi.trans hj) _ (hm hx)) (fun i hi hi' ↦ ?_)).trans ?_
  · exact (hd i (hi'.trans hj) hi x hx).trans (by simpa only [pow_one] using pow_le_pow_right₀ hD hi)
  · gcongr <;> positivity [hg.nonneg]

/-- A periodic family has the same joint jets at all translates by an integer period. -/
theorem periodic_bound {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {L : ℝ} (hL : 0 < L) {V : Set P} (hV : IsOpen V) {f : ℝ → P → E}
    (hp : ∀ p ∈ V, Periodic (f · p) L) {N : ℕ} {C : ℝ}
    (hC : 0 ≤ C) (hs : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ V))
    (hb : ∀ j ≤ N, ∀ s ∈ Icc 0 L, ∀ p ∈ V,
      ‖iteratedFDerivWithin ℝ j (uncurry f) (univ ×ˢ V) (s,p)‖ ≤ C) :
    JetBound N (univ ×ˢ V) (uncurry f) C := by
  let S : Set (ℝ × P) := univ ×ˢ V
  have hu : UniqueDiffOn ℝ S := (isOpen_univ.prod hV).uniqueDiffOn
  refine ⟨hC,hs,?_⟩
  intro j hj x hx
  let a := toIcoMod hL 0 x.1
  let k := toIcoDiv hL 0 x.1
  have hak : a + k • L = x.1 := toIcoMod_add_toIcoDiv_zsmul hL 0 x.1
  have ha : a ∈ Icc 0 L := Ico_subset_Icc_self (toIcoMod_mem_Ico' hL x.1)
  let A : (ℝ × P) →ᴬ[ℝ] (ℝ × P) :=
    { toFun := fun y ↦ y + (k • L,0)
      linear := LinearMap.id
      map_vadd' := fun p q ↦ by simp [add_assoc]
      cont := by fun_prop }
  have hm : MapsTo A S S := fun y hy ↦ ⟨mem_univ _,by simpa [A] using hy.2⟩
  have he : EqOn ((uncurry f) ∘ A) (uncurry f) S := by
    intro y hy
    change f (y.1+k • L) (y.2+0) = f y.1 y.2
    rw [add_zero]
    exact ((hp y.2 hy.2).zsmul k) y.1
  have hb' := hb j hj a ha x.2 hx.2
  have hx' : (a,x.2) ∈ S := ⟨mem_univ _,hx.2⟩
  have hAx : A (a,x.2) = x := Prod.ext hak (add_zero _)
  have he' := affine_iterated A hu hu hm hx' (hs.of_le (show (j : ℕ∞ω) ≤ ∞ by simp))
  rw [he.iteratedFDerivWithin j hx',hAx] at he'
  have hh : (iteratedFDerivWithin ℝ j (uncurry f) S x).compContinuousLinearMap
      (fun _ ↦ A.contLinear) = iteratedFDerivWithin ℝ j (uncurry f) S x := by
    ext v
    rfl
  rw [hh] at he' 
  rwa [he'] at hb'

theorem scale_bound {S : Set H} {f : H → E} {C : ℝ} {N : ℕ}
    (h : JetBound N S f C) (hS : UniqueDiffOn ℝ S) (a : ℝ) :
    JetBound N S (fun x ↦ a • f x) (|a| * C) := by
  let A := a • ContinuousLinearMap.id ℝ E
  have ha : ‖A‖ ≤ |a| := by
    dsimp only [A]
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
  exact ((h.clm A hS).mono (mul_le_mul_of_nonneg_right ha h.nonneg)).congr (fun _ _ ↦ rfl)

/-- A fixed smooth periodic curve supplies uniform jet constants on any parameter domain. -/
theorem fixed_bound {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {L : ℝ} (hL : 0 < L) {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (hp : Periodic f L) (N : ℕ) :
    ∃ B ≥ 0, ∀ {V : Set P}, IsOpen V →
      JetBound N (univ ×ˢ V) (fun x : ℝ × P ↦ f x.1) B := by
  obtain ⟨B,hB,h⟩ := compact_model_bound isOpen_univ (isCompact_Icc (a := 0) (b := L))
    (subset_univ _) hf.contDiffOn N
  refine ⟨B,hB,?_⟩
  intro V hV
  refine periodic_bound hL hV (f := fun s _ ↦ f s) (fun _ _ ↦ hp) hB
    (hf.comp_contDiffOn contDiff_fst.contDiffOn) ?_
  intro j hj s hs p hP
  let A := ContinuousLinearMap.fst ℝ ℝ P
  exact (affine_iterated_bound A.toContinuousAffineMap uniqueDiffOn_univ
    (isOpen_univ.prod hV).uniqueDiffOn (fun _ _ ↦ mem_univ _) ⟨mem_univ _,hP⟩
    (hf.contDiffOn.of_le (by simp : (j : ℕ∞ω) ≤ ∞))).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
        (ContinuousLinearMap.norm_fst_le ..))).trans (h j hj s hs))

/-- Adding a linear map to a bounded displacement controls every positive-order derivative. -/
theorem positive_add_linear {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set H} (hS : UniqueDiffOn ℝ S) (L : H →L[ℝ] X) {f : H → X} {N : ℕ} {C : ℝ}
    (hf : JetBound N S f C) {j : ℕ} (hj : j ≤ N) (hj' : 1 ≤ j) {x : H} (hx : x ∈ S) :
    ‖iteratedFDerivWithin ℝ j (fun x ↦ L x + f x) S x‖ ≤ ‖L‖ + C := by
  rw [fun_iteratedFDerivWithin_add_apply
    ((L.contDiff (n := (j : ℕ∞ω))).contDiffOn x hx) ((hf.smooth.of_le (by simp)) x hx) hS hx]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hf.bound j hj x hx))
  obtain rfl | j := j
  · omega
  rw [← norm_iteratedFDerivWithin_fderivWithin hS hx]
  have he : EqOn (fderivWithin ℝ L S) (fun _ ↦ L) S :=
    fun x hx ↦ L.hasFDerivWithinAt.fderivWithin (hS x hx)
  rw [he.iteratedFDerivWithin j hx]
  exact (JetBound.const (N := j) (S := S) L).bound j le_rfl x hx

end GPFilament.InitialGraphFamily

end
