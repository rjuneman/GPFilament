/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.NashMoser.SmoothFamilyEstimates
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

/-! # Taylor estimates for multilinear evaluation in seminorms -/

@[expose] public section

open Function Filter Asymptotics
open scoped BigOperators

namespace GPFilament.NashMoser.SmoothFamily

variable {X Y U ι : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
variable {l : Filter U} {p : Seminorm ℝ X} {q : Seminorm ℝ Y}

theorem seminorm_sum_isBigO {f : ι → U → Y} {g : U → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, (fun u ↦ q (f i u)) =O[l] g) :
    (fun u ↦ q (∑ i ∈ s, f i u)) =O[l] g := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty,map_zero] using isBigO_zero g l
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using seminorm_isBigO_add (h i (Finset.mem_insert_self _ _))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

theorem seminorm_sum_isLittleO {f : ι → U → Y} {g : U → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, (fun u ↦ q (f i u)) =o[l] g) :
    (fun u ↦ q (∑ i ∈ s, f i u)) =o[l] g := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty,map_zero] using isLittleO_zero g l
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using seminorm_isLittleO_add (h i (Finset.mem_insert_self _ _))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

theorem scalar_prod_isBigO {f g : ι → U → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, f i =O[l] g i) :
    (fun u ↦ ∏ i ∈ s, f i u) =O[l] (fun u ↦ ∏ i ∈ s, g i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact isBigO_refl _ _
  | @insert i s hi ih =>
    simpa only [Finset.prod_insert hi] using (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

theorem multilinear_isBigO [Fintype ι] {F : U → MultilinearMap (RingHom.id ℝ) (fun _ : ι ↦ X) Y}
    {x : U → ι → X} {A a : U → ℝ} {g : ι → U → ℝ}
    (hF : ∀ᶠ u in l, ∀ v, q (F u v) ≤ A u * ∏ i, p (v i))
    (hA : A =O[l] a) (hx : ∀ i, (fun u ↦ p (x u i)) =O[l] g i) :
    (fun u ↦ q (F u (x u))) =O[l] (fun u ↦ a u * ∏ i, g i u) := by
  refine (IsBigO.of_bound 1 ?_).trans (hA.mul (scalar_prod_isBigO Finset.univ fun i _ ↦ hx i))
  filter_upwards [hF] with u hu
  rw [Real.norm_of_nonneg (apply_nonneg _ _),one_mul]
  exact (hu (x u)).trans (le_abs_self _)

theorem multilinear_isLittleO [Fintype ι] [DecidableEq ι]
    {F : U → MultilinearMap (RingHom.id ℝ) (fun _ : ι ↦ X) Y}
    {x : U → ι → X} {A a : U → ℝ} {j : ι} {g : U → ℝ}
    (hF : ∀ᶠ u in l, ∀ v, q (F u v) ≤ A u * ∏ i, p (v i))
    (hA : A =O[l] a)
    (hj : (fun u ↦ p (x u j)) =o[l] g) (hx : ∀ i ≠ j, (fun u ↦ p (x u i)) =O[l] (fun _ ↦ (1 : ℝ))) :
    (fun u ↦ q (F u (x u))) =o[l] (fun u ↦ a u * g u) := by
  have hProd := scalar_prod_isBigO (Finset.univ.erase j) (fun i hi ↦ hx i (Finset.ne_of_mem_erase hi))
  have hh := hA.mul_isLittleO (hProd.mul_isLittleO hj)
  simp only [Finset.prod_const_one,one_mul] at hh
  refine (IsBigO.of_bound 1 ?_).trans_isLittleO hh
  filter_upwards [hF] with u hu
  rw [Real.norm_of_nonneg (apply_nonneg _ _),one_mul,
    Finset.prod_erase_mul _ _ (Finset.mem_univ _)]
  exact (hu (x u)).trans (le_abs_self _)

theorem multilinear_add_expansion [Fintype ι] [DecidableEq ι]
    (F : MultilinearMap (RingHom.id ℝ) (fun _ : ι ↦ X) Y) (v w : ι → X) :
    F (v+w) = F v + (∑ i, F (update v i (w i))) +
      ∑ s ∈ Finset.univ.filter (fun s : Finset ι ↦ 1 < s.card), F (s.piecewise w v) := by
  let S := (Finset.univ : Finset ι).image fun i ↦ ({i} : Finset ι)
  let L := Finset.univ.filter (fun s : Finset ι ↦ 1 < s.card)
  have he : (∅ : Finset ι) ∉ S ∪ L := by simp [S,L,Finset.mem_image]
  have hd : Disjoint S L := by
    rw [Finset.disjoint_left]
    simp [S,L,Finset.mem_image]
  have hcover : insert ∅ (S ∪ L) = Finset.univ := by
    ext s
    simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_univ,iff_true]
    by_cases h : s = ∅
    · exact Or.inl h
    right
    by_cases h' : s.card = 1
    · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h'
      exact Or.inl (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
        have := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp h)
        omega⟩)
  conv_lhs => rw [add_comm v w,F.map_add_univ,← hcover,Finset.sum_insert he,Finset.sum_union hd]
  simp only [Finset.piecewise_empty,add_assoc]
  congr 1
  have hs : (∑ s ∈ S, F (s.piecewise w v)) = ∑ i, F (update v i (w i)) := by
    unfold S
    rw [Finset.sum_image (fun _ _ _ _ he ↦ Finset.singleton_inj.mp he)]
    simp only [Finset.piecewise_singleton]
  rw [hs]

theorem multilinear_higher_terms [Fintype ι] [DecidableEq ι]
    {F : U → MultilinearMap (RingHom.id ℝ) (fun _ : ι ↦ X) Y}
    {v w : U → ι → X} {g A : U → ℝ}
    (hF : ∀ᶠ u in l, ∀ d, q (F u d) ≤ A u * ∏ i, p (d i))
    (hA : A =O[l] (fun _ ↦ (1 : ℝ)))
    (hv : ∀ i, (fun u ↦ p (v u i)) =O[l] (fun _ ↦ (1 : ℝ)))
    (hw : ∀ i, (fun u ↦ p (w u i)) =O[l] g) (hg : g =o[l] fun _ ↦ (1 : ℝ)) :
    (fun u ↦ q (∑ s ∈ Finset.univ.filter (fun s : Finset ι ↦ 1 < s.card),
      F u (s.piecewise (w u) (v u)))) =o[l] g := by
  apply seminorm_sum_isLittleO
  intro s hs
  obtain ⟨i,j,hi,hj,hij⟩ := Finset.one_lt_card_iff.mp (Finset.mem_filter.mp hs).2
  let x (u : U) := s.piecewise (w u) (v u)
  have hsmall : (fun u ↦ p (x u j)) =o[l] fun _ ↦ (1 : ℝ) := by
    simpa only [x,Finset.piecewise_eq_of_mem _ _ _ hj] using (hw j).trans_isLittleO hg
  have hrest := scalar_prod_isBigO ((Finset.univ.erase j).erase i) (f := fun k u ↦ p (x u k))
    (g := fun _ _ ↦ (1 : ℝ)) (fun k _ ↦ by
      by_cases hk : k ∈ s
      · simpa only [x,Finset.piecewise_eq_of_mem _ _ _ hk] using (hw k).trans hg.isBigO
      · simpa only [x,Finset.piecewise_eq_of_notMem _ _ _ hk] using hv k)
  have hi' : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij,Finset.mem_univ _⟩
  have hpi : (fun u ↦ p (x u i)) =O[l] g := by
    simpa only [x,Finset.piecewise_eq_of_mem _ _ _ hi] using hw i
  have hprod := (hrest.mul hpi).mul_isLittleO hsmall
  simp only [Finset.prod_const_one,one_mul,mul_one] at hprod
  have hfin := hA.mul_isLittleO hprod
  simp only [one_mul] at hfin
  refine (IsBigO.of_bound 1 ?_).trans_isLittleO hfin
  filter_upwards [hF] with u hu
  rw [Real.norm_of_nonneg (apply_nonneg _ _),one_mul,Finset.prod_erase_mul _ _ hi',
    Finset.prod_erase_mul _ _ (Finset.mem_univ _)]
  exact (hu (x u)).trans (le_abs_self _)

end GPFilament.NashMoser.SmoothFamily

end
