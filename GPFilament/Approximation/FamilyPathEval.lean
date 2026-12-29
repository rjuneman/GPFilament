/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FamilyPathGrade
public import GPFilament.Approximation.SeedCurvePath
import Mathlib.Data.Nat.Choose.Sum

/-! # Evaluation of a graded graph family on the time slab -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.SeedCurve

open CurveMap CurveStep ModulationTime PhaseKernel

local notation "State" => CurveStep.State
local notation "X" => ℝ × ℝ

variable {L T : ℝ} [Fact (0 < L)] {hT : 0 < T}

local notation "N" => graphSeminorm (L := L) Fact.out hT

instance graphGradeSeparated (hT : 0 < T) (n : ℕ) :
    Fact (∀ x, graphSeminorm (L := L) Fact.out hT n x = 0 → x = 0) := by
  refine ⟨fun x hx ↦ (graph_graded Fact.out hT).separated x ?_⟩
  exact le_antisymm (((graph_graded Fact.out hT).mono (Nat.zero_le n) x).trans_eq hx)
    (apply_nonneg _ _)

private def evalLinear (n j : ℕ) {x : X} (hx : x ∈ Slab T) :
    PathGrade (N n) →ₗ[ℝ] (X [×j]→L[ℝ] State) where
  toFun z := iteratedFDerivWithin ℝ j (uncurry (state z)) (Slab T) x
  map_add' u v := by
    have h : uncurry (state (u+v)) = uncurry (state u) + uncurry (state v) := by
      funext p
      exact split.map_add _ _
    rw [h]
    exact iteratedFDerivWithin_add_apply
      ((state_smooth u).smooth x hx |>.of_le (by simp))
      ((state_smooth v).smooth x hx |>.of_le (by simp)) (unique hT) hx
  map_smul' a u := by
    have h : uncurry (state (a • u)) = a • uncurry (state u) := by
      funext p
      exact split.map_smul a _
    rw [h]
    exact iteratedFDerivWithin_const_smul_apply
      ((state_smooth u).smooth x hx |>.of_le (by simp)) (unique hT) hx

private def evalSeries (n : ℕ) {C : ℝ} (_hC : 0 ≤ C)
    (hb : ∀ z : graphSpace L T, JetBound n (Slab T) (uncurry (state z)) (C * N n z)) :
    X → FormalMultilinearSeries ℝ X (PathGrade (N n) →L[ℝ] State) := by
  classical
  exact fun x j ↦ if hx : x ∈ Slab T then
    if hj : j ≤ n then
      ((evalLinear n j hx).mkContinuous C (fun z ↦ (hb z).bound j hj x hx)).flipMultilinear
    else 0
  else 0

private theorem evalSeries_apply (n : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ z : graphSpace L T, JetBound n (Slab T) (uncurry (state z)) (C * N n z))
    {x : X} (hx : x ∈ Slab T) {j : ℕ} (hj : j ≤ n) (v : Fin j → X) (z : PathGrade (N n)) :
    evalSeries n hC hb x j v z = iteratedFDerivWithin ℝ j (uncurry (state z)) (Slab T) x v := by
  rw [evalSeries, dite_eq_left hx, dite_eq_left hj]
  rfl

private theorem evalSeries_norm (n : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ z : graphSpace L T, JetBound n (Slab T) (uncurry (state z)) (C * N n z))
    {x : X} (hx : x ∈ Slab T) {j : ℕ} (hj : j ≤ n) :
    ‖evalSeries n hC hb x j‖ ≤ C := by
  refine ContinuousMultilinearMap.opNorm_le_bound hC fun v ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
  rw [evalSeries_apply n hC hb hx hj]
  exact ((iteratedFDerivWithin ℝ j (uncurry (state z)) (Slab T) x).le_of_opNorm_le
    ((hb z).bound j hj x hx) v).trans_eq (by
      change C * ‖z‖ * _ = _
      ring)

private theorem evalSeries_taylor (m : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ z : graphSpace L T, JetBound (m+2) (Slab T) (uncurry (state z)) (C * N (m+2) z)) :
    HasFTaylorSeriesUpToOn (𝕜 := ℝ) (m : ℕ∞ω)
      (fun x ↦ (evalSeries (m+2) hC hb x 0).curry0)
      (evalSeries (m+2) hC hb) (Slab T) := by
  let Q := evalSeries (m+2) hC hb
  have hd (j : ℕ) (hj : j ≤ m) (x : X) (hx : x ∈ Slab T) :
      HasFDerivWithinAt (Q · j) (Q x (j+1)).curryLeft (Slab T) x := by
    refine hasFDerivWithinAt_of_quadratic (E := X)
      (F := X [×j]→L[ℝ] (PathGrade (N (m+2)) →L[ℝ] State)) hC fun y hy ↦ ?_
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
    have hS : Convex ℝ (Slab T) := convex_univ.prod (convex_Icc 0 T)
    have ht := ((state_smooth z).smooth.ftaylorSeriesWithin (unique hT))
    let K := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) ↦ X) State
    have H := quadratic_of_fderiv hS (show 0 ≤ C*‖z‖ by positivity)
      (fun q hq ↦ ht.fderivWithin j (by simp) q hq)
      (fun q hq ↦ K.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasFDerivWithinAt q
        (ht.fderivWithin (j+1) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top (j+1))) q hq))
      (fun q hq ↦ by
        apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
        intro v
        change ‖K ((iteratedFDerivWithin ℝ (j+2) (uncurry (state z)) (Slab T) q).curryLeft v)‖ ≤ _
        rw [K.norm_map]
        exact ((iteratedFDerivWithin ℝ (j+2) (uncurry (state z)) (Slab T) q).curryLeft.le_of_opNorm_le
          (by
            rw [ContinuousMultilinearMap.curryLeft_norm]
            change _ ≤ C * N (m+2) z
            exact (hb z).bound _ (by omega) q hq) v)) hx hy
    simp only [sub_apply, ContinuousMultilinearMap.curryLeft_apply, Q,
      evalSeries_apply (m+2) hC hb hy (show j ≤ m+2 by omega),
      evalSeries_apply (m+2) hC hb hx (show j ≤ m+2 by omega),
      evalSeries_apply (m+2) hC hb hx (show j+1 ≤ m+2 by omega)]
    exact (ContinuousMultilinearMap.le_of_opNorm_le H v).trans_eq (by ring)
  refine ⟨fun _ _ ↦ rfl, fun j hj x hx ↦ hd j (by exact_mod_cast hj.le) x hx,
    fun j hj x hx ↦ (hd j (by exact_mod_cast hj) x hx).continuousWithinAt⟩

private theorem eval_at (m : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ z : graphSpace L T, JetBound (m+2) (Slab T) (uncurry (state z)) (C * N (m+2) z))
    {x : X} (hx : x ∈ Slab T) (z : PathGrade (N (m+2))) :
    (evalSeries (m+2) hC hb x 0).curry0 z = uncurry (state z) x := by
  change evalSeries (m+2) hC hb x 0 0 z = _
  rw [evalSeries_apply _ hC hb hx (Nat.zero_le _) ,
    iteratedFDerivWithin_zero_apply]

private theorem eval_on_family (hT : 0 < T) {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {V : Set P} {z : P → graphSpace L T} {J : NashMoser.JetSeq P (graphSpace L T)}
    (hV : IsOpen V) (H : NashMoser.GradeJetOn (graphSeminorm (L := L) Fact.out hT) V z J)
    (m : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ u : graphSpace L T, JetBound (m+2) (Slab T) (uncurry (state u))
      (C * graphSeminorm (L := L) Fact.out hT (m+2) u)) :
    let S := univ ×ˢ (Icc 0 T ×ˢ V)
    let f := uncurry fun (s : ℝ) (q : ℝ × P) ↦ state (z q.2) s q.1
    ContDiffOn ℝ m f S ∧ ∀ B, 0 ≤ B →
      NashMoser.JetBudget (graphSeminorm (L := L) Fact.out hT) V J (m+2) m B →
      ∀ j ≤ m, ∀ x ∈ S, ‖iteratedFDerivWithin ℝ j f S x‖ ≤ (2:ℝ)^m * C * B := by
  intro S f
  let Q := evalSeries (hT := hT) (m+2) hC hb
  let a : X → PathGrade (graphSeminorm (L := L) Fact.out hT (m+2)) →L[ℝ] State :=
    fun x ↦ (Q x 0).curry0
  let b := intoGrade (graphSeminorm (L := L) Fact.out hT (m+2)) ∘ z
  let A : (ℝ × (ℝ × P)) →L[ℝ] X :=
    (fst ℝ ℝ (ℝ × P)).prod ((fst ℝ ℝ P).comp (snd ℝ ℝ (ℝ × P)))
  let B₀ : (ℝ × (ℝ × P)) →L[ℝ] P := (snd ℝ ℝ P).comp (snd ℝ ℝ (ℝ × P))
  have hA : MapsTo A S (Slab T) := fun x hx ↦ ⟨mem_univ _,hx.2.1⟩
  have hB₀ : MapsTo B₀ S V := fun x hx ↦ hx.2.2
  have hAs : ‖A‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖(x.1,x.2.1)‖ ≤ 1*‖x‖
    simp only [Prod.norm_def, one_mul]
    exact max_le_max le_rfl (le_max_left _ _)
  have hBs : ‖B₀‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖x.2.2‖ ≤ 1*‖x‖
    simp only [Prod.norm_def, one_mul]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hSa := unique hT
  have hSb : UniqueDiffOn ℝ V := hV.uniqueDiffOn
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc hT).prod hSb)
  have haT : HasFTaylorSeriesUpToOn m a Q (Slab T) := evalSeries_taylor (hT := hT) m hC hb
  have ha := haT.contDiffOn
  have hb' : ContDiffOn ℝ m b V := (gradeJet_contDiffOn (m+2) H).of_le (by simp)
  have hfa := ha.comp A.contDiff.contDiffOn hA
  have hfb := hb'.comp B₀.contDiff.contDiffOn hB₀
  have he : EqOn f (fun x ↦ a (A x) (b (B₀ x))) S :=
    fun x hx ↦ (eval_at m hC hb (hA hx) (b (B₀ x))).symm
  refine ⟨(hfa.clm_apply hfb).congr he,?_⟩
  intro D hD hJ j hj x hx
  have hja (i : ℕ) (hi : i ≤ m) : ‖iteratedFDerivWithin ℝ i (a ∘ A) S x‖ ≤ C := by
    refine (affine_iterated_bound A.toContinuousAffineMap hSa hS hA hx (ha.of_le (by exact_mod_cast hi))).trans ?_
    change ‖iteratedFDerivWithin ℝ i a (Slab T) (A x)‖ * ‖A‖ ^ i ≤ C
    rw [← haT.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hi) hSa (hA hx)]
    exact (mul_le_mul_of_nonneg_right
      (evalSeries_norm (m+2) hC hb (hA hx) (hi.trans (by omega))) (by positivity)).trans
      (mul_le_of_le_one_right hC (pow_le_one₀ (norm_nonneg _) hAs))
  have hjb (i : ℕ) (hi : i ≤ m) : ‖iteratedFDerivWithin ℝ i (b ∘ B₀) S x‖ ≤ D := by
    refine (affine_iterated_bound B₀.toContinuousAffineMap hSb hS hB₀ hx (hb'.of_le (by exact_mod_cast hi))).trans ?_
    exact (mul_le_mul_of_nonneg_right
      (gradeJet_bound (m+2) H hSb le_rfl hD hJ hi (hB₀ hx)) (by positivity)).trans
      (mul_le_of_le_one_right hD (pow_le_one₀ (norm_nonneg _) hBs))
  rw [he.iteratedFDerivWithin j hx]
  calc
    _ ≤ _ := norm_iteratedFDerivWithin_clm_apply hfa hfb hS hx (by exact_mod_cast hj)
    _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * C * D := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ j := by simpa [Nat.lt_succ_iff] using hi
      gcongr
      · exact hja i (hi'.trans hj)
      · exact hjb (j-i) ((Nat.sub_le ..).trans hj)
    _ = (2:ℝ)^j * C * D := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hC) hD

/-- A11: a family of paths that is smooth in the parameter in every grade is jointly smooth in the point, the time and the parameter. A bound of the derivatives in finitely many grades bounds the
joint derivatives. -/
theorem state_family_smooth {L T : ℝ} [Fact (0 < L)] (hT : 0 < T) : ∃ (l : ℕ → ℕ) (C : ℕ → ℝ), (∀ n, 0 ≤ C n) ∧
    ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {V : Set P} {z : P → graphSpace L T} {J : NashMoser.JetSeq P (graphSpace L T)}, IsOpen V → Convex ℝ V →
      NashMoser.GradeJetOn (graphSeminorm (L := L) Fact.out hT) V z J →
        ContDiffOn ℝ ∞ (uncurry fun (s : ℝ) (q : ℝ × P) ↦ state (z q.2) s q.1) (univ ×ˢ (Icc 0 T ×ˢ V)) ∧
        ∀ n B, 0 ≤ B → NashMoser.JetBudget (graphSeminorm (L := L) Fact.out hT) V J (l n) n B →
          IsBoundedFamily n (fun _ ↦ C n * B) (Icc 0 T ×ˢ V) (fun (s : ℝ) (q : ℝ × P) ↦ state (z q.2) s q.1) := by
  obtain ⟨C,hC,hb⟩ := state_jet_bound (L := L) hT
  refine ⟨fun n ↦ n+2, fun n ↦ (2:ℝ)^n*C (n+2), fun n ↦ mul_nonneg (by positivity) (hC _), ?_⟩
  intro P _ _ V z J hV _ H
  have hh (n : ℕ) := eval_on_family hT hV H n (hC (n+2)) (hb (n+2))
  have hs := contDiffOn_infty.mpr (fun n ↦ (hh n).1)
  exact ⟨hs, fun n B hB hJ ↦ ⟨hs, (hh n).2 B hB hJ⟩⟩

end GPFilament.SeedCurve
