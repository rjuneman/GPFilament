/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CurveExistenceBounds
import GPFilament.Analysis.CircleProducts
import GPFilament.Curve.FieldChart

/-! # Uniform bounds for the graph coefficients on the closed slab -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.CorrectedGraph

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem slice_norm_bound {L T : ℝ} [Fact (0 < L)] (hT : 0 < T) {e : ℝ → ℝ → ℝ³}
    (he : ContDiffOn ℝ ∞ (uncurry e) (univ ×ˢ Icc 0 T)) (hp : ∀ t ∈ Icc 0 T, Periodic (e · t) L) :
    ∃ B : ℕ → ℝ, (∀ m, 0 ≤ B m) ∧ ∀ t ∈ Icc 0 T, ∀ m, circleNorm L m (e · t) ≤ B m := by
  have hL : 0 < L := Fact.out
  have hd (q : ℕ) := CurveExistence.periodic_sup_bound
    (CurveExistence.contDiffOn_spaceJet hT he q).continuousOn
    (fun t ht ↦ CurveExistence.periodic_iterated (hp t ht) q)
  choose D hD using hd
  let A (m : ℕ) := ∑ q ∈ Finset.range (m+1), |D q|
  have hA (m : ℕ) : 0 ≤ A m := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨fun m ↦ √(m+1:ℝ)*(A m*√L),fun m ↦ by positivity,?_⟩
  intro t ht m
  apply circleNorm_le_of_L2_bound hL.le (mul_nonneg (hA m) (Real.sqrt_nonneg _))
  intro q hq
  have hqd : D q ≤ A m := (le_abs_self _).trans
    (Finset.single_le_sum (fun j _ ↦ abs_nonneg (D j)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hq)))
  exact circleL2_le_const hL.le
    ((FieldChart.iterated_smooth (contDiff_slice he ht) q).continuous) (hA m)
    (fun s _ ↦ (hD q t ht s).trans hqd)

theorem inner_norm_bound {L T : ℝ} [Fact (0 < L)] (hT : 0 < T) {e : ℝ → ℝ → ℝ³}
    (he : ContDiffOn ℝ ∞ (uncurry e) (univ ×ˢ Icc 0 T)) (hp : ∀ t ∈ Icc 0 T, Periodic (e · t) L)
    (C : ℕ → ℝ) :
    ∃ B : ℕ → ℝ, (∀ m, 0 ≤ B m) ∧ ∀ {g : ℝ → ℝ → ℝ³} {α : ℝ}, 0 ≤ α →
      ContDiffOn ℝ ∞ (uncurry g) (univ ×ˢ Icc 0 T) → (∀ t ∈ Icc 0 T, Periodic (g · t) L) →
      (∀ t ∈ Icc 0 T, ∀ m, circleNorm L m (g · t) ≤ C m*α) →
      ∀ t ∈ Icc 0 T, ∀ m, circleNorm L m (fun s ↦ ⟪g s t,e s t⟫_ℝ) ≤ B m*α := by
  have hL : 0 < L := Fact.out
  obtain ⟨A,hA,hAn⟩ := slice_norm_bound hT he hp
  have hbil (m : ℕ) := circleNorm_bilin (E := ℝ³) (F := ℝ³) (G := ℝ) hL (le_max_right m 1)
  choose D hD using hbil
  let J : ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ := innerSL ℝ
  have hJ : 0 ≤ ‖J‖ := ContinuousLinearMap.opNorm_nonneg J
  let B (m : ℕ) := |D m| * ‖J‖ * (|C (max m 1)| * A 1 + |C 1| * A (max m 1))
  refine ⟨B,fun m ↦ mul_nonneg (mul_nonneg (abs_nonneg _) hJ)
    (add_nonneg (mul_nonneg (abs_nonneg _) (hA 1)) (mul_nonneg (abs_nonneg _) (hA _))),?_⟩
  intro g α hα hg hgp hgn t ht m
  let n := max m 1
  have H := hD m J ⟨contDiff_slice hg ht,hgp t ht⟩ ⟨contDiff_slice he ht,hp t ht⟩
  have hg₁ (q : ℕ) : circleNorm L q (g · t) ≤ |C q| * α :=
    (hgn t ht q).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hα)
  let a := circleNorm L n (g · t)*circleNorm L 1 (e · t)+
    circleNorm L 1 (g · t)*circleNorm L n (e · t)
  have ha : 0 ≤ a := by
    exact add_nonneg (mul_nonneg (circleNorm_nonneg ..) (circleNorm_nonneg ..))
      (mul_nonneg (circleNorm_nonneg ..) (circleNorm_nonneg ..))
  calc
    _ ≤ circleNorm L n (fun s ↦ ⟪g s t,e s t⟫_ℝ) := circleNorm_mono hL.le (le_max_left _ _)
    _ ≤ D m*‖J‖*a := H
    _ ≤ |D m| * ‖J‖*a :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hJ) ha
    _ ≤ |D m| * ‖J‖*((|C n| * α)*A 1+(|C 1| * α)*A n) := by
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul (hg₁ n) (hAn t ht 1) (circleNorm_nonneg ..) (mul_nonneg (abs_nonneg _) hα))
        (mul_le_mul (hg₁ 1) (hAn t ht n) (circleNorm_nonneg ..) (mul_nonneg (abs_nonneg _) hα)))
        (by positivity)
    _ = B m*α := by dsimp [B,n]; ring

end GPFilament.CorrectedGraph
