/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.TranslateJets
public import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno

/-! # The weighted chain rule on a slab -/

@[expose] public section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff BigOperators

noncomputable section

namespace GPFilament

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {T : ℝ}

private theorem sum_partition_weights {n : ℕ} (a : OrderedFinpartition n) (w : Fin n → Bool) :
    ∑ i, jetWeight (w ∘ a.emb i) = jetWeight w := by
  exact a.sum_sigma_eq_sum (fun i => if w i then 2 else 1)

private theorem exists_iteratedFDeriv_bound {U K : Set X} {H : X → Y} (hU : IsOpen U)
    (hH : ContDiffOn ℝ ∞ H U) (hK : IsCompact K) (hKU : K ⊆ U) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k ≤ m, ∀ x ∈ K, ‖iteratedFDeriv ℝ k H x‖ ≤ B := by
  have he (k : ℕ) : ∃ b : ℝ, ∀ x ∈ K, ‖iteratedFDeriv ℝ k H x‖ ≤ b := by
    apply hK.exists_bound_of_continuousOn
    apply ((hH.continuousOn_iteratedFDerivWithin (by simp) hU.uniqueDiffOn).congr
      (fun x hx => (iteratedFDerivWithin_of_isOpen k hU hx).symm)).mono hKU
  choose b hb using he
  let B := ∑ k ∈ Finset.range (m + 1), max 0 (b k)
  refine ⟨B, Finset.sum_nonneg fun k _ => le_max_left 0 (b k), fun k hk x hx => ?_⟩
  exact ((hb k x hx).trans (le_max_right _ _)).trans
    (Finset.single_le_sum (fun i _ => le_max_left 0 (b i)) (Finset.mem_range.mpr (by omega)))

/-- Weighted chain rule on a slab. The exponent in each term is the sum of the weights
of its input directions and hence is the weight of the entire derivative. -/
theorem exists_weighted_composition_bound (hT : 0 < T) {U K : Set X} {H : X → Y}
    (hU : IsOpen U) (hH : ContDiffOn ℝ ∞ H U) (hK : IsCompact K) (hKU : K ⊆ U)
    (m : ℕ) {A : ℝ} (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : ℝ × ℝ → X),
      ContDiffOn ℝ ∞ J (timeSlab T) → MapsTo J (timeSlab T) K →
      ∀ κ : ℝ, 1 ≤ κ →
      (∀ n (w : Fin n → Bool), jetWeight w ≤ m → ∀ x ∈ timeSlab T,
        ‖evalJet J w x T‖ ≤ A * κ ^ jetWeight w) →
      ∀ n (w : Fin n → Bool), jetWeight w ≤ m → ∀ x ∈ timeSlab T,
        ‖evalJet (H ∘ J) w x T‖ ≤ C * κ ^ jetWeight w := by
  obtain ⟨B, hB, hHB⟩ := exists_iteratedFDeriv_bound hU hH hK hKU m
  let M : ℝ := ∑ n ∈ Finset.range (m + 1), (Fintype.card (OrderedFinpartition n) : ℝ)
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine ⟨M * (B * A ^ m), mul_nonneg hM (mul_nonneg hB (by positivity)),
    fun J hJ hJK κ hκ hbound n w hw x hx => ?_⟩
  have hn : n ≤ m := (le_jetWeight w).trans hw
  have hD := timeSlab_uniqueDiffOn hT
  have hcomp := iteratedFDerivWithin_comp (hH _ (hKU (hJK hx))) (hJ x hx) hU.uniqueDiffOn hD hx
    (fun _ hx => hKU (hJK hx)) (i := n) (by simp)
  have hterm (a : OrderedFinpartition n) :
      ‖(ftaylorSeriesWithin ℝ H U (J x)).compAlongOrderedFinpartition
        (ftaylorSeriesWithin ℝ J (timeSlab T) x) a (jetAxis ∘ w)‖ ≤
        (B * A ^ m) * κ ^ jetWeight w := by
    rw [FormalMultilinearSeries.compAlongOrderedFinpartition_apply, ftaylorSeriesWithin,
      iteratedFDerivWithin_of_isOpen _ hU (hKU (hJK hx))]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    have hsum := sum_partition_weights a w
    have hpart (i : Fin a.length) : jetWeight (w ∘ a.emb i) ≤ m :=
      (Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => Nat.zero_le (jetWeight (w ∘ a.emb j)))
        (Finset.mem_univ i)).trans (hsum.le.trans hw)
    have hprod :
        (∏ i, ‖a.applyOrderedFinpartition
          (fun i => ftaylorSeriesWithin ℝ J (timeSlab T) x (a.partSize i)) (jetAxis ∘ w) i‖) ≤
          ∏ i, (A * κ ^ jetWeight (w ∘ a.emb i)) := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro i _
      exact hbound _ _ (hpart i) _ hx
    calc
      _ ≤ B * (∏ i, A * κ ^ jetWeight (w ∘ a.emb i)) :=
        mul_le_mul (hHB _ (a.length_le.trans hn) _ (hJK hx)) hprod (Finset.prod_nonneg fun _ _ => norm_nonneg _) hB
      _ = (B * A ^ a.length) * κ ^ jetWeight w := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc]
      _ ≤ _ := by gcongr; exact a.length_le.trans hn
  unfold evalJet
  rw [hcomp, FormalMultilinearSeries.taylorComp, sum_apply]
  calc
    _ ≤ ∑ a : OrderedFinpartition n, ‖(ftaylorSeriesWithin ℝ H U (J x)).compAlongOrderedFinpartition
        (ftaylorSeriesWithin ℝ J (timeSlab T) x) a (jetAxis ∘ w)‖ := norm_sum_le _ _
    _ ≤ ∑ _a : OrderedFinpartition n, (B * A ^ m) * κ ^ jetWeight w :=
      Finset.sum_le_sum fun a _ => hterm a
    _ = ((Fintype.card (OrderedFinpartition n) : ℝ) * (B * A ^ m)) * κ ^ jetWeight w := by
      simp [mul_assoc]
    _ ≤ _ := by
      have hcard : (Fintype.card (OrderedFinpartition n) : ℝ) ≤ M :=
        Finset.single_le_sum (f := fun k => (Fintype.card (OrderedFinpartition k) : ℝ))
          (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
      gcongr

end GPFilament
