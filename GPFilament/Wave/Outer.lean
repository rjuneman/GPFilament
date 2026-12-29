/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Wave.Pointwise
import all GPFilament.Wave.Pointwise

/-!
# The outer wave estimate W3 (Lemma 5.5)

Node W3 of `BLUEPRINT.md`. The source is the sum of a part with cubic decay and of parts that live in moving sets inside a fixed ball. The second
kind also has cubic decay, with a constant that depends on the ball, so the estimate follows from the one of W4.
-/

@[expose] public section

open MeasureTheory Set Metric Function
open scoped ContDiff

set_option autoImplicit false

noncomputable section

namespace GPFilament

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

open Wave

/-- W3: Lemma 5.5 for Kirchhoff's solution. The sets `S ν t` stay in the ball of radius `ρ`. The constant depends on `m`, on the number `N` of
sets and on `ρ`. -/
theorem weighted_wave (m N : ℕ) (ρ : ℝ) : ∃ C : ℝ, ∀ {T M : ℝ} {F : ℝ³ → ℝ → ℝ} {S : Fin N → ℝ → Set ℝ³}, 0 < T →
    ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ Icc 0 T) → (∀ ν, ∀ t ∈ Icc 0 T, S ν t ⊆ closedBall 0 ρ) →
    (∀ k ≤ m, ∀ x, ∀ t ∈ Icc 0 T, ‖iteratedFDerivWithin ℝ k (uncurry F) (univ ×ˢ Icc 0 T) (x, t)‖ ≤
      M * ((√(1 + ‖x‖ ^ 2) ^ 3)⁻¹ + ∑ ν, (S ν t).indicator 1 x)) →
    ∀ k ≤ m, ∀ x, ∀ t ∈ Icc 0 T, ‖iteratedFDerivWithin ℝ k (uncurry (kirchhoff F)) (univ ×ˢ Icc 0 T) (x, t)‖ ≤
      C * M * Real.log (2 + T) * (√(1 + ‖x‖ ^ 2))⁻¹ := by
  obtain ⟨C, _, hC⟩ := Wave.pointwise_global m
  set B : ℝ := 1 + N * √(1 + ρ ^ 2) ^ 3 with hB
  refine ⟨C * B, fun {T M F S} hT hF hS hd k hk x t ht ↦ ?_⟩
  have hM : 0 ≤ M := by
    have h := (norm_nonneg _).trans (hd 0 (Nat.zero_le m) 0 0 ⟨le_rfl, hT.le⟩)
    have h' : (0 : ℝ) < (√(1 + ‖(0 : ℝ³)‖ ^ 2) ^ 3)⁻¹ + ∑ ν, (S ν 0).indicator 1 (0 : ℝ³) :=
      add_pos_of_pos_of_nonneg (by positivity) (Finset.sum_nonneg fun ν _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    exact nonneg_of_mul_nonneg_left h h'
  -- the localised parts have cubic decay as well
  have hind (y : ℝ³) (s : ℝ) (hs : s ∈ Icc 0 T) (ν : Fin N) :
      (S ν s).indicator (1 : ℝ³ → ℝ) y ≤ √(1 + ρ ^ 2) ^ 3 * (√(1 + ‖y‖ ^ 2) ^ 3)⁻¹ := by
    by_cases hy : y ∈ S ν s
    · have hyρ : ‖y‖ ≤ ρ := by simpa using hS ν s hs hy
      rw [indicator_of_mem hy, Pi.one_apply, ← div_eq_mul_inv, one_le_div (by positivity)]
      gcongr
    · rw [indicator_of_notMem hy]; positivity
  have hdec : HasCubicDecay T m (M * B) F := fun j hj y s hs ↦ by
    refine (hd j hj y s hs).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hM
    calc _ ≤ (√(1 + ‖y‖ ^ 2) ^ 3)⁻¹ + ∑ _ν : Fin N, √(1 + ρ ^ 2) ^ 3 * (√(1 + ‖y‖ ^ 2) ^ 3)⁻¹ :=
          add_le_add_right (Finset.sum_le_sum fun ν _ ↦ hind y s hs ν) _
      _ = B * (√(1 + ‖y‖ ^ 2) ^ 3)⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hB]; ring
  obtain ⟨G, hG, he, hkG⟩ := smooth_extension hT hF
  rw [slab_jet_eq hT (smooth_kirchhoff hG) hkG k ⟨mem_univ _, ht⟩]
  refine (hC hT hG he hdec k hk (x, t) ⟨mem_univ _, ht⟩).trans_eq ?_
  rw [show Wave.bracket (x, t).1 = √(1 + ‖x‖ ^ 2) from rfl]
  ring

end GPFilament
