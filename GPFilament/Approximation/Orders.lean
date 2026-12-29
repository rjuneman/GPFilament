/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

import GPFilament.Approximation.SeedCurveScales
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Derivative orders and logarithmic bounds for finitely many stages -/

@[expose] public noncomputable section

open Set Filter
open scoped BigOperators Topology

namespace GPFilament

private theorem quarter_log_tendsto (D : ℝ) (q : ℕ) :
    Tendsto (fun ε : ℝ ↦ D * |Real.log ε| ^ q * ε ^ (1 / 4 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
  have H := ((isLittleO_abs_log_rpow_rpow_nhdsGT_zero (q : ℝ)
    (s := -(1 / 4 : ℝ)) (by norm_num)).tendsto_div_nhds_zero).const_mul D
  rw [mul_zero] at H
  refine H.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε
  simp only [Real.rpow_natCast, Real.rpow_neg (le_of_lt hε), div_inv_eq_mul, mul_assoc]

/-- A8: the orders of the stages. If a step from the order `F n` with the constant `G` gives the order `n` with the constant `C n * G ^ p n`, then for each number `K` of steps and each final order `m`
there are orders for all stages, and for small `ε` every step is admissible. The constants of all stages are at most a power of `|log ε|`. -/
theorem stage_orders (F p : ℕ → ℕ) {C : ℕ → ℝ} (hC : ∀ n, 1 ≤ C n) (p₀ : ℕ → ℕ) {C₀ : ℕ → ℝ} (hC₀ : ∀ n, 1 ≤ C₀ n) (K m : ℕ) :
    ∃ μ : ℕ → ℕ, (∀ k ≤ K, m ≤ μ k) ∧ (∀ k < K, F (μ (k + 1)) ≤ μ k ∧ μ (k + 1) ≤ μ k) ∧ ∃ (q : ℕ) (D : ℝ), 1 ≤ D ∧ ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
      ∃ G : ℕ → ℝ, G 0 = C₀ (μ 0) * |Real.log ε| ^ p₀ (μ 0) ∧ (∀ k < K, G (k + 1) = C (μ (k + 1)) * G k ^ p (μ (k + 1)) ∧ G (k + 1) * ε ^ (1 / 4 : ℝ) ≤ 1) ∧
        ∀ k ≤ K, 1 ≤ G k ∧ G k ≤ D * |Real.log ε| ^ q ∧ ε * G k ≤ 1 := by
  let backward (j : ℕ) : ℕ := Nat.rec m (fun _ n ↦ max (F n) n) j
  let μ := fun k ↦ backward (K - k)
  have hback (j : ℕ) : m ≤ backward j := by
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact ih.trans (le_max_right _ _)
  have hμ (k : ℕ) (hk : k < K) : F (μ (k + 1)) ≤ μ k ∧ μ (k + 1) ≤ μ k := by
    have hsub : K - k = (K - (k + 1)) + 1 := by omega
    change F (backward (K - (k + 1))) ≤ backward (K - k) ∧
      backward (K - (k + 1)) ≤ backward (K - k)
    rw [hsub]
    exact ⟨le_max_left _ _, le_max_right _ _⟩
  let exponent (k : ℕ) : ℕ := Nat.rec (p₀ (μ 0)) (fun k a ↦ a * p (μ (k + 1))) k
  let coefficient (k : ℕ) : ℝ := Nat.rec (C₀ (μ 0)) (fun k a ↦ C (μ (k + 1)) * a ^ p (μ (k + 1))) k
  have hcoeff (k : ℕ) : 1 ≤ coefficient k := by
    induction k with
    | zero => exact hC₀ _
    | succ k ih => exact one_le_mul_of_one_le_of_one_le (hC _) (one_le_pow₀ ih)
  let q := ∑ k ∈ Finset.range (K + 1), exponent k
  let D := 1 + ∑ k ∈ Finset.range (K + 1), coefficient k
  have hcoeff₀ (k : ℕ) : 0 ≤ coefficient k := zero_le_one.trans (hcoeff k)
  have hD : 1 ≤ D :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ hcoeff₀ k)
  have hDk (k : ℕ) (hk : k ≤ K) : coefficient k ≤ D :=
    (Finset.single_le_sum (fun j _ ↦ hcoeff₀ j) (Finset.mem_range.mpr (by omega))).trans
      (le_add_of_nonneg_left zero_le_one)
  have hqk (k : ℕ) (hk : k ≤ K) : exponent k ≤ q :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have hGate : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ε ∈ Ioo 0 1 ∧ 1 ≤ |Real.log ε| ∧ D * |Real.log ε| ^ q * ε ^ (1 / 4 : ℝ) < 1 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
      SeedCurve.log_abs_tendsto.eventually_ge_atTop (1 : ℝ),
      (quarter_log_tendsto D q).eventually_lt_const zero_lt_one] with ε hε hlog hsmall
    exact ⟨hε, hlog, hsmall⟩
  obtain ⟨η, hη, hSmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hGate
  refine ⟨μ, (fun k _ ↦ hback (K - k)), hμ, q, D, hD, η, hη, ?_⟩
  intro ε hε
  obtain ⟨hε₁, hlog, hsmall⟩ := hSmall hε
  let ℓ := |Real.log ε|
  let G := fun k ↦ coefficient k * ℓ ^ exponent k
  have hBound (k : ℕ) (hk : k ≤ K) : G k ≤ D * ℓ ^ q :=
    SeedCurve.log_budget_mono hlog (hcoeff₀ k) (hDk k hk) (hqk k hk)
  have hQuarter (k : ℕ) (hk : k ≤ K) : G k * ε ^ (1 / 4 : ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (hBound k hk) (Real.rpow_nonneg hε.1.le _)).trans hsmall.le
  refine ⟨G, rfl, ?_, ?_⟩
  · intro k hk
    refine ⟨?_, hQuarter (k + 1) (by omega)⟩
    change (C (μ (k + 1)) * coefficient k ^ p (μ (k + 1))) *
        ℓ ^ (exponent k * p (μ (k + 1))) = C (μ (k + 1)) * (coefficient k * ℓ ^ exponent k) ^ p (μ (k + 1))
    rw [mul_pow, pow_mul, mul_assoc]
  · intro k hk
    have hg : 1 ≤ G k := one_le_mul_of_one_le_of_one_le (hcoeff k) (one_le_pow₀ hlog)
    have hεq : ε ≤ ε ^ (1 / 4 : ℝ) := by
      nth_rw 1 [← Real.rpow_one ε]
      exact Real.rpow_le_rpow_of_exponent_ge hε.1 hε₁.2.le (by norm_num)
    refine ⟨hg, hBound k hk, ?_⟩
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hεq (zero_le_one.trans hg)).trans (hQuarter k hk)

end GPFilament
