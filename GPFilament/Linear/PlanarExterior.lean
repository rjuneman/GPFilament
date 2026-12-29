/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.PlanarDensities

/-! # The angular block estimate away from the core -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace GPFilament.PlanarCoercivity

theorem exists_exteriorRadius {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ P : ℝ, 1 ≤ P ∧ ∀ r ≥ P, 8 ≤ w r ^ 2 * r ^ 2 := by
  obtain ⟨P,hP⟩ := eventually_atTop.1 ((tendsto_order.1 hw.tendsto_atTop).1 (1/2) (by norm_num))
  refine ⟨max 6 P,(by norm_num : (1 : ℝ) ≤ 6).trans (le_max_left _ _),fun r hr ↦ ?_⟩
  have hw₀ := hP r ((le_max_right _ _).trans hr)
  have hr₀ := (le_max_left 6 P).trans hr
  have hw₂ : (1/4 : ℝ) ≤ w r ^ 2 := by nlinarith
  have hr₂ : (36 : ℝ) ≤ r ^ 2 := by nlinarith
  nlinarith [mul_le_mul hw₂ hr₂ (by norm_num : (0 : ℝ) ≤ 36) (sq_nonneg (w r))]

theorem phase_control {w : ℝ → ℝ} (hw : IsVortexProfile w) {k : ℕ} (hk : 1 ≤ k)
    {α β : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hw₈ : 8 ≤ w r ^ 2 * r ^ 2) :
    blockEnergy w k α β r ≤ 14 * phase w k α β r := by
  let x := α r
  let y := β r
  let n : ℝ := k
  let m := x ^ 2 + y ^ 2
  let q := logDeriv w r
  let X := w r ^ 2 * y ^ 2
  let V := (deriv α r - q * x) ^ 2 + (deriv β r - q * y) ^ 2
  let K := n ^ 2 * m / r ^ 2
  have hn : 1 ≤ n := by dsimp [n]; exact_mod_cast hk
  have hn₂ : 1 ≤ n ^ 2 := by nlinarith
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  have hr₂ : 0 < r ^ 2 := sq_pos_of_pos hr
  have hmass : m / r ^ 2 ≤ K :=
    div_le_div_of_nonneg_right (by nlinarith [mul_nonneg (sub_nonneg.mpr hn₂) hm]) hr₂.le
  have hq₀ : 0 ≤ q := (hw.toGL.logDeriv_pos hr).le
  have hq₁ : q ≤ 1 / r := (hw.toGL.logDeriv_lt_inv hr).le
  have hq₂ : q ^ 2 ≤ (1 / r) ^ 2 := pow_le_pow_left₀ hq₀ hq₁ 2
  have hdiff : deriv α r ^ 2 + deriv β r ^ 2 ≤ 2 * V + 2 * (m / r ^ 2) := by
    have he : (1 / r) ^ 2 * m = m / r ^ 2 := by ring
    have hqm := mul_le_mul_of_nonneg_right hq₂ hm
    rw [he] at hqm
    dsimp [V] at ⊢
    nlinarith [sq_nonneg (deriv α r - 2 * q * x),sq_nonneg (deriv β r - 2 * q * y),
      show q ^ 2 * m = q ^ 2 * x ^ 2 + q ^ 2 * y ^ 2 by simp only [m]; ring]
  have hd : ((n ^ 2 + 1) * m - 4 * n * (x * y)) / r ^ 2 ≤ 4 * K := by
    have hn₀ : 0 ≤ n := by linarith
    have hnm : 0 ≤ (4 * n ^ 2 - (n ^ 2 + 1 + 2 * n)) * m :=
      mul_nonneg (by nlinarith [sq_nonneg (n - 1)]) hm
    have h : (n ^ 2 + 1) * m - 4 * n * (x * y) ≤ 4 * (n ^ 2 * m) := by
      nlinarith [mul_nonneg hn₀ (sq_nonneg (x + y)),show n * m = n * x ^ 2 + n * y ^ 2 by simp only [m]; ring]
    calc
      _ ≤ 4 * (n ^ 2 * m) / r ^ 2 := div_le_div_of_nonneg_right h hr₂.le
      _ = _ := by dsimp [K]; ring
  have hmass' : m / (1 + r ^ 2) ≤ K :=
    (div_le_div_of_nonneg_left hm hr₂ (by linarith)).trans hmass
  have hcross : 4 * n * (x * y) ≤ n ^ 2 * m / 2 + 8 * y ^ 2 := by
    dsimp [m]
    nlinarith [sq_nonneg (n * x - 4 * y),sq_nonneg (n * y)]
  have h8 : 8 * y ^ 2 / r ^ 2 ≤ X := by
    apply (div_le_iff₀ hr₂).mpr
    simpa only [X,mul_assoc,mul_left_comm,mul_comm] using
      mul_le_mul_of_nonneg_right hw₈ (sq_nonneg y)
  have hP : V + K / 2 + X ≤ V + (n ^ 2 * m - 4 * n * (x * y)) / r ^ 2 + 2 * X := by
    have hc := div_le_div_of_nonneg_right hcross hr₂.le
    simp only [add_div,div_right_comm _ 2 (r ^ 2),sub_div] at hc ⊢
    change 4 * n * (x * y) / r ^ 2 ≤ K / 2 + 8 * y ^ 2 / r ^ 2 at hc
    change V + K / 2 + X ≤ V + (K - 4 * n * (x * y) / r ^ 2) + 2 * X
    linarith
  unfold phase
  rw [mul_assoc (2 : ℝ) (w r ^ 2) (β r ^ 2)]
  change (deriv α r ^ 2 + deriv β r ^ 2 + ((n ^ 2 + 1) * m - 4 * n * (x * y)) / r ^ 2 +
    m / (1 + r ^ 2) + X) * r ≤ 14 * ((V + (n ^ 2 * m - 4 * n * (x * y)) / r ^ 2 + 2 * X) * r)
  rw [← mul_assoc (14 : ℝ)]
  apply mul_le_mul_of_nonneg_right _ hr.le
  linarith

theorem exterior_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) {P R : ℝ}
    (hP : 0 < P) (hPR : P ≤ R) (hw₈ : ∀ r ≥ P, 8 ≤ w r ^ 2 * r ^ 2)
    {k : ℕ} (hk : 1 ≤ k) {α β : ℝ → ℝ} (hα : ContDiff ℝ 1 α) (hβ : ContDiff ℝ 1 β)
    (hE : IntervalIntegrable (blockEnergy w k α β) volume P R) :
    (∫ r in P..R, blockEnergy w k α β r) ≤
      14 * ((∫ r in P..R, blockDensity w k α β r) - flux w α β R + flux w α β P) := by
  obtain ⟨hi,he⟩ := phase_integral hw hP hPR hα hβ (k := k)
  have h := intervalIntegral.integral_mono_on hPR hE (hi.const_mul 14) fun r hr ↦
    phase_control hw hk (hP.trans_le hr.1) (hw₈ r hr.1)
  rw [intervalIntegral.integral_const_mul] at h
  rw [he]
  linarith

end GPFilament.PlanarCoercivity
