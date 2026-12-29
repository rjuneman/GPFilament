/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.NashMoser.Step
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Convergence of the Nash–Moser iteration

Node N2 of `BLUEPRINT.md`. The parameter of step `k` is `θ_k = q_k ^ 2` with
`q_{k+1} = q_k ^ (3/2)`, so `θ_{k+1} = q_k ^ 3`.

## Main result

* `newton_convergence`: the equation `Φ u = d` has a solution when `d - Φ 0` is small in grade `1` and at most `1` in
  grade `24`. The smallness and the constants of the tame estimates depend only on `C`, `r` and `η`, not on the spaces or
  the maps.
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace GPFilament.NashMoser

/-- The parameters of the iteration: `q_{k+1} = q_k ^ (3/2)`. -/
def stepParam (q₀ : ℝ) : ℕ → ℝ
  | 0 => q₀
  | k + 1 => stepParam q₀ k * √(stepParam q₀ k)

theorem stepParam_ge {q₀ : ℝ} (h : 4 ≤ q₀) (k : ℕ) : q₀ * 2 ^ k ≤ stepParam q₀ k := by
  induction k with
  | zero => simp [stepParam]
  | succ k ih =>
    have h4 : 4 ≤ stepParam q₀ k := by
      have : q₀ * 1 ≤ q₀ * 2 ^ k := by gcongr; exact one_le_pow₀ (by norm_num)
      linarith
    have h2 : 2 ≤ √(stepParam q₀ k) := Real.le_sqrt_of_sq_le (by linarith)
    calc q₀ * 2 ^ (k + 1) = q₀ * 2 ^ k * 2 := by ring
      _ ≤ stepParam q₀ k * √(stepParam q₀ k) := by gcongr

theorem four_le_stepParam {q₀ : ℝ} (h : 4 ≤ q₀) (k : ℕ) : 4 ≤ stepParam q₀ k := by
  have h1 : q₀ * 1 ≤ q₀ * 2 ^ k := by gcongr; exact one_le_pow₀ (by norm_num)
  linarith [stepParam_ge h k]

theorem stepParam_sq {q₀ : ℝ} (h : 4 ≤ q₀) (k : ℕ) : stepParam q₀ (k + 1) ^ 2 = stepParam q₀ k ^ 3 := by
  have h4 := four_le_stepParam h k
  rw [stepParam, mul_pow, Real.sq_sqrt (by linarith)]
  ring

theorem stepParam_inv_le {q₀ : ℝ} (h : 4 ≤ q₀) (k : ℕ) : (stepParam q₀ k)⁻¹ ≤ q₀⁻¹ * (1 / 2) ^ k := by
  rw [one_div, inv_pow, ← mul_inv]
  exact inv_anti₀ (by positivity) (stepParam_ge h k)

/-- The constants of the growth estimates stay bounded, because `L ≤ q_k ^ 2` for all large `k`. -/
theorem exists_growth_constants {q₀ : ℝ} (h : 4 ≤ q₀) (L : ℝ) :
    ∃ (m : ℕ → ℝ) (B : ℝ), m 0 = 1 ∧ (∀ k, 1 ≤ m k ∧ m k ≤ B) ∧ ∀ k, L * m k ≤ m (k + 1) * stepParam q₀ k ^ 2 := by
  let m : ℕ → ℝ := fun k ↦ Nat.rec 1 (fun k a ↦ max a (L * a / stepParam q₀ k ^ 2)) k
  have hs (k : ℕ) : m (k + 1) = max (m k) (L * m k / stepParam q₀ k ^ 2) := rfl
  have hmono : Monotone m := monotone_nat_of_le_succ fun k ↦ by rw [hs]; exact le_max_left _ _
  have h1 (k : ℕ) : 1 ≤ m k := hmono (Nat.zero_le k)
  obtain ⟨k₀, hk₀⟩ := pow_unbounded_of_one_lt L (one_lt_two : (1 : ℝ) < 2)
  have hbig (k : ℕ) (hk : k₀ ≤ k) : L ≤ stepParam q₀ k ^ 2 := by
    have h2 : (2 : ℝ) ^ k₀ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
    have h3 : 1 * (2 : ℝ) ^ k ≤ q₀ * 2 ^ k := by gcongr; linarith
    have h4 := four_le_stepParam h k
    nlinarith [stepParam_ge h k]
  have hconst (j : ℕ) : m (k₀ + j) = m k₀ := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have h4 := four_le_stepParam h (k₀ + j)
      rw [← add_assoc, hs, ← ih, max_eq_left]
      rw [div_le_iff₀ (by positivity), mul_comm]
      have := h1 (k₀ + j)
      gcongr
      exact hbig _ (Nat.le_add_right _ _)
  refine ⟨m, m k₀, rfl, fun k ↦ ⟨h1 k, ?_⟩, fun k ↦ ?_⟩
  · rcases le_total k k₀ with hk | hk
    · exact hmono hk
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      exact (hconst j).le
  · have h4 := four_le_stepParam h k
    rw [hs, ← div_le_iff₀ (by positivity)]
    exact le_max_right _ _

section Iterate

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- The iteration `(u_k, v_k)`: `u_{k+1} = v_k + Ψ(v_k)(d - Φ(v_k))` and `v_{k+1} = S_θ u_{k+1}` with `θ = θ_{k+1}`. -/
def iterate (Φ : X → Y) (Ψ : X → Y → X) (S : ℝ → X → X) (d : Y) (q₀ : ℝ) : ℕ → X × X
  | 0 => (0, 0)
  | k + 1 =>
    ((iterate Φ Ψ S d q₀ k).2 + Ψ (iterate Φ Ψ S d q₀ k).2 (d - Φ (iterate Φ Ψ S d q₀ k).2),
      S (stepParam q₀ (k + 1) ^ 2)
        ((iterate Φ Ψ S d q₀ k).2 + Ψ (iterate Φ Ψ S d q₀ k).2 (d - Φ (iterate Φ Ψ S d q₀ k).2)))

variable {C : ℕ → ℝ} {r : ℝ} {N : ℕ → Seminorm ℝ X} {M : ℕ → Seminorm ℝ Y} {Φ : X → Y}
  {D : X → X → Y} {Ψ : X → Y → X} {S : ℝ → X → X}

/-- The invariants of the low grades hold at every step, and grade `2` stays below `η`. -/
theorem IsTameProblem.iterate_low (H : IsTameProblem C r N M Φ D Ψ S) (hN : IsGraded N) (hr1 : r ≤ 1) {η : ℝ}
    (hη : 0 < η) (hηr : η ≤ r) {d : Y} {q₀ : ℝ} (hq₀ : q₀ = 3200 * C 25 ^ 9 / η) (h1 : M 1 (d - Φ 0) ≤ q₀⁻¹ ^ 20)
    (h24 : M 24 (d - Φ 0) ≤ 1) (k : ℕ) :
    LowBounds r N M Φ S d (stepParam q₀ k) (iterate Φ Ψ S d q₀ k).1 (iterate Φ Ψ S d q₀ k).2 ∧
      N 2 (iterate Φ Ψ S d q₀ k).2 ≤ η * (1 - (1 / 2) ^ k) := by
  set K := C 25 with hKdef
  have hK1 : 1 ≤ K := H.one_le 25
  have hK9 : 1 ≤ K ^ 9 := one_le_pow₀ hK1
  have hr : 0 ≤ r := hη.le.trans hηr
  have hη1 : η ≤ 1 := hηr.trans hr1
  have hq3200 : 3200 * K ^ 9 ≤ q₀ := by rw [hq₀, le_div_iff₀ hη]; exact mul_le_of_le_one_right (by positivity) hη1
  have hq4 : 4 ≤ q₀ := by linarith
  induction k with
  | zero =>
    have hS : S (q₀ ^ 2) 0 = 0 := by
      apply hN.separated
      have := H.smooth (q₀ ^ 2) 0 0 0 (one_le_pow₀ (by linarith)) le_rfl (by norm_num)
      rw [map_zero, mul_zero, mul_zero] at this
      exact this.antisymm (apply_nonneg _ _)
    refine ⟨⟨hS.symm, by simpa [iterate] using hr, by simpa [iterate] using hr, h1, ?_⟩, by simp [iterate]⟩
    simpa [iterate, stepParam] using one_le_pow₀ (n := 12) (show 1 ≤ q₀ by linarith)
  | succ k ih =>
    obtain ⟨hlow, h2⟩ := ih
    have hqk := four_le_stepParam hq4 k
    have hp0 : 0 ≤ (stepParam q₀ k)⁻¹ := by positivity
    have hp1 : (stepParam q₀ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    -- the increment of the ball
    have hinc : 11 * K ^ 4 * (stepParam q₀ k)⁻¹ ^ 14 ≤ η * (1 / 2) ^ (k + 1) := by
      have e1 : (stepParam q₀ k)⁻¹ ^ 14 ≤ q₀⁻¹ * (1 / 2) ^ k :=
        (pow_le_of_le_one hp0 hp1 (by norm_num)).trans (stepParam_inv_le hq4 k)
      have e2 : K ^ 4 ≤ K ^ 9 := pow_le_pow_right₀ hK1 (by norm_num)
      have e3 : 22 * K ^ 9 * q₀⁻¹ ≤ η := by
        rw [hq₀, inv_div, mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [mul_pos hη (show 0 < K ^ 9 by positivity)]
      calc _ ≤ 11 * K ^ 9 * (q₀⁻¹ * (1 / 2) ^ k) := by gcongr
        _ = 22 * K ^ 9 * q₀⁻¹ * (1 / 2) ^ (k + 1) := by ring
        _ ≤ _ := by gcongr
    have hle : η * (1 - (1 / 2) ^ k) + η * (1 / 2) ^ (k + 1) = η * (1 - (1 / 2) ^ (k + 1)) := by ring
    have hle1 : η * (1 - (1 / 2) ^ (k + 1)) ≤ η :=
      mul_le_of_le_one_right hη.le (sub_le_self _ (by positivity))
    have hroom : N 0 (iterate Φ Ψ S d q₀ k).2 + 4 * K ^ 2 * (stepParam q₀ k)⁻¹ ^ 18 ≤ r := by
      have e1 := hN.mono (Nat.zero_le 2) (iterate Φ Ψ S d q₀ k).2
      have e2 : 4 * K ^ 2 * (stepParam q₀ k)⁻¹ ^ 18 ≤ 11 * K ^ 4 * (stepParam q₀ k)⁻¹ ^ 14 := by
        have a1 : K ^ 2 ≤ K ^ 4 := pow_le_pow_right₀ hK1 (by norm_num)
        have a2 : (stepParam q₀ k)⁻¹ ^ 18 ≤ (stepParam q₀ k)⁻¹ ^ 14 := pow_le_pow_of_le_one hp0 hp1 (by norm_num)
        gcongr
        norm_num
      linarith
    have hbig : 200 * K ^ 9 ≤ stepParam q₀ k ^ 2 := by
      have e1 : q₀ * 1 ≤ q₀ * 2 ^ k := by gcongr; exact one_le_pow₀ (by norm_num)
      nlinarith [stepParam_ge hq4 k]
    have := H.step_low hN hr hr1 le_rfl hbig (by linarith) (stepParam_sq hq4 k) hlow h24 hroom
    exact ⟨this.1, by rw [← hle]; exact this.2.trans (by linarith)⟩

/-- **An arbitrary grade along the iteration.** The increments decay geometrically, with a constant that is linear in the
norm of the data `n + 10`, and depends otherwise only on the bound `B` of the growth constants. -/
theorem IsTameProblem.iterate_tame (H : IsTameProblem C r N M Φ D Ψ S) (hN : IsGraded N) (hM : IsGraded M)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) {d : Y} {q₀ : ℝ} (hq₀ : 4 ≤ q₀)
    (hlow : ∀ k, LowBounds r N M Φ S d (stepParam q₀ k) (iterate Φ Ψ S d q₀ k).1 (iterate Φ Ψ S d q₀ k).2)
    (n : ℕ) {K B : ℝ} {m : ℕ → ℝ} (hK : C 25 ≤ K) (hKn : C (n + 11) ≤ K) (hm0 : m 0 = 1)
    (hm : ∀ k, 1 ≤ m k ∧ m k ≤ B) (hms : ∀ k, 9 * K ^ 3 * m k ≤ m (k + 1) * stepParam q₀ k ^ 2) (k : ℕ) :
    N n ((iterate Φ Ψ S d q₀ (k + 1)).2 - (iterate Φ Ψ S d q₀ k).2) ≤
      108 * K ^ 9 * B * (1 + M (n + 10) (d - Φ 0)) * (1 / 2) ^ k := by
  set E := 1 + M (n + 10) (d - Φ 0) with hE
  have hK1 : 1 ≤ K := (H.one_le 25).trans hK
  have hE1 : 1 ≤ E := by linarith [apply_nonneg (M (n + 10)) (d - Φ 0)]
  have hB1 : 1 ≤ B := (hm 0).1.trans (hm 0).2
  have hA1 : 1 ≤ B * E := one_le_mul_of_one_le_of_one_le hB1 hE1
  have hq (k : ℕ) : 1 ≤ stepParam q₀ k := by linarith [four_le_stepParam hq₀ k]
  -- the growth of the grade `n + 9`
  have hgrow (k : ℕ) : 1 + N (n + 9) (iterate Φ Ψ S d q₀ k).1 ≤ m k * E * stepParam q₀ k ^ 12 := by
    induction k with
    | zero =>
      have : 1 ≤ E * q₀ ^ 12 := one_le_mul_of_one_le_of_one_le hE1 (one_le_pow₀ (by linarith))
      simpa [iterate, stepParam, hm0] using this
    | succ k ih =>
      have h1 : 1 + M (n + 9 + 1) (d - Φ 0) ≤ m k * E * stepParam q₀ k ^ 12 := by
        have a1 : E ≤ m k * E := le_mul_of_one_le_left (by linarith) (hm k).1
        have a2 : m k * E ≤ m k * E * stepParam q₀ k ^ 12 :=
          le_mul_of_one_le_right (by linarith) (one_le_pow₀ (hq k))
        exact a1.trans a2
      have h2 := H.step_growth hN hr hr1 (n := n + 9) (hq k) hKn (hlow k) h1 ih
      have e : stepParam q₀ (k + 1) ^ 12 = stepParam q₀ k ^ 18 := by
        rw [show stepParam q₀ (k + 1) ^ 12 = (stepParam q₀ (k + 1) ^ 2) ^ 6 by ring, stepParam_sq hq₀, ← pow_mul]
      have hq0 : 0 ≤ stepParam q₀ k := by linarith [hq k]
      calc _ ≤ _ := h2
        _ = 9 * K ^ 3 * m k * (E * stepParam q₀ k ^ 16) := by ring
        _ ≤ m (k + 1) * stepParam q₀ k ^ 2 * (E * stepParam q₀ k ^ 16) :=
            mul_le_mul_of_nonneg_right (hms k) (by positivity)
        _ = _ := by rw [e]; ring
  have hgrow' (k : ℕ) : 1 + N (n + 9) (iterate Φ Ψ S d q₀ k).1 ≤ B * E * stepParam q₀ k ^ 12 :=
    (hgrow k).trans (by have := (hm k).2; have := hq k; gcongr)
  have hstep (k : ℕ) := H.step_tame hN hM hr hr1 (n := n) (A := B * E) hK ((H.mono (by omega)).trans hKn) (hq k)
    (stepParam_sq hq₀ k) (hlow k) (hlow (k + 1)) (hE.symm.le.trans (le_mul_of_one_le_left (by linarith) hB1)) (hgrow' k)
    (by
      have e : stepParam q₀ (k + 1) ^ 12 = stepParam q₀ k ^ 18 := by
        rw [show stepParam q₀ (k + 1) ^ 12 = (stepParam q₀ (k + 1) ^ 2) ^ 6 by ring, stepParam_sq hq₀, ← pow_mul]
      rw [← e]; exact hgrow' (k + 1))
  have hp0 (k : ℕ) : 0 ≤ (stepParam q₀ k)⁻¹ := by have := hq k; positivity
  have hp (k : ℕ) : (stepParam q₀ k)⁻¹ ^ 3 ≤ (1 / 2) ^ (k + 1) := by
    have a1 : (stepParam q₀ k)⁻¹ ^ 3 ≤ (stepParam q₀ k)⁻¹ :=
      pow_le_of_le_one (hp0 k) (inv_le_one_of_one_le₀ (hq k)) (by norm_num)
    have a2 : q₀⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
    calc _ ≤ _ := a1.trans (stepParam_inv_le hq₀ k)
      _ ≤ 1 / 2 * (1 / 2) ^ k := by gcongr
      _ = _ := by ring
  -- the residual in grade `n + 1`
  have hres (k : ℕ) : M (n + 1) (d - Φ (iterate Φ Ψ S d q₀ k).2) ≤ 105 * K ^ 8 * (B * E) * (1 / 2) ^ k := by
    have hK8 : 1 ≤ K ^ 8 := one_le_pow₀ hK1
    cases k with
    | zero =>
      have a1 := hM.mono (show n + 1 ≤ n + 10 by omega) (d - Φ 0)
      have a2 : E ≤ B * E := le_mul_of_one_le_left (by linarith) hB1
      have a3 : B * E ≤ K ^ 8 * (B * E) := le_mul_of_one_le_left (by linarith) hK8
      change M (n + 1) (d - Φ 0) ≤ _
      rw [pow_zero, mul_one]
      linarith
    | succ k => exact (hstep k).1.trans (by gcongr; exact hp k)
  have h3 : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)
  have hK9 : K ^ 2 ≤ K ^ 9 := pow_le_pow_right₀ hK1 (by norm_num)
  calc _ ≤ _ := (hstep k).2
    _ ≤ K * (105 * K ^ 8 * (B * E) * (1 / 2) ^ k) + 3 * K ^ 9 * (B * E) * (1 / 2) ^ k := by
        have a1 := hres k
        have a2 : (stepParam q₀ k)⁻¹ ^ 3 ≤ (1 / 2) ^ k := (hp k).trans h3
        have a3 := pow_nonneg (hp0 k) 3
        gcongr
    _ = _ := by ring

end Iterate

/-- A sequence with geometrically decaying increments that starts at `0` stays within twice the first bound, and its
distances decay geometrically. -/
private theorem seminorm_sub_le {X : Type*} [AddCommGroup X] [Module ℝ X] (p : Seminorm ℝ X) {v : ℕ → X} {A : ℝ}
    (h : ∀ k, p (v (k + 1) - v k) ≤ A * (1 / 2) ^ k) (k j : ℕ) : p (v (k + j) - v k) ≤ 2 * A * (1 / 2) ^ k := by
  have h' : p (v (k + j) - v k) ≤ 2 * A * (1 / 2) ^ k * (1 - (1 / 2) ^ j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have e : v (k + (j + 1)) - v k = (v (k + j + 1) - v (k + j)) + (v (k + j) - v k) := by
        rw [← add_assoc]; abel
      calc _ ≤ A * (1 / 2) ^ (k + j) + 2 * A * (1 / 2) ^ k * (1 - (1 / 2) ^ j) := by
            rw [e]; exact (map_add_le_add p _ _).trans (add_le_add (h _) ih)
        _ = _ := by ring
  have hA : 0 ≤ A := by simpa using (apply_nonneg p _).trans (h 0)
  exact h'.trans (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity)))

/-- **Convergence of the Nash–Moser iteration** (node N2). Let the constants `C`, the radius `r` and the size `η` be given.
There are a data radius `δ` and constants `B n` such that, for *every* tame problem with these constants, the equation
`Φ u = d` has a solution whenever `d - Φ 0` is at most `δ` in grade `1` and at most `1` in grade `24`. The solution is at
most `η` in grade `2`, and in every grade it is bounded linearly by the data ten grades higher. -/
theorem newton_convergence {C : ℕ → ℝ} {r η : ℝ} (hη : 0 < η) (hηr : η ≤ r) (hr1 : r ≤ 1) :
    ∃ δ > 0, ∃ B : ℕ → ℝ, ∀ {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
      {N : ℕ → Seminorm ℝ X} {M : ℕ → Seminorm ℝ Y} {Φ : X → Y} {D : X → X → Y} {Ψ : X → Y → X} {S : ℝ → X → X},
      IsGraded N → IsGradedComplete N → IsGraded M → IsTameProblem C r N M Φ D Ψ S →
      ∀ d : Y, M 1 (d - Φ 0) ≤ δ → M 24 (d - Φ 0) ≤ 1 →
        ∃ u, Φ u = d ∧ N 2 u ≤ η ∧ ∀ n, N n u ≤ B n * (1 + M (n + 10) (d - Φ 0)) := by
  by_cases hC : 1 ≤ C 25
  swap
  · exact ⟨1, one_pos, 0, fun _ _ _ H ↦ absurd (H.one_le 25) hC⟩
  have hr : 0 ≤ r := hη.le.trans hηr
  set q₀ := 3200 * C 25 ^ 9 / η with hq₀
  have hq4 : 4 ≤ q₀ := by
    have : 1 ≤ C 25 ^ 9 := one_le_pow₀ hC
    rw [hq₀, le_div_iff₀ hη]
    linarith [hηr.trans hr1]
  -- the constants, chosen before the spaces and the maps
  choose m B hm0 hm hms using fun n ↦ exists_growth_constants hq4 (9 * C (n + 25) ^ 3)
  refine ⟨q₀⁻¹ ^ 20, by positivity, fun n ↦ 2 * (108 * C (n + 25) ^ 9 * B n), ?_⟩
  intro X Y _ _ _ _ N M Φ D Ψ S hN hNc hM H d h1 h24
  have hlow := H.iterate_low hN hr1 hη hηr hq₀ h1 h24
  set v : ℕ → X := fun k ↦ (iterate Φ Ψ S d q₀ k).2 with hv
  have hinc (n k : ℕ) := H.iterate_tame hN hM hr hr1 hq4 (fun k ↦ (hlow k).1) n (H.mono (by omega)) (H.mono (by omega))
    (hm0 n) (hm n) (hms n) k
  have hdist (n : ℕ) := seminorm_sub_le (N n) (v := v) (hinc n)
  -- the limit
  obtain ⟨u, hu⟩ := hNc v fun n ε hε ↦ by
    set A := 108 * C (n + 25) ^ 9 * B n * (1 + M (n + 10) (d - Φ 0))
    have hlim : Tendsto (fun k : ℕ ↦ 2 * A * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul (2 * A)
    obtain ⟨k₀, hk₀⟩ := (hlim.eventually (gt_mem_nhds (half_pos hε))).exists
    refine ⟨k₀, fun j hj k hk ↦ ?_⟩
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hj
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hk
    calc N n (v (k₀ + a) - v (k₀ + b)) = N n ((v (k₀ + a) - v k₀) - (v (k₀ + b) - v k₀)) := by congr 1; abel
      _ ≤ N n (v (k₀ + a) - v k₀) + N n (v (k₀ + b) - v k₀) := map_sub_le_add _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add ((hdist n k₀ a).trans_lt hk₀) ((hdist n k₀ b).trans_lt hk₀)
      _ = ε := add_halves ε
  have hbound (n : ℕ) {A : ℝ} (hA : ∀ k, N n (v k) ≤ A) : N n u ≤ A := by
    have hlim : Tendsto (fun k ↦ A + N n (v k - u)) atTop (𝓝 (A + 0)) := (hu n).const_add A
    rw [add_zero] at hlim
    refine ge_of_tendsto' hlim fun k ↦ ?_
    calc N n u = N n (v k - (v k - u)) := by rw [sub_sub_cancel]
      _ ≤ N n (v k) + N n (v k - u) := map_sub_le_add _ _ _
      _ ≤ _ := by gcongr; exact hA k
  have h2 : N 2 u ≤ η := hbound 2 fun k ↦ (hlow k).2.trans
    (mul_le_of_le_one_right hη.le (sub_le_self _ (by positivity)))
  have hur : N 0 u ≤ r := (hN.mono (Nat.zero_le 2) u).trans (h2.trans hηr)
  refine ⟨u, ?_, h2, fun n ↦ hbound n fun k ↦ ?_⟩
  · -- the residual of the limit vanishes
    have hres : M 0 (d - Φ u) ≤ 0 := by
      have t1 : Tendsto (fun k ↦ (stepParam q₀ k)⁻¹ ^ 20) atTop (𝓝 0) := by
        refine squeeze_zero (fun k ↦ ?_) (fun k ↦ ?_)
          (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
        · have := four_le_stepParam hq4 k; positivity
        · have h4 := four_le_stepParam hq4 k
          have a1 : q₀⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
          calc _ ≤ (stepParam q₀ k)⁻¹ :=
                pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
            _ ≤ q₀⁻¹ * (1 / 2) ^ k := stepParam_inv_le hq4 k
            _ ≤ 1 * (1 / 2) ^ k := by gcongr
            _ = _ := one_mul _
      have t2 : Tendsto (fun k ↦ C 0 * (N 1 (v k - u) + (1 + N 1 u + N 1 (v k - u)) * N 0 (v k - u))) atTop
          (𝓝 (C 0 * (0 + (1 + N 1 u + 0) * 0))) :=
        ((hu 1).add (((hu 1).const_add _).mul (hu 0))).const_mul _
      have t3 := t1.add t2
      rw [mul_zero, add_zero, mul_zero, add_zero] at t3
      refine ge_of_tendsto' t3 fun k ↦ ?_
      have hk := (hlow k).1
      have a1 := H.first 0 u (v k - u) hur (by rw [add_sub_cancel]; exact hk.ball')
      rw [add_sub_cancel] at a1
      calc M 0 (d - Φ u) = M 0 ((d - Φ (v k)) + (Φ (v k) - Φ u)) := by rw [sub_add_sub_cancel]
        _ ≤ M 0 (d - Φ (v k)) + M 0 (Φ (v k) - Φ u) := map_add_le_add _ _ _
        _ ≤ _ := add_le_add ((hM.mono zero_le_one _).trans hk.residual) a1
    exact (sub_eq_zero.1 (hM.separated _ (hres.antisymm (apply_nonneg _ _)))).symm
  · have := hdist n 0 k
    rw [zero_add, pow_zero, mul_one, show v 0 = 0 from rfl, sub_zero] at this
    calc _ ≤ _ := this
      _ = _ := by ring

end GPFilament.NashMoser

end
