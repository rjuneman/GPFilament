/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.NashMoser.Iteration

/-!
# Uniqueness and differences of the solutions of a tame problem

Node N3 of `BLUEPRINT.md`. The exact inverse of the linearisation at one of two
points turns the second difference bound into an estimate of their distance.

## Main results

* `IsTameProblem.sub_le`: the tame estimate of `u - v` by `Φ u - Φ v`, for `u`, `v` small in grade `2`.
* `inverse_dependence`: existence, uniqueness and the difference estimate, with constants that are chosen before the spaces.
-/

@[expose] public section

namespace GPFilament.NashMoser

section

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {C : ℕ → ℝ} {r : ℝ} {N : ℕ → Seminorm ℝ X} {M : ℕ → Seminorm ℝ Y} {Φ : X → Y}
  {D : X → X → Y} {Ψ : X → Y → X} {S : ℝ → X → X}

/-- **The tame difference estimate.** On a small ball of grade `2` the map `Φ` is injective, and the distance of two points
is bounded by the distance of their images one grade higher. -/
theorem IsTameProblem.sub_le (H : IsTameProblem C r N M Φ D Ψ S) (hN : IsGraded N) (hr1 : r ≤ 1) {η K : ℝ}
    (hηr : η ≤ r) {n : ℕ} (hK : C (n + 1) ≤ K) (hηK : 60 * C 1 ^ 2 * η ≤ 1) {u v : X} (hu : N 2 u ≤ η) (hv : N 2 v ≤ η) :
    N n (u - v) ≤ 20 * K ^ 3 * (M (n + 1) (Φ u - Φ v) + (1 + N (n + 2) u + N (n + 2) v) * M 1 (Φ u - Φ v)) := by
  have hK1 : 1 ≤ K := (H.one_le _).trans hK
  have hK0 : 0 ≤ K := by linarith
  have hη0 : 0 ≤ η := (apply_nonneg _ _).trans hu
  have hη1 : η ≤ 1 := hηr.trans hr1
  have hC {j : ℕ} (hj : j ≤ n + 1) : C j ≤ K := (H.mono hj).trans hK
  have hL1 : 1 ≤ C 1 := H.one_le 1
  have hLK : C 1 ≤ K := hC (by omega)
  have hu0 : N 0 u ≤ r := (hN.mono (Nat.zero_le 2) u).trans (hu.trans hηr)
  have hv0 : N 0 v ≤ r := (hN.mono (Nat.zero_le 2) v).trans (hv.trans hηr)
  have huv : v + (u - v) = u := by abel
  set δ := u - v with hδ
  set e := Φ u - Φ v with he
  have hD : D v δ = e - (Φ (v + δ) - Φ v - D v δ) := by rw [huv, he, sub_sub_cancel]
  have hinv : Ψ v (D v δ) = δ := H.left_inv v δ hv0
  -- the low grades
  have δ2 : N 2 δ ≤ 2 * η := (map_sub_le_add _ _ _).trans (by linarith)
  have δ0' : N 0 δ ≤ N 2 δ := hN.mono (Nat.zero_le 2) δ
  have n0 : 0 ≤ N 0 δ := apply_nonneg _ _
  have n2 : 0 ≤ N 2 δ := apply_nonneg _ _
  have e1 : 0 ≤ M 1 e := apply_nonneg _ _
  have v1 : N 1 v ≤ 1 := (hN.mono (by norm_num) v).trans (hv.trans hη1)
  have hR1 : M 1 (Φ (v + δ) - Φ v - D v δ) ≤ 10 * C 1 * η * N 0 δ := by
    have h := H.second 1 v δ hv0 (by rwa [huv])
    have h1 : N 2 δ * N 0 δ + (1 + N 2 v + N 2 δ) * N 0 δ ^ 2 ≤ 10 * η * N 0 δ := by
      have a1 : (1 + N 2 v + N 2 δ) * N 0 δ ^ 2 ≤ 4 * (2 * η * N 0 δ) := by
        have : N 0 δ ^ 2 ≤ 2 * η * N 0 δ := by rw [sq]; gcongr; exact δ0'.trans δ2
        have : 1 + N 2 v + N 2 δ ≤ 4 := by linarith
        gcongr
      have a2 : N 2 δ * N 0 δ ≤ 2 * η * N 0 δ := by gcongr
      linarith
    calc _ ≤ _ := h
      _ ≤ C 1 * (10 * η * N 0 δ) := by
          gcongr
      _ = _ := by ring
  have hD1 : M 1 (D v δ) ≤ M 1 e + 10 * C 1 * η * N 0 δ := by
    conv_lhs => rw [hD]
    exact (map_sub_le_add _ _ _).trans (by gcongr)
  have hlow1 : N 0 δ ≤ 6 * C 1 * M 1 e := by
    have h := H.inv 0 v (D v δ) hv0
    rw [hinv] at h
    have a1 : N 0 δ ≤ C 1 * (3 * M 1 (D v δ)) := by
      have b1 : 0 ≤ M 1 (D v δ) := apply_nonneg _ _
      have b2 : (1 + N 1 v) * M 1 (D v δ) ≤ 2 * M 1 (D v δ) := by gcongr; linarith
      have b3 : 0 ≤ C 0 := zero_le_one.trans (H.one_le 0)
      calc _ ≤ _ := h
        _ ≤ C 1 * (M 1 (D v δ) + 2 * M 1 (D v δ)) := by
            have := H.mono (Nat.zero_le 1)
            rw [zero_add]
            gcongr
        _ = _ := by ring
    have a2 : C 1 * (3 * M 1 (D v δ)) ≤ 3 * C 1 * M 1 e + (60 * C 1 ^ 2 * η) * (N 0 δ / 2) := by
      calc _ ≤ C 1 * (3 * (M 1 e + 10 * C 1 * η * N 0 δ)) := by gcongr
        _ = _ := by ring
    have a3 : 60 * C 1 ^ 2 * η * (N 0 δ / 2) ≤ 1 * (N 0 δ / 2) := by gcongr
    linarith
  have hD1' : M 1 (D v δ) ≤ 2 * M 1 e := by
    have : 10 * C 1 * η * N 0 δ ≤ 60 * C 1 ^ 2 * η * M 1 e := by
      calc _ ≤ 10 * C 1 * η * (6 * C 1 * M 1 e) := by gcongr
        _ = _ := by ring
    have : 60 * C 1 ^ 2 * η * M 1 e ≤ 1 * M 1 e := by gcongr
    linarith
  have hlow : N 0 δ ≤ 6 * K * M 1 e := hlow1.trans (by gcongr)
  -- the grade `n`
  set P := 1 + N (n + 2) u + N (n + 2) v with hP
  have u2 : 0 ≤ N (n + 2) u := apply_nonneg _ _
  have v2 : 0 ≤ N (n + 2) v := apply_nonneg _ _
  have hP1 : 1 ≤ P := by linarith
  have hRn : M (n + 1) (Φ (v + δ) - Φ v - D v δ) ≤ 18 * K ^ 2 * (P * M 1 e) := by
    have h := H.second (n + 1) v δ hv0 (by rwa [huv])
    have a1 : N (n + 2) δ ≤ P - 1 := (map_sub_le_add _ _ _).trans (by linarith)
    have a2 : N 0 δ ^ 2 ≤ 2 * η * N 0 δ := by rw [sq]; gcongr; exact δ0'.trans δ2
    have a2' : 2 * η ≤ 1 := by
      have : 60 * 1 * η ≤ 60 * C 1 ^ 2 * η := by gcongr; exact one_le_pow₀ hL1
      linarith
    have a3 : N 0 δ ^ 2 ≤ N 0 δ := a2.trans (mul_le_of_le_one_left n0 a2')
    have a4 : 1 + N (n + 2) v + N (n + 2) δ ≤ 2 * P := by linarith
    have hC1 := hC le_rfl
    calc _ ≤ _ := h
      _ ≤ K * (P * N 0 δ + 2 * P * N 0 δ) := by
          have : 0 ≤ C (n + 1) := zero_le_one.trans (H.one_le _)
          have : N (n + 2) δ ≤ P := by linarith
          gcongr
      _ = 3 * K * P * N 0 δ := by ring
      _ ≤ 3 * K * P * (6 * K * M 1 e) := by gcongr
      _ = _ := by ring
  have h := H.inv n v (D v δ) hv0
  rw [hinv] at h
  have b1 : M (n + 1) (D v δ) ≤ M (n + 1) e + 18 * K ^ 2 * (P * M 1 e) := by
    conv_lhs => rw [hD]
    exact (map_sub_le_add _ _ _).trans (by gcongr)
  have b2 : 1 + N (n + 1) v ≤ P := by linarith [hN.mono (show n + 1 ≤ n + 2 by omega) v]
  have en : 0 ≤ M (n + 1) e := apply_nonneg _ _
  have hK3 : 1 ≤ K ^ 2 := one_le_pow₀ hK1
  have hCn := hC (show n ≤ n + 1 by omega)
  calc N n δ ≤ _ := h
    _ ≤ K * ((M (n + 1) e + 18 * K ^ 2 * (P * M 1 e)) + P * (2 * M 1 e)) := by
        have : 0 ≤ C n := zero_le_one.trans (H.one_le _)
        have : 0 ≤ M 1 (D v δ) := apply_nonneg _ _
        gcongr
    _ ≤ K * (20 * K ^ 2 * M (n + 1) e + 18 * K ^ 2 * (P * M 1 e) + 2 * K ^ 2 * (P * M 1 e)) := by
        have c1 : M (n + 1) e ≤ 20 * K ^ 2 * M (n + 1) e := le_mul_of_one_le_left en (by linarith)
        have c2 : P * (2 * M 1 e) ≤ 2 * K ^ 2 * (P * M 1 e) := by
          calc _ = 2 * 1 * (P * M 1 e) := by ring
            _ ≤ _ := by gcongr
        have : (M (n + 1) e + 18 * K ^ 2 * (P * M 1 e)) + P * (2 * M 1 e) ≤
            20 * K ^ 2 * M (n + 1) e + 18 * K ^ 2 * (P * M 1 e) + 2 * K ^ 2 * (P * M 1 e) := by linarith
        gcongr
    _ = _ := by ring

end

/-- **The inverse of a tame problem** (node N3). Given the constants `C` and the radius `r` there are `η`, `δ` and `B` such
that for every tame problem with these constants:

* two points of the ball `N 2 u ≤ η` with the same image are equal;
* `Φ u = d` has a solution in this ball when `d - Φ 0` is at most `δ` in grade `1` and at most `1` in grade `24`;
* solutions `u`, `v` in this ball for such data `d`, `e` satisfy the tame difference estimate, with a loss of one grade in
  `d - e` and of twelve grades in the coefficient. -/
theorem inverse_dependence {C : ℕ → ℝ} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ η > 0, ∃ δ > 0, ∃ B : ℕ → ℝ, ∀ {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
      {N : ℕ → Seminorm ℝ X} {M : ℕ → Seminorm ℝ Y} {Φ : X → Y} {D : X → X → Y} {Ψ : X → Y → X} {S : ℝ → X → X},
      IsGraded N → IsGradedComplete N → IsGraded M → IsTameProblem C r N M Φ D Ψ S →
      η ≤ r ∧ 60 * C 1 ^ 2 * η ≤ 1 ∧
      (∀ u v, N 2 u ≤ η → N 2 v ≤ η → Φ u = Φ v → u = v) ∧
      (∀ d, M 1 (d - Φ 0) ≤ δ → M 24 (d - Φ 0) ≤ 1 →
        ∃ u, Φ u = d ∧ N 2 u ≤ η ∧ ∀ n, N n u ≤ B n * (1 + M (n + 10) (d - Φ 0))) ∧
      ∀ n u v, N 2 u ≤ η → N 2 v ≤ η → M 1 (Φ u - Φ 0) ≤ δ → M 24 (Φ u - Φ 0) ≤ 1 →
        M 1 (Φ v - Φ 0) ≤ δ → M 24 (Φ v - Φ 0) ≤ 1 →
        N n (u - v) ≤ B n * (M (n + 1) (Φ u - Φ v)
          + (1 + M (n + 12) (Φ u - Φ 0) + M (n + 12) (Φ v - Φ 0)) * M 1 (Φ u - Φ v)) := by
  by_cases hC : 1 ≤ C 1
  swap
  · exact ⟨1, one_pos, 1, one_pos, 0, fun _ _ _ H ↦ absurd (H.one_le 1) hC⟩
  set η := min r (60 * C 1 ^ 2)⁻¹ with hη
  have hη0 : 0 < η := lt_min hr (by positivity)
  have hηr : η ≤ r := min_le_left _ _
  have hηC : 60 * C 1 ^ 2 * η ≤ 1 := by
    calc _ ≤ 60 * C 1 ^ 2 * (60 * C 1 ^ 2)⁻¹ := by gcongr; exact min_le_right _ _
      _ = 1 := mul_inv_cancel₀ (by positivity)
  obtain ⟨δ, hδ, B, hB⟩ := newton_convergence hη0 hηr hr1
  refine ⟨η, hη0, δ, hδ, fun n ↦ max (B n) (20 * C (n + 1) ^ 3 * (1 + 2 * |B (n + 2)|)), ?_⟩
  intro X Y _ _ _ _ N M Φ D Ψ S hN hNc hM H
  have hinj (u v : X) (hu : N 2 u ≤ η) (hv : N 2 v ≤ η) (huv : Φ u = Φ v) : u = v := by
    have h := H.sub_le hN hr1 hηr (n := 0) le_rfl hηC hu hv
    simp only [huv, sub_self, map_zero, mul_zero, add_zero] at h
    exact sub_eq_zero.1 (hN.separated _ (h.antisymm (apply_nonneg _ _)))
  refine ⟨hηr, hηC, hinj, fun d h1 h24 ↦ ?_, fun n u v hu hv hu1 hu24 hv1 hv24 ↦ ?_⟩
  · obtain ⟨u, hu, hu2, hun⟩ := hB hN hNc hM H d h1 h24
    refine ⟨u, hu, hu2, fun n ↦ (hun n).trans ?_⟩
    have : 0 ≤ M (n + 10) (d - Φ 0) := apply_nonneg _ _
    gcongr
    exact le_max_left _ _
  · -- by uniqueness the tame bound of the constructed solution holds for every solution in the ball
    have hbound (z : X) (hz : N 2 z ≤ η) (hz1 : M 1 (Φ z - Φ 0) ≤ δ) (hz24 : M 24 (Φ z - Φ 0) ≤ 1) :
        N (n + 2) z ≤ |B (n + 2)| * (1 + M (n + 12) (Φ z - Φ 0)) := by
      obtain ⟨z', hz', hz2, hzn⟩ := hB hN hNc hM H (Φ z) hz1 hz24
      obtain rfl := hinj z' z hz2 hz hz'
      have : 0 ≤ M (n + 12) (Φ z' - Φ 0) := apply_nonneg _ _
      exact (hzn (n + 2)).trans (by gcongr; exact le_abs_self _)
    have h := H.sub_le hN hr1 hηr (n := n) le_rfl hηC hu hv
    have hu' := hbound u hu hu1 hu24
    have hv' := hbound v hv hv1 hv24
    set b := |B (n + 2)|
    set s := M (n + 12) (Φ u - Φ 0)
    set s' := M (n + 12) (Φ v - Φ 0)
    have hb : 0 ≤ b := abs_nonneg _
    have hs : 0 ≤ s := apply_nonneg _ _
    have hs' : 0 ≤ s' := apply_nonneg _ _
    have e1 : 0 ≤ M 1 (Φ u - Φ v) := apply_nonneg _ _
    have en : 0 ≤ M (n + 1) (Φ u - Φ v) := apply_nonneg _ _
    have hP : 1 + N (n + 2) u + N (n + 2) v ≤ (1 + 2 * b) * (1 + s + s') := by nlinarith [mul_nonneg hb hs, mul_nonneg hb hs']
    have hC1 : 0 ≤ C (n + 1) := zero_le_one.trans (H.one_le _)
    calc _ ≤ _ := h
      _ ≤ 20 * C (n + 1) ^ 3 * ((1 + 2 * b) * M (n + 1) (Φ u - Φ v)
            + (1 + 2 * b) * (1 + s + s') * M 1 (Φ u - Φ v)) := by
          have : M (n + 1) (Φ u - Φ v) ≤ (1 + 2 * b) * M (n + 1) (Φ u - Φ v) :=
            le_mul_of_one_le_left en (by linarith)
          gcongr
      _ = 20 * C (n + 1) ^ 3 * (1 + 2 * b) * (M (n + 1) (Φ u - Φ v) + (1 + s + s') * M 1 (Φ u - Φ v)) := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

end GPFilament.NashMoser
