/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.NashMoser.Defs

/-!
# One step of the Nash–Moser iteration

Node N1 of `BLUEPRINT.md`. The step starts from `v = S_θ u` and gives `u' = v + Ψ(v)(d - Φ(v))` and `v' = S_θ' u'` with
`θ = q ^ 2` and `θ' = q ^ 3`. So `θ' = θ ^ (3/2)`, all exponents of `q` are integers, and `p = q⁻¹`.

## Main results

* `IsTameProblem.step_low`: the invariants of the low grades pass from one step to the next.
* `IsTameProblem.step_growth`: the growth of an arbitrary grade.
* `IsTameProblem.step_tame`: the residual and the increment in an arbitrary grade, with a fixed loss.
-/

@[expose] public section

namespace GPFilament.NashMoser

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {C : ℕ → ℝ} {r : ℝ} {N : ℕ → Seminorm ℝ X} {M : ℕ → Seminorm ℝ Y} {Φ : X → Y}
  {D : X → X → Y} {Ψ : X → Y → X} {S : ℝ → X → X}

private theorem pow_cancel {q p : ℝ} (h : q * p = 1) (a b : ℕ) : q ^ a * p ^ (a + b) = p ^ b := by
  rw [pow_add, ← mul_assoc, ← mul_pow, h, one_pow, one_mul]

/-- The residual at `v`, in terms of the residual at `0`. -/
theorem IsTameProblem.residual_le (H : IsTameProblem C r N M Φ D Ψ S) (hr : 0 ≤ r) (hr1 : r ≤ 1) {v : X}
    (hv : N 0 v ≤ r) (d : Y) (n : ℕ) :
    M n (d - Φ v) ≤ M n (d - Φ 0) + 2 * C n * (1 + N (n + 1) v) := by
  have h := H.first n 0 v (by simpa using hr) (by simpa using hv)
  rw [zero_add, map_zero, add_zero] at h
  have h1 : M n (d - Φ v) ≤ M n (d - Φ 0) + M n (Φ v - Φ 0) := by
    rw [show d - Φ v = (d - Φ 0) - (Φ v - Φ 0) by abel]; exact map_sub_le_add (M n) _ _
  have hC := H.one_le n
  have hN : 0 ≤ N (n + 1) v := apply_nonneg _ _
  have h2 : (1 + N (n + 1) v) * N 0 v ≤ (1 + N (n + 1) v) * 1 := by gcongr; exact hv.trans hr1
  have h3 : C n * (N (n + 1) v + (1 + N (n + 1) v) * N 0 v) ≤ C n * (2 * (1 + N (n + 1) v)) := by
    gcongr; linarith
  linarith

/-- The norms of a smoothed point: `j` more grades cost `θ ^ j`. -/
theorem IsTameProblem.smooth_le (H : IsTameProblem C r N M Φ D Ψ S) {K θ : ℝ} {a j : ℕ} (hθ : 1 ≤ θ) (hj : j ≤ 23)
    (hK : C (a + j) ≤ K) (u : X) : N (a + j) (S θ u) ≤ K * (θ ^ j * N a u) := by
  have h := H.smooth θ a (a + j) u hθ (by omega) (by omega)
  rw [Nat.add_sub_cancel_left] at h
  exact h.trans (by gcongr)

/-- The error of smoothing: `j` grades gain `θ ^ (-j)`, written with `s = θ⁻¹`. -/
theorem IsTameProblem.approx_le (H : IsTameProblem C r N M Φ D Ψ S) {K θ s : ℝ} {a j : ℕ} (hθ : 1 ≤ θ)
    (hs : θ * s = 1) (hj : j ≤ 23) (hK : C (a + j) ≤ K) (u : X) :
    N a (S θ u - u) ≤ K * (s ^ j * N (a + j) u) := by
  have h := H.approx θ a (a + j) u hθ (by omega) (by omega)
  rw [Nat.add_sub_cancel_left] at h
  have hs0 : 0 < s := pos_of_mul_pos_right (hs ▸ one_pos) (by linarith)
  calc N a (S θ u - u) = s ^ j * (θ ^ j * N a (S θ u - u)) := by
        rw [← mul_assoc, ← mul_pow, mul_comm s, hs, one_pow, one_mul]
    _ ≤ s ^ j * (C (a + j) * N (a + j) u) := by gcongr
    _ ≤ s ^ j * (K * N (a + j) u) := by gcongr
    _ = _ := by ring

/-- What one step assumes about the low grades: `v = S_θ u` with `θ = q ^ 2`, both points lie in the ball, the residual
is at most `θ ^ (-10)` and the high grade `23` is at most `θ ^ 6`. -/
structure LowBounds (r : ℝ) (N : ℕ → Seminorm ℝ X) (M : ℕ → Seminorm ℝ Y) (Φ : X → Y) (S : ℝ → X → X) (d : Y)
    (q : ℝ) (u v : X) : Prop where
  eq : v = S (q ^ 2) u
  ball : N 0 u ≤ r
  ball' : N 0 v ≤ r
  residual : M 1 (d - Φ v) ≤ q⁻¹ ^ 20
  high : 1 + N 23 u ≤ q ^ 12

/-- The increment of a step in the lowest grade. -/
theorem IsTameProblem.increment_low (H : IsTameProblem C r N M Φ D Ψ S) (hr1 : r ≤ 1) {d : Y} {q K : ℝ} {u v : X}
    (hq : 1 ≤ q) (hK : C 25 ≤ K) (h : LowBounds r N M Φ S d q u v) :
    N 0 (Ψ v (d - Φ v)) ≤ 3 * K ^ 2 * q⁻¹ ^ 18 := by
  have hq0 : 0 < q := by linarith
  have hqp : q * q⁻¹ = 1 := mul_inv_cancel₀ hq0.ne'
  have hK1 : 1 ≤ K := (H.one_le 25).trans hK
  have hp0 : 0 ≤ q⁻¹ := by positivity
  have hp1 : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq
  have hv : N 1 v ≤ K * q ^ 2 := by
    have := H.smooth_le (a := 0) (j := 1) (one_le_pow₀ hq) (by norm_num) ((H.mono (by norm_num)).trans hK) u
      (θ := q ^ 2)
    rw [← h.eq, zero_add, pow_one] at this
    refine this.trans ?_
    have h0 : q ^ 2 * N 0 u ≤ q ^ 2 * 1 := by gcongr; exact h.ball.trans hr1
    calc K * (q ^ 2 * N 0 u) ≤ K * (q ^ 2 * 1) := by gcongr
      _ = K * q ^ 2 := by ring
  calc N 0 (Ψ v (d - Φ v)) ≤ C 0 * (M (0 + 1) (d - Φ v) + (1 + N (0 + 1) v) * M 1 (d - Φ v)) := H.inv 0 v _ h.ball'
    _ ≤ K * (q⁻¹ ^ 20 + (1 + K * q ^ 2) * q⁻¹ ^ 20) := by
        rw [zero_add]
        have := (H.mono (Nat.zero_le 25)).trans hK
        have := h.residual
        have : 0 ≤ C 0 := zero_le_one.trans (H.one_le 0)
        gcongr
    _ = 2 * K * q⁻¹ ^ 20 + K ^ 2 * (q ^ 2 * q⁻¹ ^ (2 + 18)) := by ring
    _ = 2 * K * q⁻¹ ^ 20 + K ^ 2 * q⁻¹ ^ 18 := by rw [pow_cancel hqp]
    _ ≤ 2 * K ^ 2 * q⁻¹ ^ 18 + K ^ 2 * q⁻¹ ^ 18 := by
        have h1 : q⁻¹ ^ 20 ≤ q⁻¹ ^ 18 := pow_le_pow_of_le_one hp0 hp1 (by norm_num)
        have h2 : K ≤ K ^ 2 := by nlinarith
        gcongr
    _ = _ := by ring

/-- The increment of a step in an arbitrary grade, in terms of the point `v` two grades higher. -/
theorem IsTameProblem.increment_high (H : IsTameProblem C r N M Φ D Ψ S) (hN : IsGraded N) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    {d : Y} {q K : ℝ} {u v : X} {n : ℕ} (hq : 1 ≤ q) (hK : C (n + 1) ≤ K) (h : LowBounds r N M Φ S d q u v) :
    N n (Ψ v (d - Φ v)) ≤ K * M (n + 1) (d - Φ 0) + 3 * K ^ 2 * (1 + N (n + 2) v) := by
  have hK1 : 1 ≤ K := (H.one_le _).trans hK
  have hp1 : q⁻¹ ^ 20 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hq)
  have h1 := H.residual_le hr hr1 h.ball' d (n + 1)
  have h2 := hN.mono (show n + 1 ≤ n + 2 by omega) v
  have hN2 : 0 ≤ N (n + 2) v := apply_nonneg _ _
  have hN1 : 0 ≤ N (n + 1) v := apply_nonneg _ _
  have hM : 0 ≤ M (n + 1) (d - Φ v) := apply_nonneg _ _
  have h3 : M (n + 1) (d - Φ v) ≤ M (n + 1) (d - Φ 0) + 2 * K * (1 + N (n + 2) v) :=
    h1.trans (by gcongr)
  have h4 : C n ≤ K := (H.mono (Nat.le_succ n)).trans hK
  calc N n (Ψ v (d - Φ v)) ≤ C n * (M (n + 1) (d - Φ v) + (1 + N (n + 1) v) * M 1 (d - Φ v)) := H.inv n v _ h.ball'
    _ ≤ K * ((M (n + 1) (d - Φ 0) + 2 * K * (1 + N (n + 2) v)) + (1 + N (n + 2) v) * 1) := by
        have := h.residual.trans hp1
        have : 0 ≤ C n := zero_le_one.trans (H.one_le n)
        gcongr
    _ = K * M (n + 1) (d - Φ 0) + (2 * K ^ 2 + K) * (1 + N (n + 2) v) := by ring
    _ ≤ K * M (n + 1) (d - Φ 0) + 3 * K ^ 2 * (1 + N (n + 2) v) := by
        gcongr; nlinarith

/-- **The growth of an arbitrary grade in one step.** -/
theorem IsTameProblem.step_growth (H : IsTameProblem C r N M Φ D Ψ S) (hN : IsGraded N) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    {d : Y} {q K B : ℝ} {u v : X} {n : ℕ} (hq : 1 ≤ q) (hK : C (n + 2) ≤ K) (h : LowBounds r N M Φ S d q u v)
    (hB : 1 + M (n + 1) (d - Φ 0) ≤ B) (hu : 1 + N n u ≤ B) :
    1 + N n (v + Ψ v (d - Φ v)) ≤ 9 * K ^ 3 * (q ^ 4 * B) := by
  have hK1 : 1 ≤ K := (H.one_le _).trans hK
  have hq2 : 1 ≤ q ^ 2 := one_le_pow₀ hq
  have hM0 : 0 ≤ M (n + 1) (d - Φ 0) := apply_nonneg _ _
  have hu0 : 0 ≤ N n u := apply_nonneg _ _
  have hB1 : 1 ≤ B := by linarith
  have h0 : N n v ≤ K * B := by
    have := H.smooth_le (a := n) (j := 0) hq2 (by norm_num) ((H.mono (by omega)).trans hK) u
    rw [← h.eq, add_zero, pow_zero, one_mul] at this
    exact this.trans (by gcongr; linarith)
  have h2 : N (n + 2) v ≤ K * (q ^ 4 * B) := by
    have := H.smooth_le (a := n) (j := 2) hq2 (by norm_num) hK u
    rw [← h.eq, ← pow_mul] at this
    exact this.trans (by gcongr; linarith)
  have h1 := H.increment_high hN hr hr1 (n := n) hq ((H.mono (by omega)).trans hK) h
  have hq4 : 1 ≤ q ^ 4 := one_le_pow₀ hq
  have hK2 : K ≤ K ^ 3 := by nlinarith [mul_nonneg (sub_nonneg.2 hK1) (sub_nonneg.2 hK1), sq_nonneg K]
  have hK3 : K ^ 2 ≤ K ^ 3 := by nlinarith [sq_nonneg K]
  have hK4 : 1 ≤ K ^ 3 := one_le_pow₀ hK1
  have hqB : B ≤ q ^ 4 * B := le_mul_of_one_le_left (by linarith) hq4
  have hqB1 : 1 ≤ q ^ 4 * B := hB1.trans hqB
  have e1 : 1 ≤ K ^ 3 * (q ^ 4 * B) := one_le_mul_of_one_le_of_one_le hK4 hqB1
  have e2 : K * B ≤ K ^ 3 * (q ^ 4 * B) := by gcongr
  have e3 : K * M (n + 1) (d - Φ 0) ≤ K ^ 3 * (q ^ 4 * B) := by gcongr; linarith
  have e4 : 3 * K ^ 2 * (1 + N (n + 2) v) ≤ 3 * K ^ 3 * (q ^ 4 * B) + 3 * K ^ 3 * (q ^ 4 * B) := by
    have : 3 * K ^ 2 * (1 + N (n + 2) v) ≤ 3 * K ^ 2 * (1 + K * (q ^ 4 * B)) := by gcongr
    have h5 : 3 * K ^ 2 * 1 ≤ 3 * K ^ 3 * (q ^ 4 * B) := by gcongr
    calc _ ≤ _ := this
      _ = 3 * K ^ 2 * 1 + 3 * K ^ 3 * (q ^ 4 * B) := by ring
      _ ≤ _ := by gcongr
  have e5 := map_add_le_add (N n) v (Ψ v (d - Φ v))
  linarith

/-- The increment of a step in grade `2`, interpolated between the grades `0` and `23`. -/
theorem IsTameProblem.increment_mid (H : IsTameProblem C r N M Φ D Ψ S) (hN : IsGraded N) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    {d : Y} {q K : ℝ} {u v : X} (hq : 1 ≤ q) (hK : C 25 ≤ K) (h : LowBounds r N M Φ S d q u v)
    (hd : M 24 (d - Φ 0) ≤ 1) : N 2 (Ψ v (d - Φ v)) ≤ 10 * K ^ 4 * q⁻¹ ^ 14 := by
  have hq0 : 0 < q := by linarith
  have hqp : q * q⁻¹ = 1 := mul_inv_cancel₀ hq0.ne'
  have hK1 : 1 ≤ K := (H.one_le 25).trans hK
  have hq2 : 1 ≤ q ^ 2 := one_le_pow₀ hq
  have hp0 : 0 ≤ q⁻¹ := by positivity
  have hp1 : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq
  set w := Ψ v (d - Φ v) with hw
  have h0 : N 0 w ≤ 3 * K ^ 2 * q⁻¹ ^ 18 := H.increment_low hr1 hq hK h
  have hu : N 23 u ≤ q ^ 12 := by linarith [h.high]
  have hv : N 25 v ≤ K * (q ^ 4 * q ^ 12) := by
    have := H.smooth_le (a := 23) (j := 2) hq2 (by norm_num) hK u
    rw [← h.eq, ← pow_mul] at this
    exact this.trans (by gcongr)
  have hq16 : 1 ≤ q ^ 4 * q ^ 12 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hq) (one_le_pow₀ hq)
  have h23 : N 23 w ≤ 7 * K ^ 3 * (q ^ 4 * q ^ 12) := by
    have h1 := H.increment_high hN hr hr1 (n := 23) hq ((H.mono (by norm_num)).trans hK) h
    have e1 : K * M (23 + 1) (d - Φ 0) ≤ K ^ 3 * (q ^ 4 * q ^ 12) := by
      have : K ≤ K ^ 3 := le_self_pow₀ hK1 (by norm_num)
      gcongr; exact hd.trans hq16
    have e2 : 3 * K ^ 2 * 1 ≤ 3 * K ^ 3 * (q ^ 4 * q ^ 12) := by gcongr; norm_num
    calc N 23 w ≤ _ := h1
      _ ≤ K ^ 3 * (q ^ 4 * q ^ 12) + 3 * K ^ 2 * (1 + K * (q ^ 4 * q ^ 12)) := by gcongr
      _ = K ^ 3 * (q ^ 4 * q ^ 12) + (3 * K ^ 2 * 1 + 3 * K ^ 3 * (q ^ 4 * q ^ 12)) := by ring
      _ ≤ K ^ 3 * (q ^ 4 * q ^ 12) + (3 * K ^ 3 * (q ^ 4 * q ^ 12) + 3 * K ^ 3 * (q ^ 4 * q ^ 12)) := by gcongr
      _ = _ := by ring
  have hS : N 2 (S (q ^ 2) w) ≤ 3 * K ^ 3 * q⁻¹ ^ 14 := by
    have := H.smooth_le (a := 0) (j := 2) hq2 (by norm_num) ((H.mono (by norm_num)).trans hK) w
    rw [zero_add, ← pow_mul] at this
    calc _ ≤ _ := this
      _ ≤ K * (q ^ (2 * 2) * (3 * K ^ 2 * q⁻¹ ^ 18)) := by gcongr
      _ = 3 * K ^ 3 * (q ^ 4 * q⁻¹ ^ (4 + 14)) := by ring
      _ = _ := by rw [pow_cancel hqp]
  have hA : N 2 (S (q ^ 2) w - w) ≤ 7 * K ^ 4 * q⁻¹ ^ 14 := by
    have := H.approx_le (a := 2) (j := 21) (s := q⁻¹ ^ 2) hq2 (by rw [← mul_pow, hqp, one_pow]) (by norm_num)
      ((H.mono (by norm_num)).trans hK) w
    calc _ ≤ _ := this
      _ ≤ K * ((q⁻¹ ^ 2) ^ 21 * (7 * K ^ 3 * (q ^ 4 * q ^ 12))) := by gcongr
      _ = 7 * K ^ 4 * (q ^ 16 * q⁻¹ ^ (16 + 26)) := by ring
      _ = 7 * K ^ 4 * q⁻¹ ^ 26 := by rw [pow_cancel hqp]
      _ ≤ _ := by gcongr ?_ * ?_; exact pow_le_pow_of_le_one hp0 hp1 (by norm_num)
  have hs : N 2 w ≤ N 2 (S (q ^ 2) w) + N 2 (S (q ^ 2) w - w) := by
    have := map_sub_le_add (N 2) (S (q ^ 2) w) (S (q ^ 2) w - w)
    rwa [sub_sub_cancel] at this
  have hK3 : K ^ 3 ≤ K ^ 4 := pow_le_pow_right₀ hK1 (by norm_num)
  calc N 2 w ≤ 3 * K ^ 3 * q⁻¹ ^ 14 + 7 * K ^ 4 * q⁻¹ ^ 14 := hs.trans (add_le_add hS hA)
    _ ≤ 3 * K ^ 4 * q⁻¹ ^ 14 + 7 * K ^ 4 * q⁻¹ ^ 14 := by gcongr
    _ = _ := by ring

/-- The two parts of the new residual in grade `n`: the quadratic error of the step from `v` to `u' = v + w`, and the
error of replacing `u'` by a point `v'`. -/
theorem IsTameProblem.residual_split (H : IsTameProblem C r N M Φ D Ψ S) {d : Y} {v v' : X} (n : ℕ)
    (hv : N 0 v ≤ r) (hu' : N 0 (v + Ψ v (d - Φ v)) ≤ r) (hv' : N 0 v' ≤ r) :
    M n (d - Φ v') ≤
      C n * (N (n + 1) (Ψ v (d - Φ v)) * N 0 (Ψ v (d - Φ v))
        + (1 + N (n + 1) v + N (n + 1) (Ψ v (d - Φ v))) * N 0 (Ψ v (d - Φ v)) ^ 2)
      + C n * (N (n + 1) (v' - (v + Ψ v (d - Φ v)))
        + (1 + N (n + 1) (v + Ψ v (d - Φ v)) + N (n + 1) (v' - (v + Ψ v (d - Φ v))))
          * N 0 (v' - (v + Ψ v (d - Φ v)))) := by
  set w := Ψ v (d - Φ v) with hw
  have h1 := H.second n v w hv hu'
  have h2 := H.first n (v + w) (v' - (v + w)) hu' (by rwa [add_sub_cancel])
  rw [add_sub_cancel] at h2
  rw [hw, H.right_inv v _ hv, ← hw] at h1
  have e : d - Φ v' = -(Φ (v + w) - Φ v - (d - Φ v)) - (Φ v' - Φ (v + w)) := by abel
  calc M n (d - Φ v') ≤ M n (Φ (v + w) - Φ v - (d - Φ v)) + M n (Φ v' - Φ (v + w)) := by
        rw [e]; exact (map_sub_le_add _ _ _).trans (by rw [map_neg_eq_map])
    _ ≤ _ := add_le_add h1 h2

/-- **The low grades in one step** (node N1). If `θ = q ^ 2` is large and there is room in the ball, the invariants pass to
`u' = v + Ψ(v)(d - Φ(v))` and `v' = S_θ' u'`, where `θ' = q' ^ 2 = q ^ 3`. -/
theorem IsTameProblem.step_low (H : IsTameProblem C r N M Φ D Ψ S) (hN : IsGraded N) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    {d : Y} {q q' K : ℝ} {u v : X} (hK : C 25 ≤ K) (hq : 200 * K ^ 9 ≤ q ^ 2) (hq1 : 1 ≤ q)
    (hq' : q' ^ 2 = q ^ 3) (h : LowBounds r N M Φ S d q u v) (hd : M 24 (d - Φ 0) ≤ 1)
    (hroom : N 0 v + 4 * K ^ 2 * q⁻¹ ^ 18 ≤ r) :
    LowBounds r N M Φ S d q' (v + Ψ v (d - Φ v)) (S (q' ^ 2) (v + Ψ v (d - Φ v))) ∧
      N 2 (S (q' ^ 2) (v + Ψ v (d - Φ v))) ≤ N 2 v + 11 * K ^ 4 * q⁻¹ ^ 14 := by
  have hq0 : 0 < q := by linarith
  have hqp : q * q⁻¹ = 1 := mul_inv_cancel₀ hq0.ne'
  have hK1 : 1 ≤ K := (H.one_le 25).trans hK
  have hp0 : 0 ≤ q⁻¹ := by positivity
  have hp1 : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq1
  have hq3 : 1 ≤ q ^ 3 := one_le_pow₀ hq1
  have hs : q ^ 3 * q⁻¹ ^ 3 = 1 := by rw [← mul_pow, hqp, one_pow]
  have hp' : q'⁻¹ ^ 20 = q⁻¹ ^ 30 := by
    rw [inv_pow, inv_pow, show q' ^ 20 = (q' ^ 2) ^ 10 by ring, hq', ← pow_mul]
  have hq12 : q' ^ 12 = q ^ 18 := by rw [show q' ^ 12 = (q' ^ 2) ^ 6 by ring, hq', ← pow_mul]
  have w0 := H.increment_low hr1 hq1 hK h
  have w2 := H.increment_mid hN hr hr1 hq1 hK h hd
  have hK9 : K ^ 3 ≤ K ^ 9 := pow_le_pow_right₀ hK1 (by norm_num)
  have hK9' : 1 ≤ K ^ 9 := one_le_pow₀ hK1
  -- the high grade
  have hhigh : 1 + N 23 (v + Ψ v (d - Φ v)) ≤ q ^ 18 := by
    have hq12' : q ^ 2 ≤ q ^ 12 := pow_le_pow_right₀ hq1 (by norm_num)
    have := H.step_growth hN hr hr1 (n := 23) (B := q ^ 12) hq1 hK h (by norm_num; linarith) h.high
    calc _ ≤ _ := this
      _ = 9 * K ^ 3 * q ^ 16 := by ring
      _ ≤ q ^ 2 * q ^ 16 := by gcongr; linarith
      _ = _ := by ring
  set w := Ψ v (d - Φ v) with hw
  set v' := S (q' ^ 2) (v + w) with hv'
  have hu23 : N 23 (v + w) ≤ q ^ 18 := by linarith
  -- the smoothing errors
  have d0 : N 0 (v' - (v + w)) ≤ K * q⁻¹ ^ 51 := by
    have := H.approx_le (a := 0) (j := 23) hq3 hs le_rfl ((H.mono (by norm_num)).trans hK) (v + w)
    rw [hv', hq']
    calc _ ≤ _ := this
      _ ≤ K * ((q⁻¹ ^ 3) ^ 23 * q ^ 18) := by rw [zero_add]; gcongr
      _ = K * (q ^ 18 * q⁻¹ ^ (18 + 51)) := by ring
      _ = _ := by rw [pow_cancel hqp]
  have d2 : N 2 (v' - (v + w)) ≤ K * q⁻¹ ^ 45 := by
    have := H.approx_le (a := 2) (j := 21) hq3 hs (by norm_num) ((H.mono (by norm_num)).trans hK) (v + w)
    rw [hv', hq']
    calc _ ≤ _ := this
      _ ≤ K * ((q⁻¹ ^ 3) ^ 21 * q ^ 18) := by gcongr
      _ = K * (q ^ 18 * q⁻¹ ^ (18 + 45)) := by ring
      _ = _ := by rw [pow_cancel hqp]
  have hp51 : q⁻¹ ^ 51 ≤ q⁻¹ ^ 18 := pow_le_pow_of_le_one hp0 hp1 (by norm_num)
  have hKK : K ≤ K ^ 2 := le_self_pow₀ hK1 (by norm_num)
  have hpp : 0 ≤ K ^ 2 * q⁻¹ ^ 18 := by positivity
  have hu0 : N 0 (v + w) ≤ N 0 v + 3 * K ^ 2 * q⁻¹ ^ 18 := (map_add_le_add _ _ _).trans (by gcongr)
  have hv0 : N 0 v' ≤ N 0 v + 4 * K ^ 2 * q⁻¹ ^ 18 := by
    have e : v' = (v + w) + (v' - (v + w)) := by abel
    have h1 : K * q⁻¹ ^ 51 ≤ K ^ 2 * q⁻¹ ^ 18 := by gcongr
    calc N 0 v' ≤ N 0 (v + w) + N 0 (v' - (v + w)) := by conv_lhs => rw [e]
                                                         exact map_add_le_add _ _ _
      _ ≤ (N 0 v + 3 * K ^ 2 * q⁻¹ ^ 18) + K ^ 2 * q⁻¹ ^ 18 := by linarith
      _ = _ := by ring
  have hub : N 0 (v + w) ≤ r := by linarith
  have hv2' : N 2 v' ≤ N 2 v + 11 * K ^ 4 * q⁻¹ ^ 14 := by
    have e : v' = (v + w) + (v' - (v + w)) := by abel
    have b1 : K * q⁻¹ ^ 45 ≤ K ^ 4 * q⁻¹ ^ 14 := by
      have : K ≤ K ^ 4 := le_self_pow₀ hK1 (by norm_num)
      have : q⁻¹ ^ 45 ≤ q⁻¹ ^ 14 := pow_le_pow_of_le_one hp0 hp1 (by norm_num)
      gcongr
    have b2 := map_add_le_add (N 2) (v + w) (v' - (v + w))
    rw [← e] at b2
    have b3 := map_add_le_add (N 2) v w
    linarith
  refine ⟨⟨rfl, hub, hv0.trans hroom, ?_, by rw [hq12]; exact hhigh⟩, hv2'⟩
  -- the residual
  have hv2 : N 2 v ≤ K * q ^ 4 := by
    have := H.smooth_le (a := 0) (j := 2) (one_le_pow₀ hq1 : 1 ≤ q ^ 2) (by norm_num)
      ((H.mono (by norm_num)).trans hK) u
    rw [← h.eq, zero_add, ← pow_mul] at this
    calc _ ≤ _ := this
      _ ≤ K * (q ^ (2 * 2) * 1) := by gcongr; exact h.ball.trans hr1
      _ = _ := by ring
  have hsplit := H.residual_split (d := d) (v := v) (v' := v') 1 h.ball' hub (hv0.trans hroom)
  rw [← hw] at hsplit
  have hC1 : C 1 ≤ K := (H.mono (by norm_num)).trans hK
  have hC0 : 0 ≤ C 1 := zero_le_one.trans (H.one_le 1)
  have hq4 : 1 ≤ q ^ 4 := one_le_pow₀ hq1
  have hK4 : K ≤ K ^ 4 := le_self_pow₀ hK1 (by norm_num)
  have hK4' : 1 ≤ K ^ 4 := one_le_pow₀ hK1
  have a1 : 1 + N 2 v + N 2 w ≤ 12 * K ^ 4 * q ^ 4 := by
    have b1 : 1 ≤ K ^ 4 * q ^ 4 := one_le_mul_of_one_le_of_one_le hK4' hq4
    have b2 : K * q ^ 4 ≤ K ^ 4 * q ^ 4 := by gcongr
    have b3 : 10 * K ^ 4 * q⁻¹ ^ 14 ≤ 10 * K ^ 4 * q ^ 4 := by
      gcongr; exact (pow_le_one₀ hp0 hp1).trans hq4
    linarith
  have a2 : 1 + N 2 (v + w) + N 2 (v' - (v + w)) ≤ 2 * K * q ^ 18 := by
    have b1 := hN.mono (show 2 ≤ 23 by norm_num) (v + w)
    have b2 : K * q⁻¹ ^ 45 ≤ K * q ^ 18 := by gcongr; exact (pow_le_one₀ hp0 hp1).trans (one_le_pow₀ hq1)
    have b3 : q ^ 18 ≤ K * q ^ 18 := le_mul_of_one_le_left (by positivity) hK1
    linarith
  have n0 : 0 ≤ N 0 w := apply_nonneg _ _
  have n2 : 0 ≤ N 2 w := apply_nonneg _ _
  have r1 : N 2 w * N 0 w + (1 + N 2 v + N 2 w) * N 0 w ^ 2 ≤ 138 * K ^ 8 * q⁻¹ ^ 32 := by
    have hK6 : K ^ 6 ≤ K ^ 8 := pow_le_pow_right₀ hK1 (by norm_num)
    calc _ ≤ 10 * K ^ 4 * q⁻¹ ^ 14 * (3 * K ^ 2 * q⁻¹ ^ 18) + 12 * K ^ 4 * q ^ 4 * (3 * K ^ 2 * q⁻¹ ^ 18) ^ 2 := by
          gcongr
      _ = 30 * K ^ 6 * q⁻¹ ^ 32 + 108 * K ^ 8 * (q ^ 4 * q⁻¹ ^ (4 + 32)) := by ring
      _ = 30 * K ^ 6 * q⁻¹ ^ 32 + 108 * K ^ 8 * q⁻¹ ^ 32 := by rw [pow_cancel hqp]
      _ ≤ 30 * K ^ 8 * q⁻¹ ^ 32 + 108 * K ^ 8 * q⁻¹ ^ 32 := by gcongr
      _ = _ := by ring
  have r2 : N 2 (v' - (v + w)) + (1 + N 2 (v + w) + N 2 (v' - (v + w))) * N 0 (v' - (v + w))
      ≤ 3 * K ^ 8 * q⁻¹ ^ 32 := by
    have b1 : q⁻¹ ^ 45 ≤ q⁻¹ ^ 32 := pow_le_pow_of_le_one hp0 hp1 (by norm_num)
    have b2 : q⁻¹ ^ 33 ≤ q⁻¹ ^ 32 := pow_le_pow_of_le_one hp0 hp1 (by norm_num)
    have b3 : K ≤ K ^ 8 := le_self_pow₀ hK1 (by norm_num)
    have b4 : K ^ 2 ≤ K ^ 8 := pow_le_pow_right₀ hK1 (by norm_num)
    calc _ ≤ K * q⁻¹ ^ 45 + 2 * K * q ^ 18 * (K * q⁻¹ ^ 51) := by gcongr
      _ = K * q⁻¹ ^ 45 + 2 * K ^ 2 * (q ^ 18 * q⁻¹ ^ (18 + 33)) := by ring
      _ = K * q⁻¹ ^ 45 + 2 * K ^ 2 * q⁻¹ ^ 33 := by rw [pow_cancel hqp]
      _ ≤ K ^ 8 * q⁻¹ ^ 32 + 2 * K ^ 8 * q⁻¹ ^ 32 := by gcongr
      _ = _ := by ring
  have hpq : q⁻¹ ^ 2 * (200 * K ^ 9) ≤ 1 := by
    calc _ ≤ q⁻¹ ^ 2 * q ^ 2 := by gcongr
      _ = 1 := by rw [← mul_pow, mul_comm, hqp, one_pow]
  rw [hp']
  calc M 1 (d - Φ v') ≤ _ := hsplit
    _ ≤ K * (138 * K ^ 8 * q⁻¹ ^ 32) + K * (3 * K ^ 8 * q⁻¹ ^ 32) := by gcongr
    _ = q⁻¹ ^ 30 * (q⁻¹ ^ 2 * (141 * K ^ 9)) := by ring
    _ ≤ q⁻¹ ^ 30 * (q⁻¹ ^ 2 * (200 * K ^ 9)) := by gcongr; norm_num
    _ ≤ q⁻¹ ^ 30 * 1 := by gcongr
    _ = _ := mul_one _

/-- **An arbitrary grade in one step** (node N1). If the grade `n + 9` grows at most like `θ ^ 6`, with a constant `A`, then
the new residual in grade `n + 1` and the increment in grade `n` are small, up to the old residual, and linear in `A`. -/
theorem IsTameProblem.step_tame (H : IsTameProblem C r N M Φ D Ψ S) (hN : IsGraded N) (hM : IsGraded M) (hr : 0 ≤ r)
    (hr1 : r ≤ 1) {d : Y} {q q' K A : ℝ} {u v : X} {n : ℕ} (hK : C 25 ≤ K) (hKn : C (n + 9) ≤ K) (hq1 : 1 ≤ q)
    (hq' : q' ^ 2 = q ^ 3) (h : LowBounds r N M Φ S d q u v)
    (h' : LowBounds r N M Φ S d q' (v + Ψ v (d - Φ v)) (S (q' ^ 2) (v + Ψ v (d - Φ v))))
    (hA : 1 + M (n + 10) (d - Φ 0) ≤ A) (hu : 1 + N (n + 9) u ≤ A * q ^ 12)
    (hu' : 1 + N (n + 9) (v + Ψ v (d - Φ v)) ≤ A * q ^ 18) :
    M (n + 1) (d - Φ (S (q' ^ 2) (v + Ψ v (d - Φ v)))) ≤ 105 * K ^ 8 * A * q⁻¹ ^ 3 ∧
      N n (S (q' ^ 2) (v + Ψ v (d - Φ v)) - v) ≤ K * M (n + 1) (d - Φ v) + 3 * K ^ 2 * A * q⁻¹ ^ 3 := by
  have hq0 : 0 < q := by linarith
  have hqp : q * q⁻¹ = 1 := mul_inv_cancel₀ hq0.ne'
  have hK1 : 1 ≤ K := (H.one_le 25).trans hK
  have hp0 : 0 ≤ q⁻¹ := by positivity
  have hp1 : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq1
  have hq3 : 1 ≤ q ^ 3 := one_le_pow₀ hq1
  have hs : q ^ 3 * q⁻¹ ^ 3 = 1 := by rw [← mul_pow, hqp, one_pow]
  have hq12 : q' ^ 12 = q ^ 18 := by rw [show q' ^ 12 = (q' ^ 2) ^ 6 by ring, hq', ← pow_mul]
  have hA1 : 1 ≤ A := by linarith [apply_nonneg (M (n + 10)) (d - Φ 0)]
  have hAq : 1 ≤ A * q ^ 12 := one_le_mul_of_one_le_of_one_le hA1 (one_le_pow₀ hq1)
  have hC {j : ℕ} (hj : j ≤ n + 9) : C j ≤ K := (H.mono hj).trans hKn
  have hC0 (j : ℕ) : 0 ≤ C j := zero_le_one.trans (H.one_le j)
  have w0 := H.increment_low hr1 hq1 hK h
  -- the grades of `v` up to `n + 9`
  have hv {j : ℕ} (hj : j ≤ n + 9) : N j v ≤ K * (A * q ^ 12) := by
    have := H.smooth_le (a := j) (j := 0) (one_le_pow₀ hq1 : 1 ≤ q ^ 2) (by norm_num) (hC hj) u
    rw [← h.eq, add_zero, pow_zero, one_mul] at this
    exact this.trans (by gcongr; linarith [hN.mono hj u])
  have w2 : N (n + 2) (Ψ v (d - Φ v)) ≤ 7 * K ^ 3 * (A * q ^ 12) := by
    have h1 := H.increment_high hN hr hr1 (n := n + 2) hq1 (hC (by omega)) h
    have e1 : M (n + 2 + 1) (d - Φ 0) ≤ A * q ^ 12 := by
      have := hM.mono (show n + 2 + 1 ≤ n + 10 by omega) (d - Φ 0)
      have : A ≤ A * q ^ 12 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hq1)
      linarith
    have e2 : K ≤ K ^ 3 := le_self_pow₀ hK1 (by norm_num)
    have e3 : K ^ 2 ≤ K ^ 3 := pow_le_pow_right₀ hK1 (by norm_num)
    calc _ ≤ _ := h1
      _ ≤ K * (A * q ^ 12) + 3 * K ^ 2 * (1 + K * (A * q ^ 12)) := by gcongr; exact hv (by omega)
      _ = K * (A * q ^ 12) + 3 * K ^ 2 * 1 + 3 * K ^ 3 * (A * q ^ 12) := by ring
      _ ≤ K ^ 3 * (A * q ^ 12) + 3 * K ^ 3 * (A * q ^ 12) + 3 * K ^ 3 * (A * q ^ 12) := by gcongr
      _ = _ := by ring
  set w := Ψ v (d - Φ v) with hw
  set v' := S (q' ^ 2) (v + w) with hv'
  have d0 : N 0 (v' - (v + w)) ≤ K * q⁻¹ ^ 51 := by
    have := H.approx_le (a := 0) (j := 23) hq3 hs le_rfl ((H.mono (by norm_num)).trans hK) (v + w)
    have h23 : N 23 (v + w) ≤ q ^ 18 := by linarith [h'.high]
    rw [hv', hq']
    calc _ ≤ _ := this
      _ ≤ K * ((q⁻¹ ^ 3) ^ 23 * q ^ 18) := by rw [zero_add]; gcongr
      _ = K * (q ^ 18 * q⁻¹ ^ (18 + 51)) := by ring
      _ = _ := by rw [pow_cancel hqp]
  have d2 : N (n + 2) (v' - (v + w)) ≤ K * A * q⁻¹ ^ 3 := by
    have := H.approx_le (a := n + 2) (j := 7) hq3 hs (by norm_num) (hC (by omega)) (v + w)
    rw [hv', hq']
    calc _ ≤ _ := this
      _ ≤ K * ((q⁻¹ ^ 3) ^ 7 * (A * q ^ 18)) := by
          gcongr
          have : N (n + 2 + 7) (v + w) = N (n + 9) (v + w) := by rw [show n + 2 + 7 = n + 9 by omega]
          linarith
      _ = K * A * (q ^ 18 * q⁻¹ ^ (18 + 3)) := by ring
      _ = _ := by rw [pow_cancel hqp]
  have n0 : 0 ≤ N 0 w := apply_nonneg _ _
  constructor
  · have hsplit := H.residual_split (d := d) (v := v) (v' := v') (n + 1) h.ball' h'.ball h'.ball'
    rw [← hw] at hsplit
    have a1 : 1 + N (n + 2) v + N (n + 2) w ≤ 9 * K ^ 3 * (A * q ^ 12) := by
      have b1 : A * q ^ 12 ≤ K ^ 3 * (A * q ^ 12) := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hK1)
      have b2 : K * (A * q ^ 12) ≤ K ^ 3 * (A * q ^ 12) := by gcongr; exact le_self_pow₀ hK1 (by norm_num)
      linarith [hv (show n + 2 ≤ n + 9 by omega)]
    have a2 : 1 + N (n + 2) (v + w) + N (n + 2) (v' - (v + w)) ≤ 2 * K * (A * q ^ 18) := by
      have b1 := hN.mono (show n + 2 ≤ n + 9 by omega) (v + w)
      have b2 : K * A * q⁻¹ ^ 3 ≤ K * A * q ^ 18 := by
        gcongr; exact (pow_le_one₀ hp0 hp1).trans (one_le_pow₀ hq1)
      have b3 : A * q ^ 18 ≤ K * (A * q ^ 18) := le_mul_of_one_le_left (by positivity) hK1
      linarith
    have r1 : N (n + 2) w * N 0 w + (1 + N (n + 2) v + N (n + 2) w) * N 0 w ^ 2 ≤ 102 * K ^ 7 * A * q⁻¹ ^ 3 := by
      have b1 : q⁻¹ ^ 6 ≤ q⁻¹ ^ 3 := pow_le_pow_of_le_one hp0 hp1 (by norm_num)
      have b2 : q⁻¹ ^ 24 ≤ q⁻¹ ^ 3 := pow_le_pow_of_le_one hp0 hp1 (by norm_num)
      have b3 : K ^ 5 ≤ K ^ 7 := pow_le_pow_right₀ hK1 (by norm_num)
      calc _ ≤ 7 * K ^ 3 * (A * q ^ 12) * (3 * K ^ 2 * q⁻¹ ^ 18)
            + 9 * K ^ 3 * (A * q ^ 12) * (3 * K ^ 2 * q⁻¹ ^ 18) ^ 2 := by gcongr
        _ = 21 * K ^ 5 * A * (q ^ 12 * q⁻¹ ^ (12 + 6)) + 81 * K ^ 7 * A * (q ^ 12 * q⁻¹ ^ (12 + 24)) := by ring
        _ = 21 * K ^ 5 * A * q⁻¹ ^ 6 + 81 * K ^ 7 * A * q⁻¹ ^ 24 := by rw [pow_cancel hqp, pow_cancel hqp]
        _ ≤ 21 * K ^ 7 * A * q⁻¹ ^ 3 + 81 * K ^ 7 * A * q⁻¹ ^ 3 := by gcongr
        _ = _ := by ring
    have r2 : N (n + 2) (v' - (v + w)) + (1 + N (n + 2) (v + w) + N (n + 2) (v' - (v + w))) * N 0 (v' - (v + w))
        ≤ 3 * K ^ 7 * A * q⁻¹ ^ 3 := by
      have b1 : q⁻¹ ^ 33 ≤ q⁻¹ ^ 3 := pow_le_pow_of_le_one hp0 hp1 (by norm_num)
      have b3 : K ≤ K ^ 7 := le_self_pow₀ hK1 (by norm_num)
      have b4 : K ^ 2 ≤ K ^ 7 := pow_le_pow_right₀ hK1 (by norm_num)
      calc _ ≤ K * A * q⁻¹ ^ 3 + 2 * K * (A * q ^ 18) * (K * q⁻¹ ^ 51) := by gcongr
        _ = K * A * q⁻¹ ^ 3 + 2 * K ^ 2 * A * (q ^ 18 * q⁻¹ ^ (18 + 33)) := by ring
        _ = K * A * q⁻¹ ^ 3 + 2 * K ^ 2 * A * q⁻¹ ^ 33 := by rw [pow_cancel hqp]
        _ ≤ K ^ 7 * A * q⁻¹ ^ 3 + 2 * K ^ 7 * A * q⁻¹ ^ 3 := by gcongr
        _ = _ := by ring
    calc _ ≤ _ := hsplit
      _ ≤ K * (102 * K ^ 7 * A * q⁻¹ ^ 3) + K * (3 * K ^ 7 * A * q⁻¹ ^ 3) := by
          have := hC0 (n + 1)
          have := hC (show n + 1 ≤ n + 9 by omega)
          gcongr
      _ = _ := by ring
  · have e : v' - v = w + (v' - (v + w)) := by abel
    have w1 : N n w ≤ K * M (n + 1) (d - Φ v) + 2 * K ^ 2 * A * q⁻¹ ^ 3 := by
      have b1 : 1 + N (n + 1) v ≤ 2 * K * (A * q ^ 12) := by
        have : A * q ^ 12 ≤ K * (A * q ^ 12) := le_mul_of_one_le_left (by positivity) hK1
        linarith [hv (show n + 1 ≤ n + 9 by omega)]
      have b2 : q⁻¹ ^ 8 ≤ q⁻¹ ^ 3 := pow_le_pow_of_le_one hp0 hp1 (by norm_num)
      calc N n w ≤ C n * (M (n + 1) (d - Φ v) + (1 + N (n + 1) v) * M 1 (d - Φ v)) := H.inv n v _ h.ball'
        _ ≤ K * (M (n + 1) (d - Φ v) + 2 * K * (A * q ^ 12) * q⁻¹ ^ 20) := by
            have := hC0 n
            have := hC (show n ≤ n + 9 by omega)
            have := h.residual
            gcongr
        _ = K * M (n + 1) (d - Φ v) + 2 * K ^ 2 * A * (q ^ 12 * q⁻¹ ^ (12 + 8)) := by ring
        _ = K * M (n + 1) (d - Φ v) + 2 * K ^ 2 * A * q⁻¹ ^ 8 := by rw [pow_cancel hqp]
        _ ≤ _ := by gcongr
    have b1 := hN.mono (show n ≤ n + 2 by omega) (v' - (v + w))
    have b2 : K * A * q⁻¹ ^ 3 ≤ K ^ 2 * A * q⁻¹ ^ 3 := by gcongr; exact le_self_pow₀ hK1 (by norm_num)
    rw [e]
    linarith [map_add_le_add (N n) w (v' - (v + w))]

end GPFilament.NashMoser
