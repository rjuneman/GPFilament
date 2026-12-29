/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.NashMoser.Dependence
public import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Derivatives of the solutions of a tame problem

Node N3 of `BLUEPRINT.md`. Let `Φ (z a) = d a` for parameters `a` in a normed space
`P`. If `d` has a first and a second derivative in finitely many grades, so has `z`, with a fixed loss of grades:

* `z' h = Ψ z (d' h)`;
* `z'' k h = Ψ z (d'' k h - Q z (z' k) (z' h))`, where `Q` is the second derivative of `Φ`.

An error is small compared with `‖k‖ * ‖h‖` along the filter `𝓝 0 ×ˢ ⊤` when it is so uniformly in the direction `h`. So these
are derivatives in the operator norm. The space `P` need not be complete.
-/

@[expose] public section

open Filter Asymptotics
open scoped Topology

namespace GPFilament.NashMoser

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- A tame problem whose map has a second derivative `Q`, with the tame bounds that the first two derivatives of the
solution need. -/
structure IsSmoothTameProblem (C : ℕ → ℝ) (r : ℝ) (N : ℕ → Seminorm ℝ X) (M : ℕ → Seminorm ℝ Y) (Φ : X → Y)
    (D : X → X → Y) (Q : X → X → X → Y) (Ψ : X → Y → X) (S : ℝ → X → X) : Prop
    extends IsTameProblem C r N M Φ D Ψ S where
  deriv_linear : ∀ u, N 0 u ≤ r → IsLinearMap ℝ (D u)
  quad_linear_left : ∀ u w, N 0 u ≤ r → IsLinearMap ℝ fun h ↦ Q u h w
  quad_linear_right : ∀ u w, N 0 u ≤ r → IsLinearMap ℝ (Q u w)
  quad_le : ∀ n u w h, N 0 u ≤ r →
    M n (Q u w h) ≤ C n * ((1 + N (n + 1) u) * (N (n + 1) w * N (n + 1) h))
  quad_first : ∀ n u w h k, N 0 u ≤ r → N 0 (u + w) ≤ r →
    M n (Q (u + w) h k - Q u h k) ≤
      C n * ((1 + N (n + 1) u + N (n + 1) w) * (N (n + 1) w * (N (n + 1) h * N (n + 1) k)))
  deriv_second : ∀ n u w h, N 0 u ≤ r → N 0 (u + w) ≤ r →
    M n (D (u + w) h - D u h - Q u w h) ≤ C n * ((1 + N (n + 1) u + N (n + 1) w) * (N (n + 1) w ^ 2 * N (n + 1) h))

variable {C : ℕ → ℝ} {r : ℝ} {N : ℕ → Seminorm ℝ X} {M : ℕ → Seminorm ℝ Y} {Φ : X → Y}
  {D : X → X → Y} {Q : X → X → X → Y} {Ψ : X → Y → X} {S : ℝ → X → X} {ι : Type*} {l : Filter ι} {φ : ι → ℝ}

/-- The inverse is linear, because the linearisation is. -/
theorem IsSmoothTameProblem.inv_linear (H : IsSmoothTameProblem C r N M Φ D Q Ψ S) {u : X} (hu : N 0 u ≤ r) :
    IsLinearMap ℝ (Ψ u) where
  map_add h k := by
    rw [← H.left_inv u (Ψ u h + Ψ u k) hu, (H.deriv_linear u hu).map_add, H.right_inv u h hu, H.right_inv u k hu]
  map_smul c h := by
    rw [← H.left_inv u (c • Ψ u h) hu, (H.deriv_linear u hu).map_smul, H.right_inv u h hu]

theorem IsSmoothTameProblem.inv_sub (H : IsSmoothTameProblem C r N M Φ D Q Ψ S) {u : X} (hu : N 0 u ≤ r) (h k : Y) :
    Ψ u (h - k) = Ψ u h - Ψ u k :=
  (H.inv_linear hu).map_sub h k

theorem IsSmoothTameProblem.quad_sub_left (H : IsSmoothTameProblem C r N M Φ D Q Ψ S) (u h k w : X) (hu : N 0 u ≤ r) :
    Q u (h - k) w = Q u h w - Q u k w :=
  (H.quad_linear_left u w hu).map_sub h k

theorem IsSmoothTameProblem.quad_sub_right (H : IsSmoothTameProblem C r N M Φ D Q Ψ S) (u w h k : X) (hu : N 0 u ≤ r) :
    Q u w (h - k) = Q u w h - Q u w k :=
  (H.quad_linear_right u w hu).map_sub h k

/-- The inverse keeps the order of magnitude, with a loss of one grade, for base points that are bounded. -/
theorem IsTameProblem.inv_isBigO (H : IsTameProblem C r N M Φ D Ψ S) {n : ℕ} {B : ℝ} {z : ι → X} {g : ι → Y}
    (hz : ∀ᶠ i in l, N 0 (z i) ≤ r ∧ N (n + 1) (z i) ≤ B) :
    (fun i ↦ N n (Ψ (z i) (g i))) =O[l] fun i ↦ M (n + 1) (g i) + (1 + B) * M 1 (g i) := by
  refine IsBigO.of_bound (C n) ?_
  filter_upwards [hz] with i hi
  have h1 : 0 ≤ M (n + 1) (g i) := apply_nonneg _ _
  have h2 : 0 ≤ M 1 (g i) := apply_nonneg _ _
  have h3 : 0 ≤ N (n + 1) (z i) := apply_nonneg _ _
  have h4 : 0 ≤ C n := zero_le_one.trans (H.one_le n)
  rw [Real.norm_of_nonneg (apply_nonneg _ _), Real.norm_of_nonneg (by nlinarith [mul_nonneg (h3.trans hi.2) h2])]
  refine (H.inv n _ _ hi.1).trans ?_
  gcongr
  exact hi.2

theorem IsTameProblem.inv_isBigO' (H : IsTameProblem C r N M Φ D Ψ S) {n : ℕ} {B : ℝ} {z : ι → X} {g : ι → Y}
    (hz : ∀ᶠ i in l, N 0 (z i) ≤ r ∧ N (n + 1) (z i) ≤ B) (h : (fun i ↦ M (n + 1) (g i)) =O[l] φ)
    (h1 : (fun i ↦ M 1 (g i)) =O[l] φ) : (fun i ↦ N n (Ψ (z i) (g i))) =O[l] φ :=
  (H.inv_isBigO hz).trans (h.add (h1.const_mul_left _))

theorem IsTameProblem.inv_isLittleO (H : IsTameProblem C r N M Φ D Ψ S) {n : ℕ} {B : ℝ} {z : ι → X} {g : ι → Y}
    (hz : ∀ᶠ i in l, N 0 (z i) ≤ r ∧ N (n + 1) (z i) ≤ B) (h : (fun i ↦ M (n + 1) (g i)) =o[l] φ)
    (h1 : (fun i ↦ M 1 (g i)) =o[l] φ) : (fun i ↦ N n (Ψ (z i) (g i))) =o[l] φ :=
  (H.inv_isBigO hz).trans_isLittleO (h.add (h1.const_mul_left _))

/-- A seminorm of a sum is as small as the seminorms of the terms. -/
theorem seminorm_isLittleO_add {p : Seminorm ℝ X} {f g : ι → X} (hf : (fun i ↦ p (f i)) =o[l] φ)
    (hg : (fun i ↦ p (g i)) =o[l] φ) : (fun i ↦ p (f i + g i)) =o[l] φ := by
  refine (IsBigO.of_bound 1 (Eventually.of_forall fun i ↦ ?_)).trans_isLittleO (hf.add hg)
  rw [Real.norm_of_nonneg (apply_nonneg _ _), one_mul]
  exact (map_add_le_add p _ _).trans (le_abs_self _)

theorem seminorm_isBigO_add {p : Seminorm ℝ X} {f g : ι → X} (hf : (fun i ↦ p (f i)) =O[l] φ)
    (hg : (fun i ↦ p (g i)) =O[l] φ) : (fun i ↦ p (f i + g i)) =O[l] φ := by
  refine (IsBigO.of_bound 1 (Eventually.of_forall fun i ↦ ?_)).trans (hf.add hg)
  rw [Real.norm_of_nonneg (apply_nonneg _ _), one_mul]
  exact (map_add_le_add p _ _).trans (le_abs_self _)

theorem seminorm_isLittleO_sub {p : Seminorm ℝ X} {f g : ι → X} (hf : (fun i ↦ p (f i)) =o[l] φ)
    (hg : (fun i ↦ p (g i)) =o[l] φ) : (fun i ↦ p (f i - g i)) =o[l] φ := by
  simp only [sub_eq_add_neg]
  exact seminorm_isLittleO_add hf (by simpa only [map_neg_eq_map] using hg)

theorem seminorm_isBigO_sub {p : Seminorm ℝ X} {f g : ι → X} (hf : (fun i ↦ p (f i)) =O[l] φ)
    (hg : (fun i ↦ p (g i)) =O[l] φ) : (fun i ↦ p (f i - g i)) =O[l] φ := by
  simp only [sub_eq_add_neg]
  exact seminorm_isBigO_add hf (by simpa only [map_neg_eq_map] using hg)

theorem seminorm_isBigO_mono (hN : IsGraded N) {j m : ℕ} (hj : j ≤ m) {f : ι → X} (h : (fun i ↦ N m (f i)) =O[l] φ) :
    (fun i ↦ N j (f i)) =O[l] φ :=
  (IsBigO.of_bound 1 (Eventually.of_forall fun i ↦ by
    rw [Real.norm_of_nonneg (apply_nonneg _ _), Real.norm_of_nonneg (apply_nonneg _ _), one_mul]
    exact hN.mono hj _)).trans h

/-- The size of the second derivative of `Φ` at a fixed point. -/
theorem IsSmoothTameProblem.quad_isBigO (H : IsSmoothTameProblem C r N M Φ D Q Ψ S) {n : ℕ} {u : X} (hu : N 0 u ≤ r)
    (w v : ι → X) :
    (fun i ↦ M n (Q u (w i) (v i))) =O[l] fun i ↦ N (n + 1) (w i) * N (n + 1) (v i) := by
  refine IsBigO.of_bound (C n * (1 + N (n + 1) u)) (Eventually.of_forall fun i ↦ ?_)
  have h1 : 0 ≤ N (n + 1) (w i) := apply_nonneg _ _
  have h2 : 0 ≤ N (n + 1) (v i) := apply_nonneg _ _
  rw [Real.norm_of_nonneg (apply_nonneg _ _), Real.norm_of_nonneg (mul_nonneg h1 h2), mul_assoc]
  exact H.quad_le n u _ _ hu

section Parameters

variable {P : Type*} [NormedAddCommGroup P]

/-- The estimates that make a linear map `d'` the derivative of `d` at `a` with respect to the seminorm `p`. The linearity of `d'` is not
part of this predicate; `IsGradeC2` requires it. -/
structure HasGradeDeriv (p : Seminorm ℝ X) (d : P → X) (d' : P → X) (a : P) : Prop where
  bound : (fun h ↦ p (d' h)) =O[⊤] fun h ↦ ‖h‖
  error : (fun h ↦ p (d (a + h) - d a - d' h)) =o[𝓝 0] fun h ↦ ‖h‖

/-- The estimates that make a bilinear map `d''` the derivative at `a` of the family of linear maps `d'`, with respect to the
seminorm `p` and uniformly in the direction `q.2`. The linearity is not part of this predicate; `IsGradeC2` requires it. -/
structure HasGradeDeriv₂ (p : Seminorm ℝ X) (d' : P → P → X) (d'' : P → P → X) (a : P) : Prop where
  bound : (fun q : P × P ↦ p (d'' q.1 q.2)) =O[⊤] fun q ↦ ‖q.1‖ * ‖q.2‖
  error : (fun q : P × P ↦ p (d' (a + q.1) q.2 - d' a q.2 - d'' q.1 q.2)) =o[𝓝 0 ×ˢ ⊤] fun q ↦ ‖q.1‖ * ‖q.2‖

/-- The difference is of first order. -/
theorem HasGradeDeriv.sub_isBigO {p : Seminorm ℝ X} {d d' : P → X} {a : P} (h : HasGradeDeriv p d d' a) :
    (fun h ↦ p (d (a + h) - d a)) =O[𝓝 0] fun h ↦ ‖h‖ := by
  simpa only [sub_add_cancel] using seminorm_isBigO_add h.error.isBigO (h.bound.mono le_top)

theorem HasGradeDeriv₂.sub_isBigO {p : Seminorm ℝ X} {d' d'' : P → P → X} {a : P} (h : HasGradeDeriv₂ p d' d'' a) :
    (fun q : P × P ↦ p (d' (a + q.1) q.2 - d' a q.2)) =O[𝓝 0 ×ˢ ⊤] fun q ↦ ‖q.1‖ * ‖q.2‖ := by
  simpa only [sub_add_cancel] using seminorm_isBigO_add h.error.isBigO (h.bound.mono le_top)

theorem norm_isLittleO_one : (fun h : P ↦ ‖h‖) =o[𝓝 0] fun _ ↦ (1 : ℝ) :=
  (isLittleO_one_iff ℝ).2 tendsto_norm_zero

/-- The solutions depend Lipschitz continuously on the parameter, with a loss of two grades. -/
theorem IsTameProblem.sub_isBigO (H : IsTameProblem C r N M Φ D Ψ S) (hN : IsGraded N) (hr1 : r ≤ 1)
    {η : ℝ} (hηr : η ≤ r) (hηC : 60 * C 1 ^ 2 * η ≤ 1) {d : P → Y} {z : P → X} {a : P} {n : ℕ} {B : ℝ}
    (hz : ∀ᶠ h in 𝓝 0, Φ (z (a + h)) = d (a + h) ∧ N 2 (z (a + h)) ≤ η ∧ N (n + 2) (z (a + h)) ≤ B)
    (hd : (fun h ↦ M (n + 1) (d (a + h) - d a)) =O[𝓝 0] fun h ↦ ‖h‖)
    (hd1 : (fun h ↦ M 1 (d (a + h) - d a)) =O[𝓝 0] fun h ↦ ‖h‖) :
    (fun h ↦ N n (z (a + h) - z a)) =O[𝓝 0] fun h ↦ ‖h‖ := by
  have hz0 := hz.self_of_nhds
  rw [add_zero] at hz0
  refine IsBigO.trans (g := fun h ↦ M (n + 1) (d (a + h) - d a) + (1 + B + B) * M 1 (d (a + h) - d a)) ?_
    (hd.add (hd1.const_mul_left _))
  refine IsBigO.of_bound (20 * C (n + 1) ^ 3) ?_
  filter_upwards [hz] with h hh
  have h1 := H.sub_le hN hr1 hηr (n := n) le_rfl hηC hh.2.1 hz0.2.1
  rw [hh.1, hz0.1] at h1
  have a1 : 0 ≤ M (n + 1) (d (a + h) - d a) := apply_nonneg _ _
  have a2 : 0 ≤ M 1 (d (a + h) - d a) := apply_nonneg _ _
  have a3 : 0 ≤ C (n + 1) := zero_le_one.trans (H.one_le _)
  have a4 : 0 ≤ B := (apply_nonneg _ _).trans hz0.2.2
  rw [Real.norm_of_nonneg (apply_nonneg _ _), Real.norm_of_nonneg (by positivity)]
  refine h1.trans ?_
  gcongr
  exacts [hh.2.2, hz0.2.2]

/-- **The solution is differentiable in the parameter** (node N3), with the derivative `h ↦ Ψ z (d' h)`. For the grade `n` of
the solution, the data are needed in the grades up to `n + 3`, and the solution has to be bounded in grade `n + 4`. -/
theorem IsTameProblem.hasGradeDeriv (H : IsTameProblem C r N M Φ D Ψ S) (hN : IsGraded N) (hr1 : r ≤ 1)
    (hsub : ∀ u h k, N 0 u ≤ r → Ψ u (h - k) = Ψ u h - Ψ u k)
    {η : ℝ} (hηr : η ≤ r) (hηC : 60 * C 1 ^ 2 * η ≤ 1) {d d' : P → Y} {z : P → X} {a : P} {n : ℕ} {B : ℝ}
    (hz : ∀ᶠ h in 𝓝 0, Φ (z (a + h)) = d (a + h) ∧ N 2 (z (a + h)) ≤ η ∧ N (n + 4) (z (a + h)) ≤ B)
    (hd : ∀ j ≤ n + 3, HasGradeDeriv (M j) d d' a) :
    HasGradeDeriv (N n) z (fun h ↦ Ψ (z a) (d' h)) a := by
  have hz0 := hz.self_of_nhds
  rw [add_zero] at hz0
  have hzr {x : X} (hx : N 2 x ≤ η) : N 0 x ≤ r := (hN.mono (Nat.zero_le 2) _).trans (hx.trans hηr)
  have hbase {l : Filter P} : ∀ᶠ _ in l, N 0 (z a) ≤ r ∧ N (n + 1) (z a) ≤ B :=
    Eventually.of_forall fun _ ↦ ⟨hzr hz0.2.1, (hN.mono (by omega) _).trans hz0.2.2⟩
  have hfirst : (fun h ↦ N (n + 2) (z (a + h) - z a)) =O[𝓝 0] fun h ↦ ‖h‖ :=
    H.sub_isBigO hN hr1 hηr hηC hz (hd _ le_rfl).sub_isBigO (hd 1 (by omega)).sub_isBigO
  -- the quadratic error
  have hquad (j : ℕ) (hj : j ≤ n + 1) :
      (fun h ↦ M j (Φ (z (a + h)) - Φ (z a) - D (z a) (z (a + h) - z a))) =o[𝓝 0] fun h ↦ ‖h‖ := by
    have w1 := seminorm_isBigO_mono hN (show j + 1 ≤ n + 2 by omega) hfirst
    have w0 := seminorm_isBigO_mono hN (Nat.zero_le (n + 2)) hfirst
    have hsq : (fun h : P ↦ ‖h‖ * ‖h‖) =o[𝓝 0] fun h ↦ ‖h‖ := by
      simpa using norm_isLittleO_one.mul_isBigO (isBigO_refl (fun h : P ↦ ‖h‖) _)
    refine IsBigO.trans_isLittleO (IsBigO.of_bound (C j) ?_)
      (((w1.mul w0).add ((w0.mul w0).const_mul_left (1 + B + (B + B)))).trans_isLittleO hsq)
    filter_upwards [hz] with h hh
    have e : z a + (z (a + h) - z a) = z (a + h) := by abel
    have h1 := H.second j (z a) (z (a + h) - z a) (hzr hz0.2.1) (by rw [e]; exact hzr hh.2.1)
    rw [e] at h1
    have b1 : N (j + 1) (z a) ≤ B := (hN.mono (by omega) _).trans hz0.2.2
    have b2 : N (j + 1) (z (a + h) - z a) ≤ B + B :=
      (map_sub_le_add _ _ _).trans (add_le_add ((hN.mono (by omega) _).trans hh.2.2) b1)
    have a1 : 0 ≤ N (j + 1) (z (a + h) - z a) := apply_nonneg _ _
    have a0 : 0 ≤ N 0 (z (a + h) - z a) := apply_nonneg _ _
    have aB : 0 ≤ B := (apply_nonneg _ _).trans b1
    have aC : 0 ≤ C j := zero_le_one.trans (H.one_le _)
    rw [Real.norm_of_nonneg (apply_nonneg _ _), Real.norm_of_nonneg (by positivity), ← sq]
    refine h1.trans ?_
    gcongr
  refine ⟨H.inv_isBigO' hbase (hd _ (by omega)).bound (hd _ (by omega)).bound, ?_⟩
  have key : (fun h ↦ N n (Ψ (z a) ((d (a + h) - d a - d' h)
      - (Φ (z (a + h)) - Φ (z a) - D (z a) (z (a + h) - z a))))) =o[𝓝 0] fun h ↦ ‖h‖ :=
    H.inv_isLittleO hbase (seminorm_isLittleO_sub (hd _ (by omega)).error (hquad _ le_rfl))
      (seminorm_isLittleO_sub (hd _ (by omega)).error (hquad _ (by omega)))
  refine key.congr' ?_ EventuallyEq.rfl
  filter_upwards [hz] with h hh
  have e : (d (a + h) - d a - d' h) - (Φ (z (a + h)) - Φ (z a) - D (z a) (z (a + h) - z a)) =
      D (z a) (z (a + h) - z a) - d' h := by rw [hh.1, hz0.1]; abel
  rw [e, hsub _ _ _ (hzr hz0.2.1), H.left_inv _ _ (hzr hz0.2.1)]

/-- **The solution is twice differentiable in the parameter** (node N3). The second derivative is
`Ψ z (d'' k h - Q z (z' k) (z' h))`. For the grade `n` of the solution, the data are needed in the grades up to `n + 5`,
and the solution has to be bounded in grade `n + 6`. -/
theorem IsSmoothTameProblem.hasGradeDeriv₂ (H : IsSmoothTameProblem C r N M Φ D Q Ψ S) (hN : IsGraded N) (hr1 : r ≤ 1)
    {η : ℝ} (hηr : η ≤ r) (hηC : 60 * C 1 ^ 2 * η ≤ 1) {d : P → Y} {d' d'' : P → P → Y} {z : P → X} {a : P} {n : ℕ}
    {B : ℝ} (hz : ∀ᶠ h in 𝓝 0, Φ (z (a + h)) = d (a + h) ∧ N 2 (z (a + h)) ≤ η ∧ N (n + 6) (z (a + h)) ≤ B)
    (hd : ∀ j ≤ n + 5, HasGradeDeriv (M j) d (d' a) a) (hd' : ∀ j ≤ n + 5, HasGradeDeriv₂ (M j) d' d'' a) :
    HasGradeDeriv₂ (N n) (fun b h ↦ Ψ (z b) (d' b h))
      (fun k h ↦ Ψ (z a) (d'' k h - Q (z a) (Ψ (z a) (d' a k)) (Ψ (z a) (d' a h)))) a := by
  have hz0 := hz.self_of_nhds
  rw [add_zero] at hz0
  have hzr {x : X} (hx : N 2 x ≤ η) : N 0 x ≤ r := (hN.mono (Nat.zero_le 2) _).trans (hx.trans hηr)
  have hu := hzr hz0.2.1
  have hbase {κ : Type _} {l : Filter κ} {j : ℕ} (hj : j ≤ n + 5) : ∀ᶠ _ in l, N 0 (z a) ≤ r ∧ N (j + 1) (z a) ≤ B :=
    Eventually.of_forall fun _ ↦ ⟨hu, (hN.mono (by omega) _).trans hz0.2.2⟩
  have hfst : Tendsto Prod.fst (𝓝 (0 : P) ×ˢ (⊤ : Filter P)) (𝓝 0) := tendsto_fst
  have hsnd : Tendsto Prod.snd (𝓝 (0 : P) ×ˢ (⊤ : Filter P)) ⊤ := tendsto_snd
  -- the first derivative at `a`
  have hz' {j : ℕ} (hj : j ≤ n + 4) : (fun h ↦ N j (Ψ (z a) (d' a h))) =O[⊤] fun h ↦ ‖h‖ :=
    H.inv_isBigO' (hbase (by omega)) (hd _ (by omega)).bound (hd _ (by omega)).bound
  -- the difference `w` of the solutions, and its linear part
  have hw : (fun q : P × P ↦ N (n + 4) (z (a + q.1) - z a)) =O[𝓝 0 ×ˢ ⊤] fun q ↦ ‖q.1‖ :=
    (H.sub_isBigO hN hr1 hηr hηC hz (hd _ le_rfl).sub_isBigO (hd 1 (by omega)).sub_isBigO).comp_tendsto hfst
  have hw' : (fun q : P × P ↦ N (n + 2) (z (a + q.1) - z a - Ψ (z a) (d' a q.1))) =o[𝓝 0 ×ˢ ⊤] fun q ↦ ‖q.1‖ :=
    (H.hasGradeDeriv hN hr1 (fun _ h k hu ↦ H.inv_sub hu h k) hηr hηC hz hd).error.comp_tendsto hfst
  -- the first derivative at `a + k`
  have hkh : (fun q : P × P ↦ ‖q.1‖ * ‖q.2‖) =O[𝓝 0 ×ˢ ⊤] fun q ↦ ‖q.2‖ := by
    simpa using (norm_isLittleO_one.isBigO.comp_tendsto hfst).mul (isBigO_refl (fun q : P × P ↦ ‖q.2‖) _)
  have hd1 {j : ℕ} (hj : j ≤ n + 5) : (fun q : P × P ↦ M j (d' (a + q.1) q.2)) =O[𝓝 0 ×ˢ ⊤] fun q ↦ ‖q.2‖ := by
    simpa only [sub_add_cancel] using
      seminorm_isBigO_add ((hd' j hj).sub_isBigO.trans hkh) ((hd j hj).bound.comp_tendsto hsnd)
  have hz1 : (fun q : P × P ↦ N (n + 4) (Ψ (z (a + q.1)) (d' (a + q.1) q.2))) =O[𝓝 0 ×ˢ ⊤] fun q ↦ ‖q.2‖ := by
    refine H.inv_isBigO' (B := B) ?_ (hd1 le_rfl) (hd1 (by omega))
    filter_upwards [hfst.eventually hz] with q hq
    exact ⟨hzr hq.2.1, (hN.mono (by omega) _).trans hq.2.2⟩
  -- the error of the linearisation
  set R : P × P → Y := fun q ↦ D (z (a + q.1)) (Ψ (z (a + q.1)) (d' (a + q.1) q.2))
    - D (z a) (Ψ (z (a + q.1)) (d' (a + q.1) q.2))
    - Q (z a) (z (a + q.1) - z a) (Ψ (z (a + q.1)) (d' (a + q.1) q.2)) with hRdef
  have hR {j : ℕ} (hj : j ≤ n + 3) : (fun q ↦ M j (R q)) =o[𝓝 0 ×ˢ ⊤] fun q ↦ ‖q.1‖ * ‖q.2‖ := by
    have w1 := seminorm_isBigO_mono hN (show j + 1 ≤ n + 4 by omega) hw
    have v1 := seminorm_isBigO_mono hN (show j + 1 ≤ n + 4 by omega) hz1
    have hsq : (fun q : P × P ↦ ‖q.1‖ * ‖q.1‖ * ‖q.2‖) =o[𝓝 0 ×ˢ ⊤] fun q ↦ ‖q.1‖ * ‖q.2‖ := by
      simpa [mul_assoc] using
        (norm_isLittleO_one.comp_tendsto hfst).mul_isBigO (isBigO_refl (fun q : P × P ↦ ‖q.1‖ * ‖q.2‖) _)
    refine IsBigO.trans_isLittleO (IsBigO.of_bound (C j * (1 + B + (B + B))) ?_) (((w1.mul w1).mul v1).trans_isLittleO hsq)
    filter_upwards [hfst.eventually hz] with q hq
    have e : z a + (z (a + q.1) - z a) = z (a + q.1) := by abel
    have h1 := H.deriv_second j (z a) (z (a + q.1) - z a) (Ψ (z (a + q.1)) (d' (a + q.1) q.2)) hu
      (by rw [e]; exact hzr hq.2.1)
    rw [e] at h1
    have b1 : N (j + 1) (z a) ≤ B := (hN.mono (by omega) _).trans hz0.2.2
    have b2 : N (j + 1) (z (a + q.1) - z a) ≤ B + B :=
      (map_sub_le_add _ _ _).trans (add_le_add ((hN.mono (by omega) _).trans hq.2.2) b1)
    have a1 : 0 ≤ N (j + 1) (z (a + q.1) - z a) := apply_nonneg _ _
    have a2 : 0 ≤ N (j + 1) (Ψ (z (a + q.1)) (d' (a + q.1) q.2)) := apply_nonneg _ _
    have aC : 0 ≤ C j := zero_le_one.trans (H.one_le _)
    rw [Real.norm_of_nonneg (apply_nonneg _ _), Real.norm_of_nonneg (by positivity), ← sq, mul_assoc]
    refine h1.trans ?_
    gcongr
  -- the equation for the difference of the derivatives
  have hV : ∀ᶠ q : P × P in 𝓝 0 ×ˢ ⊤, Ψ (z (a + q.1)) (d' (a + q.1) q.2) - Ψ (z a) (d' a q.2) =
      Ψ (z a) (d' (a + q.1) q.2 - d' a q.2
        - Q (z a) (z (a + q.1) - z a) (Ψ (z (a + q.1)) (d' (a + q.1) q.2)) - R q) := by
    filter_upwards [hfst.eventually hz] with q hq
    have e : d' (a + q.1) q.2 - d' a q.2 - Q (z a) (z (a + q.1) - z a) (Ψ (z (a + q.1)) (d' (a + q.1) q.2)) - R q =
        D (z a) (Ψ (z (a + q.1)) (d' (a + q.1) q.2)) - d' a q.2 := by
      rw [hRdef]
      simp only [H.right_inv _ _ (hzr hq.2.1)]
      abel
    rw [e, H.inv_sub hu, H.left_inv _ _ hu]
  have hVO : (fun q : P × P ↦ N (n + 2) (Ψ (z (a + q.1)) (d' (a + q.1) q.2) - Ψ (z a) (d' a q.2)))
      =O[𝓝 0 ×ˢ ⊤] fun q ↦ ‖q.1‖ * ‖q.2‖ := by
    have hg {j : ℕ} (hj : j ≤ n + 3) : (fun q : P × P ↦ M j (d' (a + q.1) q.2 - d' a q.2
        - Q (z a) (z (a + q.1) - z a) (Ψ (z (a + q.1)) (d' (a + q.1) q.2)) - R q))
        =O[𝓝 0 ×ˢ ⊤] fun q ↦ ‖q.1‖ * ‖q.2‖ :=
      seminorm_isBigO_sub (seminorm_isBigO_sub (hd' j (by omega)).sub_isBigO ((H.quad_isBigO hu _ _).trans
        ((seminorm_isBigO_mono hN (by omega) hw).mul (seminorm_isBigO_mono hN (by omega) hz1)))) (hR hj).isBigO
    refine (H.inv_isBigO' (hbase (by omega)) (hg le_rfl) (hg (by omega))).congr' ?_ EventuallyEq.rfl
    filter_upwards [hV] with q hq
    rw [hq]
  refine ⟨?_, ?_⟩
  · have hg {j : ℕ} (hj : j ≤ n + 1) : (fun q : P × P ↦ M j (d'' q.1 q.2
        - Q (z a) (Ψ (z a) (d' a q.1)) (Ψ (z a) (d' a q.2)))) =O[⊤] fun q ↦ ‖q.1‖ * ‖q.2‖ :=
      seminorm_isBigO_sub (hd' j (by omega)).bound ((H.quad_isBigO hu _ _).trans
        (((hz' (by omega)).comp_tendsto (k := Prod.fst) tendsto_top).mul
          ((hz' (by omega)).comp_tendsto (k := Prod.snd) tendsto_top)))
    exact H.inv_isBigO' (hbase (by omega)) (hg le_rfl) (hg (by omega))
  · have hg {j : ℕ} (hj : j ≤ n + 1) : (fun q : P × P ↦ M j ((d' (a + q.1) q.2 - d' a q.2 - d'' q.1 q.2)
        - (Q (z a) (z (a + q.1) - z a - Ψ (z a) (d' a q.1)) (Ψ (z a) (d' a q.2))
          + Q (z a) (z (a + q.1) - z a) (Ψ (z (a + q.1)) (d' (a + q.1) q.2) - Ψ (z a) (d' a q.2))) - R q))
        =o[𝓝 0 ×ˢ ⊤] fun q ↦ ‖q.1‖ * ‖q.2‖ := by
      refine seminorm_isLittleO_sub (seminorm_isLittleO_sub (hd' j (by omega)).error (seminorm_isLittleO_add ?_ ?_)) (hR (by omega))
      · refine (H.quad_isBigO hu _ _).trans_isLittleO (IsLittleO.mul_isBigO ?_ ((hz' (by omega)).comp_tendsto hsnd))
        exact (seminorm_isBigO_mono hN (show j + 1 ≤ n + 2 by omega) (isBigO_refl _ _)).trans_isLittleO hw'
      · have hsq : (fun q : P × P ↦ ‖q.1‖ * (‖q.1‖ * ‖q.2‖)) =o[𝓝 0 ×ˢ ⊤] fun q ↦ ‖q.1‖ * ‖q.2‖ := by
          simpa using (norm_isLittleO_one.comp_tendsto hfst).mul_isBigO (isBigO_refl (fun q : P × P ↦ ‖q.1‖ * ‖q.2‖) _)
        exact ((H.quad_isBigO hu _ _).trans
          ((seminorm_isBigO_mono hN (by omega) hw).mul (seminorm_isBigO_mono hN (by omega) hVO))).trans_isLittleO hsq
    refine (H.inv_isLittleO (hbase (by omega)) (hg le_rfl) (hg (by omega))).congr' ?_ EventuallyEq.rfl
    filter_upwards [hV] with q hq
    rw [H.quad_sub_left _ _ _ _ hu, H.quad_sub_right _ _ _ _ hu, hq, ← H.inv_sub hu]
    congr 2
    abel

end Parameters

end GPFilament.NashMoser
