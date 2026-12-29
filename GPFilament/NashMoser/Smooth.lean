/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.NashMoser.Derivative

/-!
# The solution of a tame problem is `C²` in the parameter

Node N3 of `BLUEPRINT.md`. This file adds the continuity of the second derivative to `Derivative.lean` and combines the result
with the existence theorem.

## Main results

* `IsGradeC2`: a map from a normed space is `C²` at a point with respect to one seminorm, in the operator norm.
* `inverse_c2`: if the data are `C²` in every grade, so is the solution.
-/

@[expose] public section

open Filter Asymptotics
open scoped Topology

namespace GPFilament.NashMoser

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {P : Type*} [NormedAddCommGroup P]

/-- The estimates of `IsGradeC2`, for maps `d'` and `d''` that need not be linear. The last field is the continuity of `d''` at
`a`, uniformly in the two directions. -/
structure HasGradeC2Bounds (p : Seminorm ℝ X) (d : P → X) (d' : P → P → X) (d'' : P → P → P → X) (a : P) : Prop where
  first : HasGradeDeriv p d (d' a) a
  second : HasGradeDeriv₂ p d' (d'' a) a
  cont : (fun q : P × P × P ↦ p (d'' (a + q.1) q.2.1 q.2.2 - d'' a q.2.1 q.2.2)) =o[𝓝 0 ×ˢ ⊤]
    fun q ↦ ‖q.2.1‖ * ‖q.2.2‖

/-- `d` is `C²` at `a` with respect to the seminorm `p`: its first derivative is the linear map `d' a`, its second derivative is the
bilinear map `d'' a`, both exist in the operator norm, and `d''` is continuous at `a`. -/
def IsGradeC2 [NormedSpace ℝ P] (p : Seminorm ℝ X) (d : P → X) (d' : P → P →ₗ[ℝ] X) (d'' : P → P →ₗ[ℝ] P →ₗ[ℝ] X)
    (a : P) : Prop :=
  HasGradeC2Bounds p d (fun b h ↦ d' b h) (fun b k h ↦ d'' b k h) a

variable {C : ℕ → ℝ} {r : ℝ} {N : ℕ → Seminorm ℝ X} {M : ℕ → Seminorm ℝ Y} {Φ : X → Y}
  {D : X → X → Y} {Q : X → X → X → Y} {Ψ : X → Y → X} {S : ℝ → X → X}

/-- The second derivative of the solution is continuous. For the grade `n` of the solution, the data are needed in the
grades up to `n + 7`, and the solution has to be bounded in grade `n + 8`. -/
theorem IsSmoothTameProblem.hasGradeC2Bounds (H : IsSmoothTameProblem C r N M Φ D Q Ψ S) (hN : IsGraded N) (hr1 : r ≤ 1)
    {η : ℝ} (hηr : η ≤ r) (hηC : 60 * C 1 ^ 2 * η ≤ 1) {d : P → Y} {d' : P → P → Y} {d'' : P → P → P → Y} {z : P → X}
    {a : P} {n : ℕ} {B : ℝ}
    (hz : ∀ᶠ h in 𝓝 0, Φ (z (a + h)) = d (a + h) ∧ N 2 (z (a + h)) ≤ η ∧ N (n + 8) (z (a + h)) ≤ B)
    (hd : ∀ j ≤ n + 7, HasGradeC2Bounds (M j) d d' d'' a) :
    HasGradeC2Bounds (N n) z (fun b h ↦ Ψ (z b) (d' b h))
      (fun b k h ↦ Ψ (z b) (d'' b k h - Q (z b) (Ψ (z b) (d' b k)) (Ψ (z b) (d' b h)))) a := by
  have hzm {m : ℕ} (hm : m ≤ n + 8) :
      ∀ᶠ h in 𝓝 0, Φ (z (a + h)) = d (a + h) ∧ N 2 (z (a + h)) ≤ η ∧ N m (z (a + h)) ≤ B :=
    hz.mono fun h hh ↦ ⟨hh.1, hh.2.1, (hN.mono hm _).trans hh.2.2⟩
  have hz0 := hz.self_of_nhds
  rw [add_zero] at hz0
  have hzr {x : X} (hx : N 2 x ≤ η) : N 0 x ≤ r := (hN.mono (Nat.zero_le 2) _).trans (hx.trans hηr)
  have hu := hzr hz0.2.1
  have hB : 0 ≤ B := (apply_nonneg _ _).trans hz0.2.2
  refine ⟨H.hasGradeDeriv hN hr1 (fun _ h k hu ↦ H.inv_sub hu h k) hηr hηC (hzm (by omega)) fun j hj ↦ (hd j (by omega)).first,
    H.hasGradeDeriv₂ hN hr1 hηr hηC (hzm (by omega)) (fun j hj ↦ (hd j (by omega)).first)
      fun j hj ↦ (hd j (by omega)).second, ?_⟩
  set l : Filter (P × P × P) := 𝓝 0 ×ˢ ⊤ with hl
  have hfst : Tendsto (fun q : P × P × P ↦ q.1) l (𝓝 0) := tendsto_fst
  have hk : Tendsto (fun q : P × P × P ↦ (q.1, q.2.1)) l (𝓝 0 ×ˢ ⊤) := tendsto_fst.prodMk tendsto_top
  have hh : Tendsto (fun q : P × P × P ↦ (q.1, q.2.2)) l (𝓝 0 ×ˢ ⊤) := tendsto_fst.prodMk tendsto_top
  have hone : (fun q : P × P × P ↦ ‖q.1‖) =o[l] fun _ ↦ (1 : ℝ) := norm_isLittleO_one.comp_tendsto hfst
  -- the base point `v` and its distance `w` from `z a`
  have hv {m : ℕ} (hm : m ≤ n + 8) : ∀ᶠ q in l, N 0 (z (a + q.1)) ≤ r ∧ N m (z (a + q.1)) ≤ B :=
    (hfst.eventually (hzm hm)).mono fun q hq ↦ ⟨hzr hq.2.1, hq.2.2⟩
  have hw {m : ℕ} (hm : m ≤ n + 4) : (fun q : P × P × P ↦ N m (z (a + q.1) - z a)) =o[l] fun _ ↦ (1 : ℝ) :=
    ((H.sub_isBigO hN hr1 hηr hηC (hzm (by omega)) (hd _ (by omega)).first.sub_isBigO
      (hd 1 (by omega)).first.sub_isBigO).comp_tendsto hfst).trans_isLittleO hone
  -- the first derivatives at `a` and at `a + q.1`
  have hdiff := (H.hasGradeDeriv₂ (n := n + 2) hN hr1 hηr hηC (hzm (by omega)) (fun j hj ↦ (hd j (by omega)).first)
    fun j hj ↦ (hd j (by omega)).second).sub_isBigO
  have hdiff' {κ : P × P × P → P} (hκ : Tendsto (fun q ↦ (q.1, κ q)) l (𝓝 0 ×ˢ ⊤)) :
      (fun q ↦ N (n + 2) (Ψ (z (a + q.1)) (d' (a + q.1) (κ q)) - Ψ (z a) (d' a (κ q)))) =o[l] fun q ↦ ‖κ q‖ := by
    refine (hdiff.comp_tendsto hκ).trans_isLittleO ?_
    simpa only [one_mul, Function.comp_def] using hone.mul_isBigO (isBigO_refl (fun q ↦ ‖κ q‖) l)
  have hz1 {κ : P × P × P → P} (hκ : Tendsto (fun q ↦ (q.1, κ q)) l (𝓝 0 ×ˢ ⊤)) :
      (fun q ↦ N (n + 4) (Ψ (z (a + q.1)) (d' (a + q.1) (κ q)))) =O[l] fun q ↦ ‖κ q‖ := by
    have hd1 {j : ℕ} (hj : j ≤ n + 5) : (fun q ↦ M j (d' (a + q.1) (κ q))) =O[l] fun q ↦ ‖κ q‖ := by
      have h1 : (fun q ↦ ‖q.1‖ * ‖κ q‖) =O[l] fun q ↦ ‖κ q‖ := by
        simpa using hone.isBigO.mul (isBigO_refl (fun q ↦ ‖κ q‖) l)
      simpa only [sub_add_cancel] using seminorm_isBigO_add
        (((hd j (by omega)).second.sub_isBigO.comp_tendsto hκ).trans h1)
        ((hd j (by omega)).first.bound.comp_tendsto (k := κ) tendsto_top)
    exact H.inv_isBigO' (hv (by omega)) (hd1 le_rfl) (hd1 (by omega))
  have hz2 {κ : P × P × P → P} {j : ℕ} (hj : j ≤ n + 4) :
      (fun q ↦ N j (Ψ (z a) (d' a (κ q)))) =O[l] fun q ↦ ‖κ q‖ :=
    H.inv_isBigO' (B := B) (Eventually.of_forall fun _ ↦ ⟨hu, (hN.mono (by omega) _).trans hz0.2.2⟩)
      ((hd _ (by omega)).first.bound.comp_tendsto (k := κ) tendsto_top)
      ((hd _ (by omega)).first.bound.comp_tendsto (k := κ) tendsto_top)
  set ζ : P × P × P → X := fun q ↦ Ψ (z (a + q.1)) (d' (a + q.1) q.2.1) with hζ
  set ξ : P × P × P → X := fun q ↦ Ψ (z (a + q.1)) (d' (a + q.1) q.2.2) with hξ
  set g : P × P × P → Y := fun q ↦ d'' (a + q.1) q.2.1 q.2.2 - Q (z (a + q.1)) (ζ q) (ξ q) with hg
  set g₀ : P × P × P → Y := fun q ↦ d'' a q.2.1 q.2.2 - Q (z a) (Ψ (z a) (d' a q.2.1)) (Ψ (z a) (d' a q.2.2)) with hg₀
  have hζξ {j : ℕ} (hj : j ≤ n + 4) : (fun q ↦ N j (ζ q) * N j (ξ q)) =O[l] fun q ↦ ‖q.2.1‖ * ‖q.2.2‖ :=
    (seminorm_isBigO_mono hN hj (hz1 hk)).mul (seminorm_isBigO_mono hN hj (hz1 hh))
  -- the right-hand side is bounded in grade `n + 3`
  have hgO {j : ℕ} (hj : j ≤ n + 3) : (fun q ↦ M j (g q)) =O[l] fun q ↦ ‖q.2.1‖ * ‖q.2.2‖ := by
    refine seminorm_isBigO_sub ?_ (IsBigO.trans (IsBigO.of_bound (C j * (1 + B)) ?_) (hζξ (show j + 1 ≤ n + 4 by omega)))
    · simpa only [sub_add_cancel] using seminorm_isBigO_add (hd j (by omega)).cont.isBigO
        ((hd j (by omega)).second.bound.comp_tendsto (k := fun q : P × P × P ↦ q.2) tendsto_top)
    · filter_upwards [hv (show j + 1 ≤ n + 8 by omega)] with q hq
      have a1 : 0 ≤ N (j + 1) (ζ q) * N (j + 1) (ξ q) := mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
      have aC : 0 ≤ C j := zero_le_one.trans (H.one_le _)
      rw [Real.norm_of_nonneg (apply_nonneg _ _), Real.norm_of_nonneg a1, mul_assoc]
      refine (H.quad_le j _ _ _ hq.1).trans ?_
      gcongr
      exact hq.2
  -- it is continuous in grade `n + 1`
  have hgo {j : ℕ} (hj : j ≤ n + 1) : (fun q ↦ M j (g q - g₀ q)) =o[l] fun q ↦ ‖q.2.1‖ * ‖q.2.2‖ := by
    have e (q) : g q - g₀ q = (d'' (a + q.1) q.2.1 q.2.2 - d'' a q.2.1 q.2.2)
        - (Q (z (a + q.1)) (ζ q) (ξ q) - Q (z a) (ζ q) (ξ q))
        - (Q (z a) (ζ q - Ψ (z a) (d' a q.2.1)) (ξ q)
          + Q (z a) (Ψ (z a) (d' a q.2.1)) (ξ q - Ψ (z a) (d' a q.2.2))) := by
      rw [H.quad_sub_left _ _ _ _ hu, H.quad_sub_right _ _ _ _ hu]
      simp only [hg, hg₀]
      abel
    simp only [e]
    refine seminorm_isLittleO_sub (seminorm_isLittleO_sub (hd j (by omega)).cont ?_) (seminorm_isLittleO_add ?_ ?_)
    · have h1 : (fun q ↦ N (j + 1) (z (a + q.1) - z a) * (N (j + 1) (ζ q) * N (j + 1) (ξ q))) =o[l]
          fun q ↦ ‖q.2.1‖ * ‖q.2.2‖ := by
        simpa using (hw (show j + 1 ≤ n + 4 by omega)).mul_isBigO (hζξ (show j + 1 ≤ n + 4 by omega))
      refine IsBigO.trans_isLittleO (IsBigO.of_bound (C j * (1 + B + (B + B))) ?_) h1
      filter_upwards [hv (show j + 1 ≤ n + 8 by omega)] with q hq
      have e : z a + (z (a + q.1) - z a) = z (a + q.1) := by abel
      have h2 := H.quad_first j (z a) (z (a + q.1) - z a) (ζ q) (ξ q) hu (by rw [e]; exact hq.1)
      rw [e] at h2
      have b1 : N (j + 1) (z a) ≤ B := (hN.mono (by omega) _).trans hz0.2.2
      have b2 : N (j + 1) (z (a + q.1) - z a) ≤ B + B := (map_sub_le_add _ _ _).trans (add_le_add hq.2 b1)
      have a1 : 0 ≤ N (j + 1) (z (a + q.1) - z a) * (N (j + 1) (ζ q) * N (j + 1) (ξ q)) :=
        mul_nonneg (apply_nonneg _ _) (mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _))
      have aC : 0 ≤ C j := zero_le_one.trans (H.one_le _)
      rw [Real.norm_of_nonneg (apply_nonneg _ _), Real.norm_of_nonneg a1, mul_assoc]
      refine h2.trans ?_
      gcongr
    · exact (H.quad_isBigO hu _ _).trans_isLittleO (((seminorm_isBigO_mono hN (show j + 1 ≤ n + 2 by omega)
        (isBigO_refl _ _)).trans_isLittleO (hdiff' hk)).mul_isBigO (seminorm_isBigO_mono hN (by omega) (hz1 hh)))
    · exact (H.quad_isBigO hu _ _).trans_isLittleO ((hz2 (by omega)).mul_isLittleO
        ((seminorm_isBigO_mono hN (show j + 1 ≤ n + 2 by omega) (isBigO_refl _ _)).trans_isLittleO (hdiff' hh)))
  -- the change of the linearisation
  have hx : (fun q ↦ N (n + 2) (Ψ (z (a + q.1)) (g q))) =O[l] fun q ↦ ‖q.2.1‖ * ‖q.2.2‖ :=
    H.inv_isBigO' (hv (by omega)) (hgO le_rfl) (hgO (by omega))
  have hDo {j : ℕ} (hj : j ≤ n + 1) : (fun q ↦ M j (D (z (a + q.1)) (Ψ (z (a + q.1)) (g q))
      - D (z a) (Ψ (z (a + q.1)) (g q)))) =o[l] fun q ↦ ‖q.2.1‖ * ‖q.2.2‖ := by
    have w1 := hw (show j + 1 ≤ n + 4 by omega)
    have x1 := seminorm_isBigO_mono hN (show j + 1 ≤ n + 2 by omega) hx
    have h1 : (fun q ↦ M j (Q (z a) (z (a + q.1) - z a) (Ψ (z (a + q.1)) (g q)))) =o[l]
        fun q ↦ ‖q.2.1‖ * ‖q.2.2‖ :=
      (H.quad_isBigO hu _ _).trans_isLittleO (by simpa using w1.mul_isBigO x1)
    have h2 : (fun q ↦ M j (D (z (a + q.1)) (Ψ (z (a + q.1)) (g q)) - D (z a) (Ψ (z (a + q.1)) (g q))
        - Q (z a) (z (a + q.1) - z a) (Ψ (z (a + q.1)) (g q)))) =o[l] fun q ↦ ‖q.2.1‖ * ‖q.2.2‖ := by
      have h3 : (fun q ↦ N (j + 1) (z (a + q.1) - z a) ^ 2 * N (j + 1) (Ψ (z (a + q.1)) (g q))) =o[l]
          fun q ↦ ‖q.2.1‖ * ‖q.2.2‖ := by
        simpa [sq] using (w1.mul_isBigO w1.isBigO).mul_isBigO x1
      refine IsBigO.trans_isLittleO (IsBigO.of_bound (C j * (1 + B + (B + B))) ?_) h3
      filter_upwards [hv (show j + 1 ≤ n + 8 by omega)] with q hq
      have e : z a + (z (a + q.1) - z a) = z (a + q.1) := by abel
      have h4 := H.deriv_second j (z a) (z (a + q.1) - z a) (Ψ (z (a + q.1)) (g q)) hu (by rw [e]; exact hq.1)
      rw [e] at h4
      have b1 : N (j + 1) (z a) ≤ B := (hN.mono (by omega) _).trans hz0.2.2
      have b2 : N (j + 1) (z (a + q.1) - z a) ≤ B + B := (map_sub_le_add _ _ _).trans (add_le_add hq.2 b1)
      have a1 : 0 ≤ N (j + 1) (z (a + q.1) - z a) ^ 2 * N (j + 1) (Ψ (z (a + q.1)) (g q)) :=
        mul_nonneg (sq_nonneg _) (apply_nonneg _ _)
      have aC : 0 ≤ C j := zero_le_one.trans (H.one_le _)
      rw [Real.norm_of_nonneg (apply_nonneg _ _), Real.norm_of_nonneg a1, mul_assoc]
      refine h4.trans ?_
      gcongr
    simpa only [sub_add_cancel] using seminorm_isLittleO_add h2 h1
  refine (H.inv_isLittleO (B := B) (Eventually.of_forall fun _ ↦ ⟨hu, (hN.mono (by omega) _).trans hz0.2.2⟩)
    (seminorm_isLittleO_sub (hgo le_rfl) (hDo le_rfl))
    (seminorm_isLittleO_sub (hgo (by omega)) (hDo (by omega)))).congr' ?_ EventuallyEq.rfl
  filter_upwards [hv (show 0 ≤ n + 8 by omega)] with q hq
  have e : g q - g₀ q - (D (z (a + q.1)) (Ψ (z (a + q.1)) (g q)) - D (z a) (Ψ (z (a + q.1)) (g q))) =
      D (z a) (Ψ (z (a + q.1)) (g q)) - g₀ q := by rw [H.right_inv _ _ hq.1]; abel
  rw [e, H.inv_sub hu, H.left_inv _ _ hu]

/-- **The solution is `C²` in the parameter** (node N3). The numbers `η` and `δ` depend only on the constants. The data are
`C²` in every grade on an open set of a normed space, and small there. Then the solutions in the ball `N 2 u ≤ η` are `C²` in
every grade. Their derivatives are linear and bilinear maps and solve the differentiated equations. -/
theorem inverse_c2 {C : ℕ → ℝ} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ η > 0, ∃ δ > 0, ∀ {X Y P : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] [NormedAddCommGroup P]
      [NormedSpace ℝ P] {N : ℕ → Seminorm ℝ X} {M : ℕ → Seminorm ℝ Y} {Φ : X → Y} {D : X → X → Y} {Q : X → X → X → Y}
      {Ψ : X → Y → X} {S : ℝ → X → X},
      IsGraded N → IsGradedComplete N → IsGraded M → IsSmoothTameProblem C r N M Φ D Q Ψ S →
      ∀ {U : Set P} {d : P → Y} {d' : P → P →ₗ[ℝ] Y} {d'' : P → P →ₗ[ℝ] P →ₗ[ℝ] Y}, IsOpen U →
      (∀ b ∈ U, M 1 (d b - Φ 0) ≤ δ ∧ M 24 (d b - Φ 0) ≤ 1) → (∀ n, ∀ a ∈ U, IsGradeC2 (M n) d d' d'' a) →
      ∃ (z : P → X) (z' : P → P →ₗ[ℝ] X) (z'' : P → P →ₗ[ℝ] P →ₗ[ℝ] X),
        (∀ b ∈ U, Φ (z b) = d b ∧ N 2 (z b) ≤ η ∧ ∀ u, N 2 u ≤ η → Φ u = d b → u = z b) ∧
        (∀ b ∈ U, ∀ h, D (z b) (z' b h) = d' b h) ∧
        (∀ b ∈ U, ∀ k h, D (z b) (z'' b k h) + Q (z b) (z' b k) (z' b h) = d'' b k h) ∧
        ∀ n, ∀ a ∈ U, IsGradeC2 (N n) z z' z'' a := by
  classical
  obtain ⟨η, hη, δ, hδ, B, h⟩ := inverse_dependence hr hr1
  refine ⟨η, hη, δ, hδ, ?_⟩
  intro X Y P _ _ _ _ _ _ N M Φ D Q Ψ S hN hNc hM H U d d' d'' hU hs hd
  obtain ⟨hηr, hηC, hinj, hex, -⟩ := h hN hNc hM H.toIsTameProblem
  -- the solution, continued by zero outside `U`
  have hex' (b : P) : ∃ u, N 2 u ≤ η ∧ (b ∈ U → Φ u = d b ∧ ∀ n, N n u ≤ B n * (1 + M (n + 10) (d b - Φ 0))) := by
    by_cases hb : b ∈ U
    · obtain ⟨u, h1, h2, h3⟩ := hex (d b) (hs b hb).1 (hs b hb).2
      exact ⟨u, h2, fun _ ↦ ⟨h1, h3⟩⟩
    · exact ⟨0, by rw [map_zero]; exact hη.le, fun h ↦ absurd h hb⟩
  choose z hz2 hz using hex'
  have hu (b : P) : N 0 (z b) ≤ r := (hN.mono (Nat.zero_le 2) _).trans ((hz2 b).trans hηr)
  let inv (b : P) : Y →ₗ[ℝ] X := (H.inv_linear (hu b)).mk' _
  let z' (b : P) : P →ₗ[ℝ] X := inv b ∘ₗ d' b
  let quad (b : P) : X →ₗ[ℝ] X →ₗ[ℝ] Y := LinearMap.mk₂ ℝ (Q (z b))
    (fun x y w ↦ (H.quad_linear_left _ w (hu b)).map_add x y) (fun c x w ↦ (H.quad_linear_left _ w (hu b)).map_smul c x)
    (fun w x y ↦ (H.quad_linear_right _ w (hu b)).map_add x y) (fun c w x ↦ (H.quad_linear_right _ w (hu b)).map_smul c x)
  let z'' (b : P) : P →ₗ[ℝ] P →ₗ[ℝ] X := (d'' b - (quad b).compl₁₂ (z' b) (z' b)).compr₂ (inv b)
  refine ⟨z, z', z'', fun b hb ↦ ⟨(hz b hb).1, hz2 b, fun u hu hud ↦ hinj u (z b) hu (hz2 b) (hud.trans (hz b hb).1.symm)⟩,
    fun b _ h ↦ H.right_inv _ _ (hu b), fun b _ k h ↦ ?_, fun n a ha ↦ ?_⟩
  · have e : D (z b) (z'' b k h) = d'' b k h - Q (z b) (z' b k) (z' b h) := H.right_inv _ _ (hu b)
    rw [e, sub_add_cancel]
  -- near `a` the data are bounded in grade `n + 18`, hence the solutions in grade `n + 8`
  have hUa : ∀ᶠ h in 𝓝 (0 : P), a + h ∈ U := by
    have : Tendsto (fun h : P ↦ a + h) (𝓝 0) (𝓝 a) := by simpa using (continuous_const_add a).tendsto 0
    exact this.eventually (hU.mem_nhds ha)
  have hsmall : ∀ᶠ h in 𝓝 (0 : P), M (n + 18) (d (a + h) - d a) ≤ 1 :=
    ((isLittleO_one_iff ℝ).1 ((hd (n + 18) a ha).first.sub_isBigO.trans_isLittleO norm_isLittleO_one)).eventually_le_const
      one_pos
  refine H.hasGradeC2Bounds hN hr1 hηr hηC (B := |B (n + 8)| * (1 + (1 + M (n + 18) (d a - Φ 0)))) ?_ fun j _ ↦ hd j a ha
  filter_upwards [hUa, hsmall] with h hhU hh
  refine ⟨(hz _ hhU).1, hz2 _, ((hz _ hhU).2 (n + 8)).trans ?_⟩
  have h1 : M (n + 18) (d (a + h) - Φ 0) ≤ 1 + M (n + 18) (d a - Φ 0) := by
    have e : d (a + h) - Φ 0 = (d (a + h) - d a) + (d a - Φ 0) := by abel
    rw [e]
    exact (map_add_le_add _ _ _).trans (by gcongr)
  have h2 : 0 ≤ M (n + 18) (d (a + h) - Φ 0) := apply_nonneg _ _
  gcongr
  exact le_abs_self _

end GPFilament.NashMoser
