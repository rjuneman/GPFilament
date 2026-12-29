/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FamilySolveRescale

/-! # Smooth slow graphs with varying initial data -/

@[expose] public noncomputable section

open Set Function BigOperators
open scoped ContDiff Matrix

namespace GPFilament.SeedCurve

open CurveMap CurveStep PhaseKernel ModulationTime

local notation "State" => CurveStep.State
local notation:74 v:74 " ×ₑ " v':75 => WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp v')

/-- Solve the forced equation on a second parameter domain, using the same pointwise solution operator. -/
theorem solve_slow_family_pull {L T R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T) {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, State)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ c, |c| ≤ c₀ → IsBackgroundPath L T R 𝔞 δ c b) (hflow : ∀ t ∈ Icc 0 T, ∀ s, (b t).c' s = deriv (b t).c s ×ₑ deriv (deriv (b t).c) s) :
    ∃ d > 0, ∃ a₀ > 0, ∃ (l : ℕ → ℕ) (C : ℕ → ℝ → ℝ), (∀ n, Monotone (C n) ∧ ∀ G, 0 ≤ C n G) ∧ ∀ {δ c : ℝ}, 0 < δ → δ ≤ d → |c| ≤ c₀ →
      ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {V : Set P} {g : ℝ → P → State}, IsOpen V → Convex ℝ V → (∀ p ∈ V, Periodic (g · p) L ∧ ∀ s, (g s p).2 = (g 0 p).2) →
        (∀ n, ∃ B, IsBoundedFamily n (fun _ ↦ B) V g) → (∀ p ∈ V, ∀ k ≤ 520, ∀ s, ‖iteratedDeriv k (g · p) s‖ ≤ a₀) →
          ∃ u₀ : ℝ → ℝ × P → State, (∀ p ∈ V, SolvedStateFrom T δ c 𝔾 b (g · p) (fun s t ↦ u₀ s (t, p)) 0) ∧ (∀ n, ∃ B, IsBoundedFamily n (fun _ ↦ B) (Icc 0 T ×ˢ V) u₀) ∧
            (∀ n G, 0 ≤ G → IsBoundedFamily (l n) (fun _ ↦ G) V g → IsBoundedFamily n (fun _ ↦ C n G * (δ + G)) (Icc 0 T ×ˢ V) u₀) ∧
            (∃ v : ℝ → ℝ → State, ∀ n G, 0 ≤ G → IsBoundedFamily (l n) (fun _ ↦ G) V g → IsBoundedFamily n (fun _ ↦ C n G * G) (Icc 0 T ×ˢ V) (u₀ - fun s q ↦ v s q.1)) ∧
            ∀ {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {W : Set Q} {A : Q → P}
              {F : ℝ → ℝ × Q → State}, IsOpen W → Convex ℝ W → MapsTo A W V →
              (∀ n, ∃ B, IsBoundedFamily n (fun _ ↦ B) W (fun s q ↦ g s (A q))) →
              (∀ q ∈ W, PeriodicState L T fun s t ↦ F s (t,q)) →
              (∀ n, ∃ B, IsBoundedFamily n (fun _ ↦ B) (Icc 0 T ×ˢ W) F) →
              (∀ q ∈ W, JetBound 520 (Slab T) (uncurry fun s t ↦ F s (t,q)) a₀) →
                ∃ u : ℝ → ℝ × Q → State,
                  (∀ q ∈ W, SolvedStateFrom T δ c 𝔾 b (fun s ↦ g s (A q))
                    (fun s t ↦ u s (t,q)) (fun s t ↦ F s (t,q))) ∧
                  (∀ n, ∃ B, IsBoundedFamily n (fun _ ↦ B) (Icc 0 T ×ˢ W) u) ∧
                  ∀ n G B, 0 ≤ G → 0 ≤ B → B ≤ 1 →
                    IsBoundedFamily (l n) (fun _ ↦ G) W (fun s q ↦ g s (A q)) →
                    IsBoundedFamily (l n) (fun _ ↦ B) (Icc 0 T ×ˢ W) F →
                    IsBoundedFamily n (fun _ ↦ C n G * B) (Icc 0 T ×ˢ W)
                      (u - fun s q ↦ u₀ s (q.1,A q.2)) := by
  obtain ⟨d,hd,a,ha,lS,H,K,hH,hK,hSolve⟩ := family_solution_operator hT h𝔾 hb hflow
  let a₀ := a/2
  have ha₀ : 0 < a₀ := half_pos ha
  have h2a : 2*a₀ = a := by dsimp [a₀]; ring
  let l (n : ℕ) := max 520 (lS (n+1))
  let D (n i : ℕ) : ℝ := 2 * (2:ℝ)^(lS (n+1)) * (a₀ + i + 1)
  let A (n : ℕ) (G : ℝ) := ∑ i ∈ Finset.range (⌈G⌉₊+1), H (n+1) (D n i)
  let C (n : ℕ) (G : ℝ) := K n + A n G / a₀
  have hA (n : ℕ) (G : ℝ) : 0 ≤ A n G := Finset.sum_nonneg fun i _ ↦ hH _ _
  have hC (n : ℕ) (G : ℝ) : 0 ≤ C n G := add_nonneg (hK n) (div_nonneg (hA n G) ha₀.le)
  have hMono (n : ℕ) : Monotone (C n) := by
    intro G G' hGG'
    change K n + A n G / a₀ ≤ K n + A n G' / a₀
    apply add_le_add_right
    apply div_le_div_of_nonneg_right _ ha₀.le
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ (Nat.ceil_mono hGG')))
      (fun i _ _ ↦ hH _ _)
  refine ⟨d,hd,a₀,ha₀,l,C,fun n ↦ ⟨hMono n,hC n⟩,?_⟩
  intro δ c hδ hδd hc
  obtain ⟨Z,hZ0,hZ⟩ := hSolve hδ hδd hc
  intro P _ _ V g hV hv hpg hbg hsg
  have hV' := hV.uniqueDiffOn (𝕜 := ℝ)
  have ho : IsOpen (V ×ˢ scaleInterval) := hV.prod scaleInterval_open
  have hconv : Convex ℝ (V ×ˢ scaleInterval) := hv.prod scaleInterval_convex
  have hzero := unit_subset_scaleInterval (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
  let v (s : ℝ) (q : ℝ × P) := state (Z 0) s q.1
  let uD {X : Type} (E : X → graphSpace L T × initialSpace L) (s : ℝ) (q : ℝ × X) :=
    state (Z (E q.2)) s q.1
  let hg := make_initialFamily (L := L) hT ha₀.le hpg hbg hsg
  obtain ⟨E₀,hE₀,hSol₀,hAll₀,_⟩ := hZ hV hv (forcingFamily_zero L T V ha.le)
    (hg.enlarge (by rw [← h2a]; linarith))
  have gap {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {W : Set X}
      (hW : IsOpen W) (hWc : Convex ℝ W) (n : ℕ) (G B : ℝ) (hB : 0 ≤ B)
      {f : ℝ → ℝ × (X × ℝ) → State} {u w : ℝ → ℝ × X → State}
      (hf : IsBoundedFamily (n+1) (fun _ ↦ H (n+1) (D n ⌈G⌉₊))
        (Icc 0 T ×ˢ (W ×ˢ scaleInterval)) f)
      (h₁ : ∀ s q, q ∈ Icc 0 T ×ˢ W → f s (q.1,q.2,scaleEndpoint a₀ B) = u s q)
      (h₀ : ∀ s q, q ∈ Icc 0 T ×ˢ W → f s (q.1,q.2,0) = w s q) :
      IsBoundedFamily n (fun _ ↦ C n G * B) (Icc 0 T ×ˢ W) (u - w) := by
    have hsum : H (n+1) (D n ⌈G⌉₊) ≤ A n G :=
      Finset.single_le_sum (f := fun i ↦ H (n+1) (D n i)) (fun i _ ↦ hH _ _)
        (Finset.mem_range.mpr (Nat.lt_succ_self _))
    have h := slabFamily_slice_difference hT hW hWc (hH _ _) (scaleEndpoint_mem ha₀ hB) hf
    have hc' : A n G / a₀ ≤ C n G := by dsimp [C]; linarith [hK n]
    have hm : H (n+1) (D n ⌈G⌉₊) * scaleEndpoint a₀ B ≤ C n G * B := calc
      _ ≤ A n G * (B/a₀) := mul_le_mul hsum (scaleEndpoint_le _ _)
        (scaleEndpoint_mem ha₀ hB).1 (hA _ _)
      _ = (A n G/a₀)*B := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc' hB
    exact familyBound_congr (familyBound_mono h le_rfl hm) (fun s q hq ↦ by
      change u s q - w s q = _
      rw [h₁ s q hq,h₀ s q hq])
  have scaled_size (n : ℕ) (G B : ℝ) (hB : 0 ≤ B)
      (hB' : B ≤ (⌈G⌉₊ : ℝ) + 1) :
      2 * (2:ℝ)^(lS (n+1)) * (|(scaleEndpoint a₀ B)⁻¹| * B) ≤ D n ⌈G⌉₊ := by
    unfold D
    apply mul_le_mul_of_nonneg_left ((scale_joint ha₀ hB).trans ?_) (by positivity)
    linarith
  have lifted_size (n : ℕ) (G : ℝ) (hG : 0 ≤ G) : G ≤ D n ⌈G⌉₊ := by
    have hpow : 1 ≤ (2:ℝ)^(lS (n+1)) := one_le_pow₀ (by norm_num)
    have hD₁ : 1 ≤ 2 * (2:ℝ)^(lS (n+1)) := by linarith
    have hceil := Nat.le_ceil G
    have hsum : G ≤ a₀ + (⌈G⌉₊ : ℝ) + 1 := by linarith
    exact hsum.trans (le_mul_of_one_le_left (hG.trans hsum) hD₁)
  have u₀Gap (n : ℕ) (G : ℝ) (hG : 0 ≤ G) (hGJ : IsBoundedFamily (l n) (fun _ ↦ G) V g) :
      IsBoundedFamily n (fun _ ↦ C n G * G) (Icc 0 T ×ˢ V) (uD E₀ - v) := by
    let q := scaleEndpoint a₀ G
    have hq := unit_subset_scaleInterval (scaleEndpoint_mem ha₀ hG)
    let g' (s : ℝ) (p : P × ℝ) := (p.2 * q⁻¹) • g s p.1
    have hg' : InitialFamily L T a (V ×ˢ scaleInterval) g' := by
      rw [← h2a]
      exact hg.scale hT hV ha₀ hG (familyBound_mono hGJ (le_max_left _ _) le_rfl)
    obtain ⟨E,hE,_,_,hBound⟩ := hZ ho hconv (forcingFamily_zero L T _ ha.le) hg'
    have hD : 0 ≤ D n ⌈G⌉₊ := hG.trans (lifted_size n G hG)
    have hF := familyBound_mono (familyBound_zero (E := State) (Icc 0 T ×ˢ (V ×ˢ scaleInterval))
      (lS (n+1))) le_rfl hD
    have hG' := familyBound_scale hV' hG q⁻¹
      (familyBound_mono hGJ (le_max_right _ _) le_rfl)
    have hf := hBound (n+1) _ hD hF (familyBound_mono hG' le_rfl
      (scaled_size n G G hG (by linarith [Nat.le_ceil G])))
    have h₁ (p : P) (hp : p ∈ V) : E (p,q) = E₀ p := by
      apply family_data_ext
      · intro s t ht
        rw [(hE (p,q) ⟨hp,hq⟩ s).1 t ht,(hE₀ p hp s).1 t ht]
        rfl
      · intro s
        rw [(hE (p,q) ⟨hp,hq⟩ s).2,(hE₀ p hp s).2]
        exact scale_endpoint_value ha₀ hG hGJ hp s
    have h₀ (p : P) (hp : p ∈ V) : E (p,0) = 0 := by
      apply family_data_ext
      · intro s t ht
        rw [(hE (p,0) ⟨hp,hzero⟩ s).1 t ht]
        exact (family_data_zero (L := L) (T := T) s t).1.symm
      · intro s
        rw [(hE (p,0) ⟨hp,hzero⟩ s).2]
        exact (by simp [g'] : g' s (p,0) = 0).trans
          (family_data_zero (L := L) (T := T) s 0).2.symm
    exact gap hV hv n G G hG hf
      (u := uD E₀) (w := v)
      (fun s x hx ↦ by change state (Z (E (x.2,q))) s x.1 = _; rw [h₁ _ hx.2])
      (fun s x hx ↦ by change state (Z (E (x.2,0))) s x.1 = _; rw [h₀ _ hx.2])
  have u₀Bound (n : ℕ) (G : ℝ) (hG : 0 ≤ G) (hGJ : IsBoundedFamily (l n) (fun _ ↦ G) V g) :
      IsBoundedFamily n (fun _ ↦ C n G * (δ+G)) (Icc 0 T ×ˢ V) (uD E₀) := by
    have hΔ := u₀Gap n G hG hGJ
    have hv' : IsBoundedFamily n (fun _ ↦ C n G * δ) (Icc 0 T ×ˢ V) v := by
      refine familyBound_mono (state_ignoring_parameter hT hV (hZ0 n)) le_rfl ?_
      exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [div_nonneg (hA n G) ha₀.le]) hδ.le
    have hu := familyBound_add ((uniqueDiffOn_Icc hT).prod hV') (mul_nonneg (hC n G) hG)
      (mul_nonneg (hC n G) hδ.le) hΔ hv'
    rw [← mul_add, add_comm G δ] at hu
    exact familyBound_congr hu (fun s x _ ↦ (sub_add_cancel (uD E₀ s x) (v s x)).symm)
  refine ⟨uD E₀,hSol₀,hAll₀,u₀Bound,⟨state (Z 0),u₀Gap⟩,?_⟩
  intro Q _ _ W A F hW hWc hMap hgb hFp hFb hFs
  have hW' := hW.uniqueDiffOn (𝕜 := ℝ)
  have hoW := hW.prod scaleInterval_open
  have hconvW := hWc.prod scaleInterval_convex
  let hgW := make_initialFamily (L := L) hT ha₀.le (fun q hq ↦ hpg (A q) (hMap hq)) hgb
    (fun q hq ↦ hsg (A q) (hMap hq))
  let hF : ForcingFamily L T a₀ W F := ⟨hFp,hFb,hFs⟩
  obtain ⟨E,hE,hSol,hAll,_⟩ := hZ hW hWc (hF.enlarge (by rw [← h2a]; linarith))
    (hgW.enlarge (by rw [← h2a]; linarith))
  refine ⟨uD E,hSol,hAll,?_⟩
  intro n G B hG hB hB₁ hGJ hFJ
  let q := scaleEndpoint a₀ B
  have hq := unit_subset_scaleInterval (scaleEndpoint_mem ha₀ hB)
  let F' (s : ℝ) (p : ℝ × (Q × ℝ)) := (p.2.2 * q⁻¹) • F s (p.1,p.2.1)
  have hF' : ForcingFamily L T a (W ×ˢ scaleInterval) F' := by
    rw [← h2a]
    exact hF.scale hT hW ha₀ hB (familyBound_mono hFJ (le_max_left _ _) le_rfl)
  obtain ⟨E',hE',_,_,hBound⟩ := hZ hoW hconvW hF'
    ((hgW.adjoin hW').enlarge (by rw [← h2a]; linarith))
  have hD := hG.trans (lifted_size n G hG)
  have hFbound := slabFamily_scale hT hW' hB q⁻¹ (familyBound_mono hFJ (le_max_right _ _) le_rfl)
  have hGbound := familyBound_adjoin hW' hG (familyBound_mono hGJ (le_max_right _ _) le_rfl)
  have hf := hBound (n+1) _ hD
    (familyBound_mono hFbound le_rfl (scaled_size n G B hB
      (hB₁.trans (by have h : (0 : ℝ) ≤ (⌈G⌉₊ : ℕ) := Nat.cast_nonneg _; linarith))))
    (familyBound_mono hGbound le_rfl (lifted_size n G hG))
  have h₁ (p : Q) (hp : p ∈ W) : E' (p,q) = E p := by
    apply family_data_ext
    · intro s t ht
      rw [(hE' (p,q) ⟨hp,hq⟩ s).1 t ht,(hE p hp s).1 t ht]
      exact scale_endpoint_value ha₀ hB hFJ ⟨ht,hp⟩ s
    · intro s
      rw [(hE' (p,q) ⟨hp,hq⟩ s).2,(hE p hp s).2]
  have h₀ (p : Q) (hp : p ∈ W) : E' (p,0) = E₀ (A p) := by
    apply family_data_ext
    · intro s t ht
      rw [(hE' (p,0) ⟨hp,hzero⟩ s).1 t ht,(hE₀ (A p) (hMap hp) s).1 t ht]
      simp [F']
    · intro s
      rw [(hE' (p,0) ⟨hp,hzero⟩ s).2,(hE₀ (A p) (hMap hp) s).2]
  exact gap hW hWc n G B hB hf (u := uD E) (w := fun s x ↦ uD E₀ s (x.1,A x.2))
    (fun s x hx ↦ by change state (Z (E' (x.2,q))) s x.1 = _; rw [h₁ _ hx.2])
    (fun s x hx ↦ by change state (Z (E' (x.2,0))) s x.1 = _; rw [h₀ _ hx.2])

/-- A11, the seed: families of slow graphs over one background, with an initial graph `g` that depends on a parameter in the open convex set `V`. The graphs `u₀` solve the curve equation, the graphs `u` solve
it with a forcing `F` and the same initial graph. Up to a term of the size of the initial graph `u₀` does not depend on the parameter. The forcing and the initial graph are small in finitely many derivatives; a bound `G` of further derivatives of `g` enters the constants. The
difference is linear in the size `B` of the forcing, with all derivatives in the parameter. -/
theorem solve_slow_family {L T R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T) {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, State)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ c, |c| ≤ c₀ → IsBackgroundPath L T R 𝔞 δ c b) (hflow : ∀ t ∈ Icc 0 T, ∀ s, (b t).c' s = deriv (b t).c s ×ₑ deriv (deriv (b t).c) s) :
    ∃ d > 0, ∃ a₀ > 0, ∃ (l : ℕ → ℕ) (C : ℕ → ℝ → ℝ), (∀ n, Monotone (C n) ∧ ∀ G, 0 ≤ C n G) ∧ ∀ {δ c : ℝ}, 0 < δ → δ ≤ d → |c| ≤ c₀ →
      ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {V : Set P} {g : ℝ → P → State}, IsOpen V → Convex ℝ V → (∀ p ∈ V, Periodic (g · p) L ∧ ∀ s, (g s p).2 = (g 0 p).2) →
        (∀ n, ∃ B, IsBoundedFamily n (fun _ ↦ B) V g) → (∀ p ∈ V, ∀ k ≤ 520, ∀ s, ‖iteratedDeriv k (g · p) s‖ ≤ a₀) →
          ∃ u₀ : ℝ → ℝ × P → State, (∀ p ∈ V, SolvedStateFrom T δ c 𝔾 b (g · p) (fun s t ↦ u₀ s (t, p)) 0) ∧ (∀ n, ∃ B, IsBoundedFamily n (fun _ ↦ B) (Icc 0 T ×ˢ V) u₀) ∧
            (∀ n G, 0 ≤ G → IsBoundedFamily (l n) (fun _ ↦ G) V g → IsBoundedFamily n (fun _ ↦ C n G * (δ + G)) (Icc 0 T ×ˢ V) u₀) ∧
            (∃ v : ℝ → ℝ → State, ∀ n G, 0 ≤ G → IsBoundedFamily (l n) (fun _ ↦ G) V g → IsBoundedFamily n (fun _ ↦ C n G * G) (Icc 0 T ×ˢ V) (u₀ - fun s q ↦ v s q.1)) ∧
            ∀ {F : ℝ → ℝ × P → State}, (∀ p ∈ V, PeriodicState L T fun s t ↦ F s (t, p)) → (∀ n, ∃ B, IsBoundedFamily n (fun _ ↦ B) (Icc 0 T ×ˢ V) F) →
              (∀ p ∈ V, JetBound 520 (Slab T) (uncurry fun s t ↦ F s (t, p)) a₀) →
                ∃ u : ℝ → ℝ × P → State, (∀ p ∈ V, SolvedStateFrom T δ c 𝔾 b (g · p) (fun s t ↦ u s (t, p)) (fun s t ↦ F s (t, p))) ∧ (∀ n, ∃ B, IsBoundedFamily n (fun _ ↦ B) (Icc 0 T ×ˢ V) u) ∧
                  ∀ n G B, 0 ≤ G → 0 ≤ B → B ≤ 1 → IsBoundedFamily (l n) (fun _ ↦ G) V g → IsBoundedFamily (l n) (fun _ ↦ B) (Icc 0 T ×ˢ V) F →
                    IsBoundedFamily n (fun _ ↦ C n G * (δ + G + B)) (Icc 0 T ×ˢ V) u ∧ IsBoundedFamily n (fun _ ↦ C n G * B) (Icc 0 T ×ˢ V) (u - u₀) := by
  obtain ⟨d,hd,a,ha,l,C,hC,hSolve⟩ := solve_slow_family_pull hT h𝔾 hb hflow
  refine ⟨d,hd,a,ha,l,C,hC,?_⟩
  intro δ c hδ hδd hc P _ _ V g hV hv hpg hbg hsg
  obtain ⟨u₀,hSol,hAll,hBound,hGap,hForce⟩ := hSolve hδ hδd hc hV hv hpg hbg hsg
  refine ⟨u₀,hSol,hAll,hBound,hGap,?_⟩
  intro F hFp hFb hFs
  obtain ⟨u,hu,huAll,hDiff⟩ := hForce hV hv (mapsTo_id V) hbg hFp hFb hFs
  refine ⟨u,hu,huAll,?_⟩
  intro n G B hG hB hB₁ hg hF
  have hΔ := hDiff n G B hG hB hB₁ hg hF
  have huB := familyBound_add ((uniqueDiffOn_Icc hT).prod (hV.uniqueDiffOn))
    (mul_nonneg ((hC n).2 G) hB) (mul_nonneg ((hC n).2 G) (add_nonneg hδ.le hG)) hΔ
    (hBound n G hG hg)
  rw [← mul_add, add_comm B (δ+G)] at huB
  exact ⟨familyBound_congr huB (fun s x _ ↦ (sub_add_cancel (u s x) (u₀ s x)).symm),hΔ⟩

end GPFilament.SeedCurve
