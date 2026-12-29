/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CurveMap
public import GPFilament.NashMoser.Smooth

/-! # The uniform tame problem and forced families from a linear inverse -/

@[expose] public noncomputable section

open Set BigOperators
open scoped InnerProductSpace Matrix

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation:74 v:74 " ×ₑ " w:75 => WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp w)

/-- The conclusion of C10 (Proposition 4.8): the derivative of the curve map has a tame inverse on a ball in the lowest grade. The ball and the constants
do not depend on `δ` and `𝔠`; the derivative need only be given on a smaller ball. -/
def HasLinearInverse {L T : ℝ} [Fact (0 < L)] (hT : 0 < T) (𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ))
    (b : ℝ → Background) (c₀ : ℝ) : Prop :=
    ∃ r > 0, ∃ δ₀ > 0, ∃ C : ℕ → ℝ, ∀ {δ 𝔠 r' : ℝ} {M : ℕ → Seminorm ℝ (graphSpace L T × initialSpace L)}
      {D : graphSpace L T → graphSpace L T → graphSpace L T × initialSpace L}, r' ≤ r → 0 < δ → δ ≤ δ₀ → |𝔠| ≤ c₀ → IsDataSeminorm Fact.out hT M →
      IsCurveDerivative hT 𝔾 δ 𝔠 r' b D → ∀ z, graphSeminorm Fact.out hT 0 z ≤ r' → ∀ d, ∃ w, D z w = d ∧
        (∀ w', D z w' = d → w' = w) ∧ ∀ n, graphSeminorm Fact.out hT n w ≤ C n * (M (n + 1) d + (1 + graphSeminorm Fact.out hT (n + 1) z) * M 1 d)

/-- C11 from C10: the curve equation is a smooth tame problem, with constants and a low ball that do not depend on `ε`. -/
theorem uniform_nash_moser_of_inverse {L T R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T) {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T R 𝔞 δ 𝔠 b)
    (hinv : HasLinearInverse hT 𝔾 b c₀) :
    ∃ M : ℕ → Seminorm ℝ (graphSpace L T × initialSpace L), IsDataSeminorm Fact.out hT M ∧
      NashMoser.IsGraded (graphSeminorm (L := L) Fact.out hT) ∧ NashMoser.IsGradedComplete (graphSeminorm (L := L) Fact.out hT) ∧ NashMoser.IsGraded (X := graphSpace L T × initialSpace L) M ∧
      ∃ r > 0, r ≤ 1 ∧ ∃ δ₀ > 0, ∃ C : ℕ → ℝ, ∀ {δ 𝔠 : ℝ}, 0 < δ → δ ≤ δ₀ → |𝔠| ≤ c₀ →
        ∃ Φ D Q Ψ S, NashMoser.IsSmoothTameProblem (Y := graphSpace L T × initialSpace L) C r (graphSeminorm (L := L) Fact.out hT) M Φ D Q Ψ S ∧
          IsCurveMap hT 𝔾 δ 𝔠 r b Φ ∧ IsCurveDerivative hT 𝔾 δ 𝔠 r b D := by
  classical
  obtain ⟨M, hM, hN, hNc, hMg, a, ha, ha₁, A, hA⟩ := curve_map_tame hT h𝔾 hb
  obtain ⟨b₀, hb₀, d₀, hd₀, B, hB⟩ := hinv
  obtain ⟨S, E, hS⟩ := graph_smoothing (L := L) Fact.out hT
  let r := min a b₀
  let d := min 1 d₀
  let K (n : ℕ) := 1 + |A n| + |B n| + |E n|
  let C (n : ℕ) := ∑ j ∈ Finset.range (n+1), K j
  have hK (n : ℕ) : 0 ≤ K n := by dsimp [K]; positivity
  have hKC (n : ℕ) : K n ≤ C n :=
    Finset.single_le_sum (fun j _ ↦ hK j) (Finset.mem_range.mpr (Nat.lt_succ_self _))
  have hAC (n : ℕ) : A n ≤ C n :=
    (show A n ≤ K n by dsimp [K]; linarith [le_abs_self (A n), abs_nonneg (B n), abs_nonneg (E n)]).trans (hKC n)
  have hBC (n : ℕ) : B n ≤ C n :=
    (show B n ≤ K n by dsimp [K]; linarith [abs_nonneg (A n), le_abs_self (B n), abs_nonneg (E n)]).trans (hKC n)
  have hEC (n : ℕ) : E n ≤ C n :=
    (show E n ≤ K n by dsimp [K]; linarith [abs_nonneg (A n), abs_nonneg (B n), le_abs_self (E n)]).trans (hKC n)
  have hCmono : Monotone C := fun _ _ hab ↦ Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset_range.mpr (Nat.succ_le_succ hab)) (fun j _ _ ↦ hK j)
  have hra : r ≤ a := min_le_left _ _
  have hrb : r ≤ b₀ := min_le_right _ _
  refine ⟨M, hM, hN, hNc, hMg, r, lt_min ha hb₀, hra.trans ha₁, d,
    lt_min zero_lt_one hd₀, C, ?_⟩
  intro δ 𝔠 hδ hδd h𝔠
  have hδ₁ : δ ≤ 1 := hδd.trans (min_le_left _ _)
  obtain ⟨Φ, D, Q, hTame, hΦ, hD⟩ := hA δ ⟨hδ.le,hδ₁⟩ 𝔠 h𝔠
  have hD' : IsCurveDerivative hT 𝔾 δ 𝔠 r b D := fun z w hz ↦ hD z w (hz.trans hra)
  let N := graphSeminorm (L := L) Fact.out hT
  have hsol (z : graphSpace L T) (hz : N 0 z ≤ r) (y : graphSpace L T × initialSpace L) :=
    hB hrb hδ (hδd.trans (min_le_right _ _)) h𝔠 hM hD' z hz y
  choose w hw huniq hbound using hsol
  let Ψ (z : graphSpace L T) (y : graphSpace L T × initialSpace L) :=
    if hz : N 0 z ≤ r then w z hz y else 0
  have hΨ z y (hz : N 0 z ≤ r) : Ψ z y = w z hz y := dite_eq_left hz
  have hTame' : NashMoser.IsSmoothTameProblem C r N M Φ D Q Ψ S :=
    hTame.smoothTameProblem hAC hCmono hra
      (fun z y hz ↦ (congrArg (D z) (hΨ z y hz)).trans (hw z hz y))
      (fun z v hz ↦ (hΨ z (D z v) hz).trans (huniq z hz (D z v) v rfl).symm)
      (fun n z y hz ↦ by
        rw [hΨ z y hz]
        exact (hbound z hz y n).trans (mul_le_mul_of_nonneg_right (hBC n) (by positivity)))
      (fun θ a b v hθ hab hb ↦ (hS θ a b v hθ hab hb).1.trans
        (mul_le_mul_of_nonneg_right (hEC b) (by positivity)))
      (fun θ a b v hθ hab hb ↦ (hS θ a b v hθ hab hb).2.trans
        (mul_le_mul_of_nonneg_right (hEC b) (apply_nonneg (N b) v)))
  exact ⟨Φ, D, Q, Ψ, S, hTame', fun z hz ↦ hΦ z (hz.trans hra), hD'⟩

private theorem restrictTameProblem {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] {C : ℕ → ℝ} {a r : ℝ} {N : ℕ → Seminorm ℝ X}
    {M : ℕ → Seminorm ℝ Y} {Φ : X → Y} {D : X → X → Y} {Ψ : X → Y → X} {S : ℝ → X → X}
    (H : NashMoser.IsTameProblem C r N M Φ D Ψ S) (ha : a ≤ r) :
    NashMoser.IsTameProblem C a N M Φ D Ψ S where
  one_le := H.one_le
  mono := H.mono
  first n z w hz hw := H.first n z w (hz.trans ha) (hw.trans ha)
  second n z w hz hw := H.second n z w (hz.trans ha) (hw.trans ha)
  right_inv z y hz := H.right_inv z y (hz.trans ha)
  left_inv z w hz := H.left_inv z w (hz.trans ha)
  inv n z y hz := H.inv n z y (hz.trans ha)
  smooth := H.smooth
  approx := H.approx

/-- C13 from C10: Corollary 4.9 of the paper. -/
theorem forced_family_of_inverse {L T R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T) {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T R 𝔞 δ 𝔠 b)
    (hflow : ∀ t ∈ Icc 0 T, ∀ s, (b t).c' s = deriv (b t).c s ×ₑ deriv (deriv (b t).c) s)
    (hinv : HasLinearInverse hT 𝔾 b c₀) :
    ∃ M : ℕ → Seminorm ℝ (graphSpace L T × initialSpace L), IsDataSeminorm Fact.out hT M ∧
      ∃ r > 0, ∃ η > 0, η ≤ r ∧ ∃ κ > 0, ∃ δ₀ > 0, ∃ C : ℕ → ℝ, ∀ {δ 𝔠 : ℝ}, 0 < δ → δ ≤ δ₀ → |𝔠| ≤ c₀ →
        ∃ (Φ : graphSpace L T → graphSpace L T × initialSpace L) (D : graphSpace L T → graphSpace L T → graphSpace L T × initialSpace L),
          IsCurveMap hT 𝔾 δ 𝔠 r b Φ ∧ IsCurveDerivative hT 𝔾 δ 𝔠 r b D ∧ (∀ n, M n (Φ 0) ≤ C n * δ) ∧
          (∀ d, M 24 d ≤ κ → ∃ z, Φ z = d ∧ graphSeminorm Fact.out hT 2 z ≤ η ∧
            (∀ z', graphSeminorm Fact.out hT 2 z' ≤ η → Φ z' = d → z' = z) ∧
            ∀ n, graphSeminorm Fact.out hT n z ≤ C n * (δ + M (n + 12) d)) ∧
          (∀ z z', graphSeminorm Fact.out hT 2 z ≤ η → graphSeminorm Fact.out hT 2 z' ≤ η → M 24 (Φ z) ≤ κ → M 24 (Φ z') ≤ κ →
            ∀ n, graphSeminorm Fact.out hT n (z - z') ≤ C n * (M (n + 12) (Φ z - Φ z')
              + (1 + M (n + 12) (Φ z) + M (n + 12) (Φ z')) * M 1 (Φ z - Φ z'))) ∧
          ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {V : Set P} {d : P → graphSpace L T × initialSpace L}
            {d' : P → P →ₗ[ℝ] graphSpace L T × initialSpace L} {d'' : P → P →ₗ[ℝ] P →ₗ[ℝ] graphSpace L T × initialSpace L},
            IsOpen V → (∀ p ∈ V, M 24 (d p) ≤ κ) → (∀ n, ∀ p ∈ V, NashMoser.IsGradeC2 (M n) d d' d'' p) →
            ∃ (z : P → graphSpace L T) (z' : P → P →ₗ[ℝ] graphSpace L T) (z'' : P → P →ₗ[ℝ] P →ₗ[ℝ] graphSpace L T),
              (∀ p ∈ V, Φ (z p) = d p ∧ graphSeminorm Fact.out hT 2 (z p) ≤ η) ∧ (∀ p ∈ V, ∀ h, D (z p) (z' p h) = d' p h) ∧
              ∀ n, ∀ p ∈ V, NashMoser.IsGradeC2 (graphSeminorm Fact.out hT n) z z' z'' p := by
  obtain ⟨M, hM, hN, hNc, hMg, r, hr, hr₁, d₀, hd₀, A, hA⟩ :=
    uniform_nash_moser_of_inverse hT h𝔾 hb hinv
  obtain ⟨O, hO⟩ := curve_map_origin hT h𝔾 hb hflow
  obtain ⟨ηs, hηs, τs, hτs, hSmooth⟩ := NashMoser.inverse_c2 (C := A) hr hr₁
  -- Put the existence ball inside the uniqueness ball of the smooth inverse.
  let a := min r ηs
  have har : a ≤ r := min_le_left _ _
  have has : a ≤ ηs := min_le_right _ _
  obtain ⟨ηe, hηe, τe, hτe, B, hExist⟩ :=
    NashMoser.inverse_dependence (C := A) (lt_min hr hηs) (har.trans hr₁)
  let η := min ηe a
  have hη : 0 < η := lt_min hηe (lt_min hr hηs)
  have hηr : η ≤ r := (min_le_right _ _).trans har
  let τ := min 1 (min τe τs)
  have hτ : 0 < τ := lt_min zero_lt_one (lt_min hτe hτs)
  let κ := τ / 2
  have hκ : 0 < κ := half_pos hτ
  let F (n : ℕ) := |O n|
  have hF (n : ℕ) : 0 ≤ F n := abs_nonneg _
  let δ₁ := min d₀ (min 1 (κ / (1 + F 24)))
  have hδ₁ : 0 < δ₁ := lt_min hd₀ (lt_min zero_lt_one (div_pos hκ (by linarith [hF 24])))
  let K (n : ℕ) := |B n| * (1 + 2 * F (n+12))
  let J (n : ℕ) := 3 * |B n| * (1 + F (n+12))
  let C (n : ℕ) := F n + K n + J n
  have hK (n : ℕ) : 0 ≤ K n := mul_nonneg (abs_nonneg _) (by linarith [hF (n+12)])
  have hJ (n : ℕ) : 0 ≤ J n := mul_nonneg (by positivity) (by linarith [hF (n+12)])
  refine ⟨M, hM, r, hr, η, hη, hηr, κ, hκ, δ₁, hδ₁, C, ?_⟩
  intro δ 𝔠 hδ hδ' h𝔠
  have hδ₀ : δ ≤ d₀ := hδ'.trans (min_le_left _ _)
  have hδle : δ ≤ 1 := hδ'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδκ : δ ≤ κ / (1+F 24) := hδ'.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨Φ, D, Q, Ψ, S, H, hΦ, hD⟩ := hA hδ hδ₀ h𝔠
  obtain ⟨hηea, _, hUnique, hSol, hDiff⟩ :=
    hExist hN hNc hMg (restrictTameProblem H.toIsTameProblem har)
  have hηeq : η = ηe := min_eq_left hηea
  have hηsmall : η ≤ ηs := (min_le_right _ _).trans has
  let N := graphSeminorm (L := L) Fact.out hT
  let X := graphSpace L T
  let Y := graphSpace L T × initialSpace L
  have hbase (n : ℕ) : M n (Φ 0) ≤ F n * δ :=
    (hO δ ⟨hδ.le,hδle⟩ 𝔠 h𝔠 hr.le hM hΦ n).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) hδ.le)
  have hbaseκ : M 24 (Φ 0) ≤ κ := by
    have Hκ : δ * (1+F 24) ≤ κ := (le_div_iff₀ (by linarith [hF 24])).mp hδκ
    exact (hbase 24).trans (by nlinarith only [Hκ, hδ.le])
  have hcenter (y : Y) (hy : M 24 y ≤ κ) : M 24 (y - Φ 0) ≤ τ :=
    (map_sub_le_add (M 24) y (Φ 0)).trans
      (by dsimp only [κ] at hy hbaseκ; linarith only [hy,hbaseκ])
  have hcenter1 (y : Y) (hy : M 24 y ≤ κ) : M 1 (y - Φ 0) ≤ τ :=
    (hMg.mono (by decide : 1 ≤ 24) _).trans (hcenter y hy)
  have ht1 : τ ≤ 1 := min_le_left _ _
  have hte : τ ≤ τe := (min_le_right _ _).trans (min_le_left _ _)
  have hts : τ ≤ τs := (min_le_right _ _).trans (min_le_right _ _)
  have hdifference (n : ℕ) (u v : X) (hu : N 2 u ≤ η) (hv : N 2 v ≤ η)
      (hu₀ : M 24 (Φ u) ≤ κ) (hv₀ : M 24 (Φ v) ≤ κ) :=
    hDiff n u v (hu.trans_eq hηeq) (hv.trans_eq hηeq)
      ((hcenter1 _ hu₀).trans hte) ((hcenter _ hu₀).trans ht1)
      ((hcenter1 _ hv₀).trans hte) ((hcenter _ hv₀).trans ht1)
  have hzeroN : N 2 (0 : X) ≤ η := by
    have hz : N 2 (0 : X) = 0 := (N 2).map_zero'
    exact hz ▸ hη.le
  refine ⟨Φ,D,hΦ,hD,fun n ↦ (hbase n).trans (mul_le_mul_of_nonneg_right ?_ hδ.le),?_,?_,?_⟩
  · dsimp only [C]
    linarith only [hK n,hJ n]
  · intro y hy
    obtain ⟨u, hu, huη, _⟩ := hSol y ((hcenter1 y hy).trans hte) ((hcenter y hy).trans ht1)
    have huη' : N 2 u ≤ η := huη.trans_eq hηeq.symm
    refine ⟨u, hu, huη', fun v hv he ↦ hUnique v u (hv.trans_eq hηeq) huη (he.trans hu.symm), ?_⟩
    intro n
    let j := n+12
    let W := y - Φ 0
    have hW : M 1 W ≤ 1 := (hcenter1 y hy).trans ht1
    have hW₁ : M 1 W ≤ M j W := hMg.mono (by dsimp [j]; omega) W
    have hWn : M (n+1) W ≤ M j W := hMg.mono (by dsimp [j]; omega) W
    have hW₀ : 0 ≤ M j W := apply_nonneg (M j) W
    -- Comparing with the zero graph removes the constant term in the existence estimate.
    have H₀ := hdifference n u 0 huη' hzeroN (by rw [hu]; exact hy) hbaseκ
    have hm₀ : M j ((Φ (0 : X)) - Φ 0) = 0 := by
      rw [sub_self (Φ (0 : X))]
      exact (M j).map_zero'
    rw [hu,sub_zero u,hm₀,add_zero] at H₀
    change N n u ≤ B n * (M (n+1) W + (1+M j W)*M 1 W) at H₀
    have hEn : 0 ≤ M (n+1) W + (1+M j W)*M 1 W := by positivity
    have hE : M (n+1) W + (1+M j W)*M 1 W ≤ 3*M j W := by
      have hh := mul_le_mul_of_nonneg_left hW hW₀
      nlinarith only [hW₁,hWn,hh]
    have hWj : M j W ≤ (1+F j)*(δ+M j y) := by
      apply (map_sub_le_add (M j) y (Φ 0)).trans
      nlinarith only [hbase j,hδ.le,mul_nonneg (hF j) (apply_nonneg (M j) y)]
    calc
      _ ≤ |B n| * (M (n+1) W + (1+M j W)*M 1 W) :=
        H₀.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hEn)
      _ ≤ |B n| * (3*M j W) := mul_le_mul_of_nonneg_left hE (abs_nonneg _)
      _ ≤ |B n| * (3*((1+F j)*(δ+M j y))) := by gcongr
      _ = J n * (δ+M j y) := by dsimp only [J,j]; ring
      _ ≤ C n * (δ+M j y) :=
        mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith only [hF n,hK n]) (by positivity)
  · intro u v hu hv hu₀ hv₀ n
    let j := n+12
    let W := Φ u - Φ v
    let H₁ := 1 + M j (Φ u) + M j (Φ v)
    have hH₁ : 1 ≤ H₁ := by dsimp only [H₁]; linarith [apply_nonneg (M j) (Φ u), apply_nonneg (M j) (Φ v)]
    have hb (z : X) : M j (Φ z - Φ 0) ≤ M j (Φ z) + F j :=
      (map_sub_le_add (M j) (Φ z) (Φ 0)).trans
        (add_le_add le_rfl ((hbase j).trans ((mul_le_mul_of_nonneg_left hδle (hF j)).trans_eq (mul_one _))))
    have hH : 1 + M j (Φ u - Φ 0) + M j (Φ v - Φ 0) ≤ (1+2*F j)*H₁ := by
      nlinarith only [hb u,hb v,mul_nonneg (hF j) (sub_nonneg.mpr hH₁),
        show H₁ = 1 + M j (Φ u) + M j (Φ v) from rfl]
    have hW : M (n+1) W ≤ (1+2*F j)*M j W :=
      (hMg.mono (by dsimp [j]; omega : n+1 ≤ j) W).trans
        (le_mul_of_one_le_left (apply_nonneg (M j) W) (by linarith [hF j]))
    have hWt : 0 ≤ M (n+1) W + (1+M j (Φ u - Φ 0)+M j (Φ v - Φ 0))*M 1 W := by positivity
    calc
      N n (u-v) ≤ |B n| * (M (n+1) W + (1+M j (Φ u - Φ 0)+M j (Φ v - Φ 0))*M 1 W) :=
        (hdifference n u v hu hv hu₀ hv₀).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hWt)
      _ ≤ |B n| * ((1+2*F j)*M j W + ((1+2*F j)*H₁)*M 1 W) :=
        mul_le_mul_of_nonneg_left
          (add_le_add hW (mul_le_mul_of_nonneg_right hH (apply_nonneg (M 1) W))) (abs_nonneg _)
      _ = K n * (M j W + H₁ * M 1 W) := by dsimp only [K,j]; ring
      _ ≤ C n * (M j W + H₁*M 1 W) :=
        mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith only [hF n,hJ n])
          (add_nonneg (apply_nonneg (M j) W) (mul_nonneg (zero_le_one.trans hH₁) (apply_nonneg (M 1) W)))
  · intro P _ _ V y y' y'' hV hy hy₂
    obtain ⟨z,z',z'',hz,hz',_,hz₂⟩ :=
      hSmooth (P := P) hN hNc hMg H hV
        (fun p hp ↦ ⟨(hcenter1 _ (hy p hp)).trans hts,(hcenter _ (hy p hp)).trans ht1⟩) hy₂
    refine ⟨z,z',z'',?_,hz',hz₂⟩
    intro p hp
    obtain ⟨u, hu, huη, _⟩ := hSol (y p) ((hcenter1 _ (hy p hp)).trans hte)
      ((hcenter _ (hy p hp)).trans ht1)
    have he := (hz p hp).2.2 u (huη.trans (hηea.trans has)) hu
    exact ⟨(hz p hp).1, he ▸ huη.trans_eq hηeq.symm⟩

end GPFilament

end
