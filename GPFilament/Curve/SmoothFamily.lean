/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CurveMapJets
public import GPFilament.Curve.Inverse
public import GPFilament.NashMoser.SmoothFamily

/-! # Smooth parameter dependence for forced families of the curve equation -/

@[expose] public noncomputable section

open Set BigOperators
open scoped InnerProductSpace Matrix

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation:74 v:74 " ×ₑ " w:75 => WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp w)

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

private theorem restrictHigherJets {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] {K : ℕ → ℕ → ℝ → ℝ} {a r : ℝ} {N : ℕ → Seminorm ℝ X}
    {M : ℕ → Seminorm ℝ Y} {Φ : X → Y} {D : X → X → Y} {Q : X → X → X → Y} {A : NashMoser.JetSeq X Y}
    (H : NashMoser.HasHigherTameJets K r N M Φ D Q A) (ha : a ≤ r) :
    NashMoser.HasHigherTameJets K a N M Φ D Q A where
  zero u hu := H.zero u (hu.trans ha)
  one u v hu := H.one u v (hu.trans ha)
  two u v w hu := H.two u v w (hu.trans ha)
  bound n j B u hu hB := H.bound n j B u (hu.trans ha) hB
  remainder n j B u h hu hv hBu hBv := H.remainder n j B u h (hu.trans ha) (hv.trans ha) hBu hBv

/-- C13 for all orders: over a background that solves the binormal flow, a family of small data that is smooth in a parameter has a smooth family of solutions. A bound of the derivatives of
the data up to the order `k` in finitely many grades bounds those of the solution up to the order `k`. All constants are independent of `ε` and of the family. -/
theorem forced_family_smooth {L T R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T) {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T R 𝔞 δ 𝔠 b)
    (hflow : ∀ t ∈ Icc 0 T, ∀ s, (b t).c' s = deriv (b t).c s ×ₑ deriv (deriv (b t).c) s) :
    ∃ M : ℕ → Seminorm ℝ (graphSpace L T × initialSpace L), IsDataSeminorm Fact.out hT M ∧
      ∃ r > 0, ∃ η > 0, η ≤ r ∧ ∃ κ > 0, ∃ δ₀ > 0, ∃ (C : ℕ → ℝ) (l : ℕ → ℕ → ℕ) (β : ℕ → ℕ → ℝ → ℝ), ∀ {δ 𝔠 : ℝ}, 0 < δ → δ ≤ δ₀ → |𝔠| ≤ c₀ →
        ∃ (Φ : graphSpace L T → graphSpace L T × initialSpace L) (D : graphSpace L T → graphSpace L T → graphSpace L T × initialSpace L),
          IsCurveMap hT 𝔾 δ 𝔠 r b Φ ∧ IsCurveDerivative hT 𝔾 δ 𝔠 r b D ∧ (∀ n, M n (Φ 0) ≤ C n * δ) ∧
          (∀ d, M 24 d ≤ κ → ∃ z, Φ z = d ∧ graphSeminorm Fact.out hT 2 z ≤ η ∧
            (∀ z', graphSeminorm Fact.out hT 2 z' ≤ η → Φ z' = d → z' = z) ∧
            ∀ n, graphSeminorm Fact.out hT n z ≤ C n * (δ + M (n + 12) d)) ∧
          (∀ z z', graphSeminorm Fact.out hT 2 z ≤ η → graphSeminorm Fact.out hT 2 z' ≤ η → M 24 (Φ z) ≤ κ → M 24 (Φ z') ≤ κ →
            ∀ n, graphSeminorm Fact.out hT n (z - z') ≤ C n * (M (n + 12) (Φ z - Φ z')
              + (1 + M (n + 12) (Φ z) + M (n + 12) (Φ z')) * M 1 (Φ z - Φ z'))) ∧
          ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {V : Set P} {d : P → graphSpace L T × initialSpace L}
            {J : NashMoser.JetSeq P (graphSpace L T × initialSpace L)}, IsOpen V → (∀ p ∈ V, M 24 (d p) ≤ κ) → NashMoser.GradeJetOn M V d J →
            ∃ (z : P → graphSpace L T) (J' : NashMoser.JetSeq P (graphSpace L T)),
              (∀ p ∈ V, Φ (z p) = d p ∧ graphSeminorm Fact.out hT 2 (z p) ≤ η) ∧ NashMoser.GradeJetOn (graphSeminorm Fact.out hT) V z J' ∧
              (∀ p ∈ V, ∀ h, D (z p) (J' 1 p ![h]) = J 1 p ![h]) ∧
              ∀ n k B, NashMoser.JetBudget M V J (l n k) k B → NashMoser.JetBudget (graphSeminorm Fact.out hT) V J' n k (β n k B) := by
  classical
  obtain ⟨M,hM,hN,hNc,hMg,rj,hrj,hrj₁,Fj,Kj,hMap⟩ := curve_map_jets hT h𝔾 hb
  obtain ⟨ri,hri,δi,hδi,Fi,hInv⟩ := linear_curve_inverse hT h𝔾 hb
  obtain ⟨S,Fs,hS⟩ := graph_smoothing (L := L) Fact.out hT
  obtain ⟨O,hO⟩ := curve_map_origin hT h𝔾 hb hflow
  let r := min rj ri
  have hr : 0 < r := lt_min hrj hri
  have hrj' : r ≤ rj := min_le_left _ _
  have hri' : r ≤ ri := min_le_right _ _
  have hr₁ : r ≤ 1 := hrj'.trans hrj₁
  let f (n : ℕ) := 1 + |Fj n| + |Fi n| + |Fs n|
  let Tame (n : ℕ) := ∑ m ∈ Finset.range (n+1), f m
  have hf (n : ℕ) : 0 ≤ f n := by unfold f; positivity
  have hft (n : ℕ) : f n ≤ Tame n :=
    Finset.single_le_sum (fun m _ ↦ hf m) (Finset.mem_range.mpr (Nat.lt_succ_self _))
  have hjt (n : ℕ) : Fj n ≤ Tame n := (show Fj n ≤ f n by
    unfold f
    linarith only [le_abs_self (Fj n),abs_nonneg (Fi n),abs_nonneg (Fs n)]).trans (hft n)
  have hit (n : ℕ) : Fi n ≤ Tame n := (show Fi n ≤ f n by
    unfold f
    linarith only [le_abs_self (Fi n),abs_nonneg (Fj n),abs_nonneg (Fs n)]).trans (hft n)
  have hst (n : ℕ) : Fs n ≤ Tame n := (show Fs n ≤ f n by
    unfold f
    linarith only [le_abs_self (Fs n),abs_nonneg (Fj n),abs_nonneg (Fi n)]).trans (hft n)
  have hmono : Monotone Tame := fun _ _ hab ↦ Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset_range.mpr (Nat.succ_le_succ hab)) (fun j _ _ ↦ hf j)
  obtain ⟨ηs,hηs,hηsr,τs,hτs,l,cap,hSmooth⟩ :=
    NashMoser.inverse_smooth (C := Tame) (K := Kj) hr hr₁
  obtain ⟨ηe,hηe,τe,hτe,B,hExist⟩ :=
    NashMoser.inverse_dependence (C := Tame) hηs (hηsr.trans hr₁)
  let η := min ηe ηs
  have hη : 0 < η := lt_min hηe hηs
  have hηr : η ≤ r := (min_le_right _ _).trans hηsr
  let τ := min 1 (min τe τs)
  have hτ : 0 < τ := lt_min zero_lt_one (lt_min hτe hτs)
  let κ := τ / 2
  have hκ : 0 < κ := half_pos hτ
  let F (n : ℕ) := |O n|
  have hF (n : ℕ) : 0 ≤ F n := abs_nonneg _
  let δ₁ := min δi (min 1 (κ / (1 + F 24)))
  have hδ₁ : 0 < δ₁ := lt_min hδi (lt_min zero_lt_one (div_pos hκ (by linarith [hF 24])))
  let K (n : ℕ) := |B n| * (1 + 2 * F (n+12))
  let J (n : ℕ) := 3 * |B n| * (1 + F (n+12))
  let C (n : ℕ) := F n + K n + J n
  have hK (n : ℕ) : 0 ≤ K n := mul_nonneg (abs_nonneg _) (by linarith [hF (n+12)])
  have hJ (n : ℕ) : 0 ≤ J n := mul_nonneg (by positivity) (by linarith [hF (n+12)])
  let β (n k : ℕ) (A : ℝ) := cap n k (max A (F (l n k)))
  refine ⟨M,hM,r,hr,η,hη,hηr,κ,hκ,δ₁,hδ₁,C,l,β,?_⟩
  intro δ 𝔠 hδ hδ' h𝔠
  have hδ₀ : δ ≤ δi := hδ'.trans (min_le_left _ _)
  have hδle : δ ≤ 1 := hδ'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδκ : δ ≤ κ / (1+F 24) := hδ'.trans ((min_le_right _ _).trans (min_le_right _ _))
  let N := graphSeminorm (L := L) Fact.out hT
  let X := graphSpace L T
  let Y := graphSpace L T × initialSpace L
  obtain ⟨Φ,D,Q,A,hTame,hHigher,hΦj,hDj⟩ := hMap δ ⟨hδ.le,hδle⟩ 𝔠 h𝔠
  have hΦ : IsCurveMap hT 𝔾 δ 𝔠 r b Φ := fun z hz ↦ hΦj z (hz.trans hrj')
  have hD : IsCurveDerivative hT 𝔾 δ 𝔠 r b D := fun z w hz ↦ hDj z w (hz.trans hrj')
  have hsol (z : X) (hz : N 0 z ≤ r) (y : Y) := hInv hri' hδ hδ₀ h𝔠 hM hD z hz y
  choose w hw huniq hbound using hsol
  let Ψ (z : X) (y : Y) := if hz : N 0 z ≤ r then w z hz y else 0
  have hΨ z y (hz : N 0 z ≤ r) : Ψ z y = w z hz y := dite_eq_left hz
  have H : NashMoser.IsSmoothTameProblem Tame r N M Φ D Q Ψ S :=
    hTame.smoothTameProblem hjt hmono hrj'
      (fun z y hz ↦ (congrArg (D z) (hΨ z y hz)).trans (hw z hz y))
      (fun z v hz ↦ (hΨ z (D z v) hz).trans (huniq z hz (D z v) v rfl).symm)
      (fun n z y hz ↦ by
        rw [hΨ z y hz]
        exact (hbound z hz y n).trans (mul_le_mul_of_nonneg_right (hit n) (by positivity)))
      (fun θ a b v hθ hab hb ↦ (hS θ a b v hθ hab hb).1.trans
        (mul_le_mul_of_nonneg_right (hst b) (by positivity)))
      (fun θ a b v hθ hab hb ↦ (hS θ a b v hθ hab hb).2.trans
        (mul_le_mul_of_nonneg_right (hst b) (apply_nonneg (N b) v)))
  obtain ⟨hηes,_,hUnique,hSol,hDiff⟩ :=
    hExist hN hNc hMg (restrictTameProblem H.toIsTameProblem hηsr)
  have hηeq : η = ηe := min_eq_left hηes
  have hbase (n : ℕ) : M n (Φ 0) ≤ F n * δ :=
    (hO δ ⟨hδ.le,hδle⟩ 𝔠 h𝔠 hr.le hM hΦ n).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) hδ.le)
  have hbaseκ : M 24 (Φ 0) ≤ κ := by
    have Hκ : δ * (1+F 24) ≤ κ := (le_div_iff₀ (by linarith [hF 24])).mp hδκ
    exact (hbase 24).trans (by nlinarith only [Hκ,hδ.le])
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
    obtain ⟨u,hu,huη,_⟩ := hSol y ((hcenter1 y hy).trans hte) ((hcenter y hy).trans ht1)
    have huη' : N 2 u ≤ η := huη.trans_eq hηeq.symm
    refine ⟨u,hu,huη',fun v hv he ↦ hUnique v u (hv.trans_eq hηeq) huη (he.trans hu.symm),?_⟩
    intro n
    let j := n+12
    let W := y - Φ 0
    have hW : M 1 W ≤ 1 := (hcenter1 y hy).trans ht1
    have hW₁ : M 1 W ≤ M j W := hMg.mono (by dsimp [j]; omega) W
    have hWn : M (n+1) W ≤ M j W := hMg.mono (by dsimp [j]; omega) W
    have hW₀ : 0 ≤ M j W := apply_nonneg (M j) W
    -- Comparison with the zero graph gives the bound that vanishes with the data and residual.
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
    have hH₁ : 1 ≤ H₁ := by dsimp only [H₁]; linarith [apply_nonneg (M j) (Φ u),apply_nonneg (M j) (Φ v)]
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
  · intro P _ _ V y Jy hV hy hyJ
    obtain ⟨z,Jz,hz,hzJ,hz₁,hbudget⟩ :=
      hSmooth (P := P) hN hNc hMg H (restrictHigherJets hHigher hrj') hV
        (fun p hp ↦ ⟨(hcenter1 _ (hy p hp)).trans hts,(hcenter _ (hy p hp)).trans ht1⟩) hyJ
    refine ⟨z,Jz,?_,hzJ,hz₁,?_⟩
    · intro p hp
      obtain ⟨u,hu,huη,_⟩ := hSol (y p) ((hcenter1 _ (hy p hp)).trans hte)
        ((hcenter _ (hy p hp)).trans ht1)
      have he := (hz p hp).2.2 u (huη.trans hηes) hu
      exact ⟨(hz p hp).1,he ▸ huη.trans_eq hηeq.symm⟩
    · intro n k B hB
      apply hbudget n k (max B (F (l n k)))
      · exact (hbase (l n k)).trans ((mul_le_mul_of_nonneg_left hδle (hF _)).trans_eq (mul_one _)) |>.trans
          (le_max_right _ _)
      · intro m hm j hj p hp v
        exact (hB m hm j hj p hp v).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))

end GPFilament

end
