/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageData
public import GPFilament.Approximation.EllipticSplit
import GPFilament.Approximation.Orders
import GPFilament.Approximation.StageInductionBounds
import GPFilament.Approximation.Seed
import GPFilament.Approximation.SeedCurveScales
import GPFilament.Approximation.Cycle
import GPFilament.Approximation.TubeStepStage

/-! # The finite sequence of filament stages -/

@[expose] public noncomputable section

open Set Filter
open scoped Matrix Topology

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation:74 v:74 " ×ₑ " v':75 => WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp v')

private theorem finite_chain {α : Type*} {K : ℕ} {x₀ : α} {P : ℕ → α → Prop}
    {Link : ℕ → α → α → Prop} (h₀ : P 0 x₀)
    (hstep : ∀ k < K, ∀ x, P k x → ∃ y, P (k + 1) y ∧ Link k x y) :
    ∃ x : ℕ → α, x 0 = x₀ ∧ (∀ k ≤ K, P k (x k)) ∧ ∀ k < K, Link k (x k) (x (k + 1)) := by
  classical
  let next (k : ℕ) (x : α) := if h : k < K ∧ P k x then (hstep k h.1 x h.2).choose else x
  have hn (k : ℕ) (x : α) (h : k < K ∧ P k x) : P (k + 1) (next k x) ∧ Link k x (next k x) := by
    unfold next
    rw [dite_eq_left h]
    exact (hstep k h.1 x h.2).choose_spec
  let x (k : ℕ) : α := Nat.rec x₀ next k
  have hx (k : ℕ) : k ≤ K → P k (x k) := by
    induction k with
    | zero => exact fun _ ↦ h₀
    | succ k ih =>
      intro hk
      exact (hn k (x k) ⟨by omega, ih (by omega)⟩).1
  exact ⟨x, rfl, hx, fun k hk ↦ (hn k (x k) ⟨hk, hx k hk.le⟩).2⟩

private theorem split_mono {w : ℝ → ℝ} {S : StageSetting} {A B : ℝ} {m n : ℕ}
    {f : ℝ × ℝ → ℝ² → ℂ}
    (h : IsSplitSymbol w n A S.ε (univ ×ˢ Icc 0 S.T) S.R f)
    (hm : m ≤ n) (hAB : A ≤ B) (hε : 0 ≤ S.ε) :
    IsSplitSymbol w m B S.ε (univ ×ˢ Icc 0 S.T) S.R f := by
  obtain ⟨f₁, f₂, hf, hf₁, hf₂⟩ := h
  exact ⟨f₁, f₂, hf, TubeComparison.field_mono hf₁ hm hAB,
    TubeComparison.field_mono hf₂ hm (mul_le_mul_of_nonneg_left hAB hε)⟩

set_option maxHeartbeats 1500000 in
/-- A9: all stages of the iteration. The wave of the stage `k` has the size `ε^((k+5)/4)`. One constant, a power of `|log ε|`, bounds the logarithms in all stages. -/
theorem stage_induction {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀) {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T₀ R 𝔞 δ 𝔠 b) (hflow : ∀ t ∈ Icc 0 T₀, ∀ s, (b t).c' s = deriv (b t).c s ×ₑ deriv (deriv (b t).c) s)
    (hc₀ : ∀ r ≥ 1, |coreConstant w r| ≤ c₀) :
    ∃ r₁ > 0, ∀ r₀ ∈ Ioc 0 r₁, ∃ N : ℕ → ℝ, ∃ ρₘ > 0, ∀ ρ₀ ∈ Ioc 0 ρₘ, ∃ C₀ : ℕ → ℝ, ∃ d > 0, ∀ δ ∈ Ioc 0 d, ∀ ϱ ∈ Ioc 0 (4 / 5 * δ), ∀ K m : ℕ, ∃ (p : ℕ) (C : ℝ), ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
      ∃ (S : StageSetting) (X : ℕ → StageData) (u₀ : ℝ → ℝ → ℝ² × ℝ) (g₀ : ℝ → ℝ → ℝ) (lam₀ : ℝ → ℝ),
        let G : ℝ := C * |Real.log ε| ^ p
        let A : ℕ → ℝ := fun k ↦ ε ^ ((k + 5) / 4 : ℝ)
        S.ε = ε ∧ S.ϱ = ϱ ∧ S.δ = δ ∧ IsStageSetting L T₀ r₀ ρ₁ N b m G S ∧ (∀ k ≤ K, IsStage hw L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m G (A k) (X k)) ∧ (X 0).α = 0 ∧ (X 0).β = 0 ∧
        (∀ k < K, (X (k + 1)).α = (X k).α + (X k).a ∧ (X (k + 1)).β = (X k).β + (X k).b ∧ IsBoundedFamily m (fun _ ↦ G * A k) (Icc 0 S.T) ((X (k + 1)).z - (X k).z) ∧
          IsSplitSymbol w m (G * ε * A k) ε (univ ×ˢ Icc 0 S.T) S.R (fun v y ↦ (X (k + 1)).Θ v y - (X k).Θ v y)) ∧
        (∃ Θ₀ : ℝ × ℝ → ℝ² → ℂ, (∀ s, ∀ τ ∈ Icc 0 S.T, ∀ y, (X 0).Θ (s, τ) y = Θ₀ (s, S.c * τ) y) ∧ IsFieldSymbol w m (ε ^ 2 * G) 0 0 (univ ×ˢ Icc 0 T₀) S.R Θ₀) ∧
        (∀ s, u₀ s 0 = 0 ∧ S.u s 0 = 0) ∧ IsGraphFamily L r₀ (Icc 0 T₀) u₀ ∧ IsChartFamily L ρ₁ (Icc 0 T₀) b u₀ g₀ lam₀ ∧
        (∀ s, ∀ t ∈ Icc 0 T₀, chartDefect L 1 |Real.log ε|⁻¹ (coreConstant w (δ / ε)) T₀ 𝔾 b u₀ g₀ lam₀ 0 s t = 0) ∧ IsBoundedFamily m (fun _ ↦ G * ε) (Icc 0 T₀) (S.u - u₀) := by
  classical
  obtain ⟨rSeed, hrSeed, hSeed⟩ := second_stage hw hT₀ h𝔾 hb hflow hc₀
  obtain ⟨rStep, hrStep, hStep⟩ := improve_stage hw hT₀ h𝔾 hb hc₀
  refine ⟨min rSeed rStep, lt_min hrSeed hrStep, ?_⟩
  intro r₀ hr₀
  obtain ⟨N, ρSeed, hρSeed, hSeed⟩ := hSeed r₀ ⟨hr₀.1, hr₀.2.trans (min_le_left _ _)⟩
  obtain ⟨ρStep, hρStep, hStep⟩ := hStep r₀ ⟨hr₀.1, hr₀.2.trans (min_le_right _ _)⟩ N
  refine ⟨N, min ρSeed ρStep, lt_min hρSeed hρStep, ?_⟩
  intro ρ₀ hρ₀
  obtain ⟨CSeed, hSeed⟩ := hSeed ρ₀ ⟨hρ₀.1, hρ₀.2.trans (min_le_left _ _)⟩
  obtain ⟨CStep, hStep⟩ := hStep ρ₀ ⟨hρ₀.1, hρ₀.2.trans (min_le_right _ _)⟩
  let C₀ := fun n ↦ max (CSeed n) (CStep n)
  obtain ⟨dSeed, hdSeed, hSeed⟩ := hSeed C₀ (fun _ ↦ le_max_left _ _)
  obtain ⟨dStep, hdStep, hStep⟩ := hStep C₀ (fun _ ↦ le_max_right _ _)
  refine ⟨C₀, min dSeed dStep, lt_min hdSeed hdStep, ?_⟩
  intro δ hδ ϱ hϱ K m
  have hδStep := hδ.2.trans (min_le_right dSeed dStep)
  have hϱStep : ϱ ≤ dStep := (hϱ.2.trans (by linarith [hδ.1] : 4/5 * δ ≤ δ)).trans hδStep
  choose seedExp seedCoeff seedRadius hSeedRadius seed using
    hSeed δ ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩ ϱ hϱ
  choose F stepExp stepCoeff step using hStep ϱ ⟨hϱ.1, hϱStep⟩
  let pStep := fun n ↦ max 1 (stepExp n)
  let cStep := fun n ↦ max 1 (stepCoeff n)
  let cSeed := fun n ↦ max 1 (seedCoeff n)
  obtain ⟨μ, hμ, hLoss, p, C, _, η, hη, hOrders⟩ :=
    stage_orders F pStep (C := cStep) (fun _ ↦ le_max_left _ _) seedExp (C₀ := cSeed)
      (fun _ ↦ le_max_left _ _) K m
  have hCommon : ∀ᶠ ε : ℝ in 𝓝[>] 0, C * |Real.log ε| ^ p * ε < 1 :=
    (SeedCurve.epsilon_powlog_tendsto C p).eventually_lt_const zero_lt_one
  obtain ⟨ηG, hηG, hGate⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hCommon
  refine ⟨p, C, min ηG (min η (seedRadius (μ 0))), lt_min hηG (lt_min hη (hSeedRadius _)), ?_⟩
  intro ε hε
  have he := hε.1
  let G := C * |Real.log ε| ^ p
  let A : ℕ → ℝ := fun k ↦ ε ^ ((k + 5) / 4 : ℝ)
  obtain ⟨budget, hBudget₀, hBudgetStep, hBudget⟩ := hOrders ε
    ⟨he, hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  obtain ⟨S, X₀, u₀, g₀, lam₀, hSε, hSϱ, hSδ, hSetting, hStage₀, hα, hβ, hΘ, hStart,
    hGraph, hChart, hLaw, hClose⟩ := seed (μ 0) ε
      ⟨he, hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have heS : 0 < S.ε := hSetting.scale.1
  have he₁ : ε ≤ 1 := by rw [← hSε]; exact hSetting.scale.2.1.trans (by norm_num)
  have hc : 0 ≤ S.c := (FarResidual.scale_pos heS (hSetting.scale.2.1.trans_lt (by norm_num))).le
  have hA (k : ℕ) : 0 < A k := Real.rpow_pos_of_pos he _
  have hA₀ : A 0 = ε ^ (5 / 4 : ℝ) := by simp [A]
  have hAupper (k : ℕ) : A k ≤ S.ε ^ (5 / 4 : ℝ) := by
    rw [hSε]
    apply Real.rpow_le_rpow_of_exponent_ge he he₁
    exact (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 4)).mpr
      (le_add_of_nonneg_left (Nat.cast_nonneg k))
  have hAnext (k : ℕ) : S.ε ^ (1 / 4 : ℝ) * A k = A (k + 1) := by
    simp only [A, hSε, ← Real.rpow_add he, Nat.cast_add, Nat.cast_one]
    congr 1
    ring
  have hεG : S.ε * G ≤ 1 := by
    rw [hSε, mul_comm]
    exact (show G * ε < 1 from hGate ⟨he, hε.2.trans_le (min_le_left _ _)⟩).le
  have hεBudget (k : ℕ) (hk : k ≤ K) : S.ε * budget k ≤ 1 := by
    rw [hSε]
    exact (hBudget k hk).2.2
  have hSeedBudget : seedCoeff (μ 0) * |Real.log ε| ^ seedExp (μ 0) ≤ budget 0 := by
    rw [hBudget₀]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hSeedG := hSeedBudget.trans (hBudget 0 (Nat.zero_le _)).2.1
  have hGrowth (k : ℕ) (hk : k < K) : budget k ≤ budget (k + 1) := by
    have H := (hBudget k hk.le).1
    rw [(hBudgetStep k hk).1]
    calc
      budget k = budget k ^ (1 : ℕ) := (pow_one _).symm
      _ ≤ budget k ^ pStep (μ (k + 1)) := pow_le_pow_right₀ H (le_max_left _ _)
      _ ≤ _ := le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans H) _) (le_max_left _ _)
  have hRawBudget (k : ℕ) (hk : k < K) :
      stepCoeff (μ (k + 1)) * budget k ^ stepExp (μ (k + 1)) ≤ budget (k + 1) := by
    have H := (hBudget k hk.le).1
    rw [(hBudgetStep k hk).1]
    exact mul_le_mul (le_max_right _ _) (pow_le_pow_right₀ H (le_max_right _ _))
      (pow_nonneg (zero_le_one.trans H) _) (zero_le_one.trans (le_max_left _ _))
  have hCoeffG (k : ℕ) (hk : k < K) : stepCoeff (μ (k + 1)) ≤ G := by
    have H := (hBudget k hk.le).1
    have hC : cStep (μ (k + 1)) ≤ budget (k + 1) := by
      rw [(hBudgetStep k hk).1]
      exact le_mul_of_one_le_right (zero_le_one.trans (le_max_left _ _)) (one_le_pow₀ H)
    exact (le_max_right _ _).trans (hC.trans (hBudget (k + 1) (by omega)).2.1)
  let P (k : ℕ) (x : StageData) :=
    IsStageSetting L T₀ r₀ ρ₁ N b (μ k) (budget k) S ∧
      IsStage hw L r₀ ρ₀ ρ₁ 𝔾 b C₀ S (μ k) (budget k) (A k) x
  let Link (k : ℕ) (x y : StageData) :=
    y.α = x.α + x.a ∧ y.β = x.β + x.b ∧
      IsBoundedFamily m (fun _ ↦ G * A k) (Icc 0 S.T) (y.z - x.z) ∧
      IsSplitSymbol w m (G * ε * A k) ε (univ ×ˢ Icc 0 S.T) S.R (fun v z ↦ y.Θ v z - x.Θ v z)
  have hFirst : P 0 X₀ := by
    refine ⟨StageInduction.setting_mono hSetting le_rfl hSeedBudget (hεBudget 0 (Nat.zero_le _)), ?_⟩
    rw [hA₀]
    exact StageInduction.stage_mono hStage₀ le_rfl hSeedBudget heS.le hc ((hA 0).le.trans_eq hA₀)
  have hAdvance (k : ℕ) (hk : k < K) (x : StageData) (hx : P k x) :
      ∃ y, P (k + 1) y ∧ Link k x y := by
    obtain ⟨hSet, hX⟩ := hx
    obtain ⟨hIn, hOrder⟩ := hLoss k hk
    have hGateStep : stepCoeff (μ (k + 1)) * budget k ^ stepExp (μ (k + 1)) * S.ε ^ (1 / 4 : ℝ) ≤ 1 := by
      rw [hSε]
      exact (mul_le_mul_of_nonneg_right (hRawBudget k hk) (Real.rpow_nonneg he.le _)).trans (hBudgetStep k hk).2
    have hxSet := CurveStep.setting_mono hSet hIn
    have hxStage := TubeStep.stage_mono hX hIn
    obtain ⟨y, hY, hYα, hYβ, hYz, hYΘ⟩ := step (μ (k + 1)) hSϱ
      (hSδ.le.trans hδStep) hxSet hGateStep (hA k) (hAupper k) hxStage
    rw [hAnext k] at hY
    have hk' : k + 1 ≤ K := by omega
    have hOut := hμ (k + 1) hk'
    have hBG := (hRawBudget k hk).trans (hBudget (k + 1) hk').2.1
    refine ⟨y, ⟨StageInduction.setting_mono hSet hOrder (hGrowth k hk) (hεBudget _ hk'),
      StageInduction.stage_mono hY le_rfl (hRawBudget k hk) heS.le hc (hA _).le⟩,
      hYα, hYβ, CurveStep.finite_family_mono hYz hOut
        (fun _ _ ↦ mul_le_mul_of_nonneg_right (hCoeffG k hk) (hA k).le), ?_⟩
    have hProd := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBG heS.le) (hA k).le
    have hYΘ' := split_mono hYΘ hOut hProd heS.le
    rw [hSε] at hYΘ'
    exact hYΘ'
  obtain ⟨X, hX₀, hX, hLink⟩ := finite_chain (K := K) (P := P) (Link := Link) hFirst hAdvance
  refine ⟨S, X, u₀, g₀, lam₀, hSε, hSϱ, hSδ,
    StageInduction.setting_mono hSetting (hμ 0 (Nat.zero_le _)) hSeedG hεG, ?_,
    hX₀.symm ▸ hα, hX₀.symm ▸ hβ, hLink, ?_, hStart, hGraph, hChart, hLaw, ?_⟩
  · intro k hk
    exact StageInduction.stage_mono (hX k hk).2 (hμ k hk) (hBudget k hk).2.1 heS.le hc (hA k).le
  · obtain ⟨Θ, hΘTime, hΘBound⟩ := hΘ
    exact ⟨Θ, hX₀.symm ▸ hΘTime, TubeComparison.field_mono hΘBound (hμ 0 (Nat.zero_le _))
      (mul_le_mul_of_nonneg_left hSeedG (sq_nonneg _))⟩
  · exact CurveStep.finite_family_mono hClose (hμ 0 (Nat.zero_le _))
      (fun _ _ ↦ mul_le_mul_of_nonneg_right hSeedG he.le)

end GPFilament
