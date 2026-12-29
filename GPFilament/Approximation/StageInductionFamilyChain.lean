/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.VariationData
public import GPFilament.Approximation.CycleFamily
import GPFilament.Approximation.Orders
import GPFilament.Approximation.StageInductionBounds
import GPFilament.Approximation.SeedCurveScales

/-! # The finite stage chain from a seed and an improvement step -/

@[expose] public noncomputable section

open Set Filter
open scoped Matrix Topology

namespace GPFilament

open CycleFamily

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

private theorem split_mono {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {w : ℝ → ℝ} {S : SettingFamily P} {A B : ℝ} {m n : ℕ}
    {f : ℝ × (ℝ × P) → ℝ² → ℂ} {V : Set P}
    (h : IsSplitSymbol w n A S.ε (univ ×ˢ (Icc 0 S.T ×ˢ V)) S.R f)
    (hm : m ≤ n) (hAB : A ≤ B) (hε : 0 ≤ S.ε) :
    IsSplitSymbol w m B S.ε (univ ×ˢ (Icc 0 S.T ×ˢ V)) S.R f := by
  obtain ⟨f₁, f₂, hf, hf₁, hf₂⟩ := h
  exact ⟨f₁, f₂, hf, TubeComparison.field_mono hf₁ hm hAB,
    TubeComparison.field_mono hf₂ hm (mul_le_mul_of_nonneg_left hAB hε)⟩

private theorem setting_mono {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {L T r ρ G H : ℝ} {V : Set P} {S : SettingFamily P} {b : ℝ → Background}
    {N : ℕ → ℝ} {m n : ℕ} (h : IsSettingFamily V L T r ρ N b n G S)
    (hm : m ≤ n) (hGH : G ≤ H) (hεH : S.ε * H ≤ 1) (hε : 0 ≤ S.ε) :
    IsSettingFamily V L T r ρ N b m H S :=
  family_setting_enlarge (CurveStep.family_setting_mono h hm) hGH hεH hε

private theorem stage_mono {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {w : ℝ → ℝ} {hw : IsVortexProfile w} {L r₀ ρ₀ ρ₁ G H A : ℝ} [Fact (0 < L)]
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)}
    {b : ℝ → Background} {C₀ : ℕ → ℝ} {V : Set P} {S : SettingFamily P} {m n : ℕ} {X : StageFamily P}
    (h : IsStageFamily hw V L r₀ ρ₀ ρ₁ 𝔾 b C₀ S n G A X)
    (hm : m ≤ n) (hGH : G ≤ H) (hε : 0 ≤ S.ε) (hc : 0 ≤ S.c) (hA : 0 ≤ A) :
    IsStageFamily hw V L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m H A X := by
  have h' := family_stage_mono h hm
  have mul_bound (x : ℝ) (hx : 0 ≤ x) : x * G ≤ x * H := mul_le_mul_of_nonneg_left hGH hx
  have hCorr := mul_bound (S.ε ^ 2) (sq_nonneg _)
  have hRate := mul_bound (S.ε * A) (mul_nonneg hε hA)
  refine ⟨family_base_enlarge hε hc hA hGH h'.toIsFamilyBase,
    fun p hp ↦ StageInduction.stage_mono (h.member p hp) hm hGH hε hc hA, h'.field, ?_, ?_⟩
  · obtain ⟨B, β, hB, hBe, hBA, hβ, hβe, hprod, hβBound, hSmooth, hWave⟩ := h'.wave
    exact ⟨B, β, hB, hBe.trans hCorr, hBA.trans (mul_bound A hA), hβ, hβe.trans hCorr,
      hprod.trans (mul_bound _ (mul_nonneg (pow_nonneg hε _) hA)), hβBound, hSmooth,
      fun j hj p hp v hv ↦ wave_bound_mono (hWave j hj p hp v hv) le_rfl le_rfl le_rfl hRate⟩
  · obtain ⟨Φ, β, hPhase, hField, hResidual, B, hB, hB₁, hBA, hImag⟩ := h'.tube
    exact ⟨Φ, β, hPhase, hField,
      TubeComparison.field_mono hResidual le_rfl (mul_bound _ (mul_nonneg (sq_nonneg _) hA)),
      B, hB, hB₁, hBA, hImag.mono le_rfl (mul_bound _ (mul_nonneg (pow_nonneg hε _) hB))⟩

set_option maxHeartbeats 2000000 in
/-- Build the finite chain with one logarithmic bound from either family seed interface. -/
theorem stage_chain_from_seed {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T₀ ρ₁ : ℝ} [Fact (0 < L)]
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} {b : ℝ → Background}
    {r₀ ρ₀ : ℝ} {N : ℕ → ℝ} {SeedInput : ℝ → Set P → (ℝ → P → ℝ² × ℝ) → Prop}
    (hSeed : ∃ C₁ : ℕ → ℝ, ∀ C₀ : ℕ → ℝ, (∀ n, C₁ n ≤ C₀ n) →
      ∃ d > 0, ∀ δ ∈ Ioc 0 d, ∀ ϱ ∈ Ioc 0 (4 / 5 * δ), ∀ m : ℕ, ∃ (k : ℕ) (C : ℝ), ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
        ∀ {V : Set P} {g : ℝ → P → ℝ² × ℝ}, IsOpen V → Convex ℝ V → V.Nonempty → SeedInput ε V g →
        ∃ (S : SettingFamily P) (X : StageFamily P) (u₀ : ℝ → ℝ × P → ℝ² × ℝ) (g₀ : ℝ → ℝ × P → ℝ) (lam₀ : ℝ × P → ℝ),
          let G : ℝ := C * |Real.log ε| ^ k
          let K : Set (ℝ × P) := Icc 0 T₀ ×ˢ V
          S.ε = ε ∧ S.ϱ = ϱ ∧ S.δ = δ ∧ IsSettingFamily V L T₀ r₀ ρ₁ N b m G S ∧ HasSlowVariation V T₀ m (ε * G) S.u ∧ IsStageFamily hw V L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m G (ε ^ (5 / 4 : ℝ)) X ∧ X.α = 0 ∧ X.β = 0 ∧
          (∃ Θ₀ : ℝ × (ℝ × P) → ℝ² → ℂ, (∀ s, ∀ τ ∈ Icc 0 S.T, ∀ p ∈ V, ∀ y, X.Θ (s, (τ, p)) y = Θ₀ (s, (S.c * τ, p)) y) ∧ IsFieldSymbol w m (ε ^ 2 * G) 0 0 (univ ×ˢ K) S.R Θ₀) ∧
          (∀ p ∈ V, ∀ s, u₀ s (0, p) = g s p ∧ S.u s (0, p) = g s p) ∧ IsGraphFamily L r₀ K u₀ ∧ IsChartFamily L ρ₁ K (fun v ↦ b v.1) u₀ g₀ lam₀ ∧ (∀ j, IsBoundedFamily j N K u₀ ∧ HasSlowVariation V T₀ j (ε * N j) u₀) ∧
          (∀ p ∈ V, ∀ s, ∀ t ∈ Icc 0 T₀, chartDefect L 1 |Real.log ε|⁻¹ (coreConstant w (δ / ε)) T₀ 𝔾 b (fun s t ↦ u₀ s (t, p)) (fun s t ↦ g₀ s (t, p)) (fun t ↦ lam₀ (t, p)) 0 s t = 0) ∧
          IsBoundedFamily m (fun _ ↦ G * ε) K (S.u - u₀))
    (hStep : ∃ C₁ : ℕ → ℝ, ∀ C₀ : ℕ → ℝ, (∀ n, C₁ n ≤ C₀ n) → ∃ d > 0, ∀ ϱ ∈ Ioc 0 d, ∀ m : ℕ, ∃ (m' n : ℕ) (C : ℝ),
      ∀ {V : Set P} {S : SettingFamily P} {G A : ℝ} {X : StageFamily P}, IsOpen V → Convex ℝ V → V.Nonempty →
      S.ϱ = ϱ → S.δ ≤ d → IsSettingFamily V L T₀ r₀ ρ₁ N b m' G S → C * G ^ n * S.ε ^ (1 / 4 : ℝ) ≤ 1 → 0 < A → A ≤ S.ε ^ (5 / 4 : ℝ) → IsStageFamily hw V L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m' G A X →
      ∃ X' : StageFamily P, IsStageFamily hw V L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m (C * G ^ n) (S.ε ^ (1 / 4 : ℝ) * A) X' ∧ X'.α = X.α + X.a ∧ X'.β = X.β + X.b ∧
        IsBoundedFamily m (fun _ ↦ C * A) (Icc 0 S.T ×ˢ V) (X'.z - X.z) ∧
        IsSplitSymbol w m (C * G ^ n * S.ε * A) S.ε (univ ×ˢ (Icc 0 S.T ×ˢ V)) S.R (fun v y ↦ X'.Θ v y - X.Θ v y)) :
    ∃ C₀ : ℕ → ℝ, ∃ d > 0, ∀ δ ∈ Ioc 0 d, ∀ ϱ ∈ Ioc 0 (4 / 5 * δ), ∀ J m : ℕ, ∃ (k : ℕ) (C : ℝ), ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
      ∀ {V : Set P} {g : ℝ → P → ℝ² × ℝ}, IsOpen V → Convex ℝ V → V.Nonempty → SeedInput ε V g →
      ∃ (S : SettingFamily P) (X : ℕ → StageFamily P) (u₀ : ℝ → ℝ × P → ℝ² × ℝ) (g₀ : ℝ → ℝ × P → ℝ) (lam₀ : ℝ × P → ℝ),
        let G : ℝ := C * |Real.log ε| ^ k
        let A : ℕ → ℝ := fun k ↦ ε ^ ((k + 5) / 4 : ℝ)
        let K : Set (ℝ × P) := Icc 0 T₀ ×ˢ V
        S.ε = ε ∧ S.ϱ = ϱ ∧ S.δ = δ ∧ IsSettingFamily V L T₀ r₀ ρ₁ N b m G S ∧ HasSlowVariation V T₀ m (ε * G) S.u ∧ (∀ k ≤ J, IsStageFamily hw V L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m G (A k) (X k)) ∧ (X 0).α = 0 ∧ (X 0).β = 0 ∧
        (∀ k < J, (X (k + 1)).α = (X k).α + (X k).a ∧ (X (k + 1)).β = (X k).β + (X k).b ∧ IsBoundedFamily m (fun _ ↦ G * A k) (Icc 0 S.T ×ˢ V) ((X (k + 1)).z - (X k).z) ∧
          IsSplitSymbol w m (G * ε * A k) ε (univ ×ˢ (Icc 0 S.T ×ˢ V)) S.R (fun v y ↦ (X (k + 1)).Θ v y - (X k).Θ v y)) ∧
        (∃ Θ₀ : ℝ × (ℝ × P) → ℝ² → ℂ, (∀ s, ∀ τ ∈ Icc 0 S.T, ∀ p ∈ V, ∀ y, (X 0).Θ (s, (τ, p)) y = Θ₀ (s, (S.c * τ, p)) y) ∧ IsFieldSymbol w m (ε ^ 2 * G) 0 0 (univ ×ˢ K) S.R Θ₀) ∧
        (∀ p ∈ V, ∀ s, u₀ s (0, p) = g s p ∧ S.u s (0, p) = g s p) ∧ IsGraphFamily L r₀ K u₀ ∧ IsChartFamily L ρ₁ K (fun v ↦ b v.1) u₀ g₀ lam₀ ∧ (∀ j, IsBoundedFamily j N K u₀ ∧ HasSlowVariation V T₀ j (ε * N j) u₀) ∧
        (∀ p ∈ V, ∀ s, ∀ t ∈ Icc 0 T₀, chartDefect L 1 |Real.log ε|⁻¹ (coreConstant w (δ / ε)) T₀ 𝔾 b (fun s t ↦ u₀ s (t, p)) (fun s t ↦ g₀ s (t, p)) (fun t ↦ lam₀ (t, p)) 0 s t = 0) ∧
        IsBoundedFamily m (fun _ ↦ G * ε) K (S.u - u₀) := by
  classical
  obtain ⟨CSeed, hSeed⟩ := hSeed
  obtain ⟨CStep, hStep⟩ := hStep
  let C₀ := fun n ↦ max (CSeed n) (CStep n)
  obtain ⟨dSeed, hdSeed, hSeed⟩ := hSeed C₀ (fun _ ↦ le_max_left _ _)
  obtain ⟨dStep, hdStep, hStep⟩ := hStep C₀ (fun _ ↦ le_max_right _ _)
  refine ⟨C₀, min dSeed dStep, lt_min hdSeed hdStep, ?_⟩
  intro δ hδ ϱ hϱ J m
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
      (fun _ ↦ le_max_left _ _) J m
  have hCommon : ∀ᶠ ε : ℝ in 𝓝[>] 0, C * |Real.log ε| ^ p * ε < 1 :=
    (SeedCurve.epsilon_powlog_tendsto C p).eventually_lt_const zero_lt_one
  obtain ⟨ηG, hηG, hGate⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hCommon
  refine ⟨p, C, min ηG (min η (seedRadius (μ 0))), lt_min hηG (lt_min hη (hSeedRadius _)), ?_⟩
  intro ε hε V g hOpen hConvex hNonempty hg
  have he := hε.1
  let G := C * |Real.log ε| ^ p
  let A : ℕ → ℝ := fun k ↦ ε ^ ((k + 5) / 4 : ℝ)
  obtain ⟨budget, hBudget₀, hBudgetStep, hBudget⟩ := hOrders ε
    ⟨he, hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  obtain ⟨S, X₀, u₀, g₀, lam₀, hSε, hSϱ, hSδ, hSetting, hSlow, hStage₀, hα, hβ, hΘ, hStart,
    hGraph, hChart, hAllOrders, hLaw, hClose⟩ := seed (μ 0) ε
      ⟨he, hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩ hOpen hConvex hNonempty hg
  have hScale := (hSetting.member hNonempty.some hNonempty.some_mem).scale
  have heS : 0 < S.ε := hScale.1
  have he₁ : ε ≤ 1 := by rw [← hSε]; exact hScale.2.1.trans (by norm_num)
  have hc : 0 ≤ S.c := (FarResidual.scale_pos heS (hScale.2.1.trans_lt (by norm_num))).le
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
  have hεBudget (k : ℕ) (hk : k ≤ J) : S.ε * budget k ≤ 1 := by
    rw [hSε]
    exact (hBudget k hk).2.2
  have hSeedBudget : seedCoeff (μ 0) * |Real.log ε| ^ seedExp (μ 0) ≤ budget 0 := by
    rw [hBudget₀]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hSeedG := hSeedBudget.trans (hBudget 0 (Nat.zero_le _)).2.1
  have hGrowth (k : ℕ) (hk : k < J) : budget k ≤ budget (k + 1) := by
    have H := (hBudget k hk.le).1
    rw [(hBudgetStep k hk).1]
    calc
      budget k = budget k ^ (1 : ℕ) := (pow_one _).symm
      _ ≤ budget k ^ pStep (μ (k + 1)) := pow_le_pow_right₀ H (le_max_left _ _)
      _ ≤ _ := le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans H) _) (le_max_left _ _)
  have hRawBudget (k : ℕ) (hk : k < J) :
      stepCoeff (μ (k + 1)) * budget k ^ stepExp (μ (k + 1)) ≤ budget (k + 1) := by
    have H := (hBudget k hk.le).1
    rw [(hBudgetStep k hk).1]
    exact mul_le_mul (le_max_right _ _) (pow_le_pow_right₀ H (le_max_right _ _))
      (pow_nonneg (zero_le_one.trans H) _) (zero_le_one.trans (le_max_left _ _))
  have hCoeffG (k : ℕ) (hk : k < J) : stepCoeff (μ (k + 1)) ≤ G := by
    have H := (hBudget k hk.le).1
    have hC : cStep (μ (k + 1)) ≤ budget (k + 1) := by
      rw [(hBudgetStep k hk).1]
      exact le_mul_of_one_le_right (zero_le_one.trans (le_max_left _ _)) (one_le_pow₀ H)
    exact (le_max_right _ _).trans (hC.trans (hBudget (k + 1) (by omega)).2.1)
  let StageAt (k : ℕ) (x : StageFamily P) :=
    IsSettingFamily V L T₀ r₀ ρ₁ N b (μ k) (budget k) S ∧
      IsStageFamily hw V L r₀ ρ₀ ρ₁ 𝔾 b C₀ S (μ k) (budget k) (A k) x
  let Link (k : ℕ) (x y : StageFamily P) :=
    y.α = x.α + x.a ∧ y.β = x.β + x.b ∧
      IsBoundedFamily m (fun _ ↦ G * A k) (Icc 0 S.T ×ˢ V) (y.z - x.z) ∧
      IsSplitSymbol w m (G * ε * A k) ε (univ ×ˢ (Icc 0 S.T ×ˢ V)) S.R (fun v z ↦ y.Θ v z - x.Θ v z)
  have hFirst : StageAt 0 X₀ := by
    refine ⟨setting_mono hSetting le_rfl hSeedBudget (hεBudget 0 (Nat.zero_le _)) heS.le, ?_⟩
    rw [hA₀]
    exact stage_mono hStage₀ le_rfl hSeedBudget heS.le hc ((hA 0).le.trans_eq hA₀)
  have hAdvance (k : ℕ) (hk : k < J) (x : StageFamily P) (hx : StageAt k x) :
      ∃ y, StageAt (k + 1) y ∧ Link k x y := by
    obtain ⟨hSet, hX⟩ := hx
    obtain ⟨hIn, hOrder⟩ := hLoss k hk
    have hGateStep : stepCoeff (μ (k + 1)) * budget k ^ stepExp (μ (k + 1)) * S.ε ^ (1 / 4 : ℝ) ≤ 1 := by
      rw [hSε]
      exact (mul_le_mul_of_nonneg_right (hRawBudget k hk) (Real.rpow_nonneg he.le _)).trans (hBudgetStep k hk).2
    have hxSet := CurveStep.family_setting_mono hSet hIn
    have hxStage := family_stage_mono hX hIn
    obtain ⟨y, hY, hYα, hYβ, hYz, hYΘ⟩ := step (μ (k + 1)) hOpen hConvex hNonempty hSϱ
      (hSδ.le.trans hδStep) hxSet hGateStep (hA k) (hAupper k) hxStage
    rw [hAnext k] at hY
    have hk' : k + 1 ≤ J := by omega
    have hOut := hμ (k + 1) hk'
    have hBG := (hRawBudget k hk).trans (hBudget (k + 1) hk').2.1
    refine ⟨y, ⟨setting_mono hSet hOrder (hGrowth k hk) (hεBudget _ hk') heS.le,
      stage_mono hY le_rfl (hRawBudget k hk) heS.le hc (hA _).le⟩,
      hYα, hYβ, CurveStep.finite_family_mono hYz hOut
        (fun _ _ ↦ mul_le_mul_of_nonneg_right (hCoeffG k hk) (hA k).le), ?_⟩
    have hProd := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBG heS.le) (hA k).le
    have hYΘ' := split_mono hYΘ hOut hProd heS.le
    rw [hSε] at hYΘ'
    exact hYΘ'
  obtain ⟨X, hX₀, hX, hLink⟩ := finite_chain (K := J) (P := StageAt) (Link := Link) hFirst hAdvance
  refine ⟨S, X, u₀, g₀, lam₀, hSε, hSϱ, hSδ,
    setting_mono hSetting (hμ 0 (Nat.zero_le _)) hSeedG hεG heS.le, ?_, ?_,
    hX₀.symm ▸ hα, hX₀.symm ▸ hβ, hLink, ?_, hStart, hGraph, hChart, hAllOrders, hLaw, ?_⟩
  · intro v hv
    exact CurveStep.finite_family_mono (hSlow v hv) (hμ 0 (Nat.zero_le _))
      (fun _ _ ↦ mul_le_mul_of_nonneg_left hSeedG he.le)
  · intro k hk
    exact stage_mono (hX k hk).2 (hμ k hk) (hBudget k hk).2.1 heS.le hc (hA k).le
  · obtain ⟨Θ, hΘTime, hΘBound⟩ := hΘ
    exact ⟨Θ, hX₀.symm ▸ hΘTime, TubeComparison.field_mono hΘBound (hμ 0 (Nat.zero_le _))
      (mul_le_mul_of_nonneg_left hSeedG (sq_nonneg _))⟩
  · exact CurveStep.finite_family_mono hClose (hμ 0 (Nat.zero_le _))
      (fun _ _ ↦ mul_le_mul_of_nonneg_right hSeedG he.le)

end GPFilament
