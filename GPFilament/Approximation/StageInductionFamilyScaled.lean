/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageInductionFamilyChain
import GPFilament.Approximation.InitialGraphFamilyScale
import GPFilament.Approximation.SeedFamily

/-! # The finite stage induction for initial graphs in a fixed-size neighbourhood -/

@[expose] public noncomputable section

open Set
open scoped Matrix

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation:74 v:74 " ×ₑ " v':75 => WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp v')

/-- A11: `stage_induction_family` for initial graphs in a neighbourhood of fixed size: all stages of the iteration, with one constant for the logarithms. -/
theorem stage_induction_family_scaled {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀) {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T₀ R 𝔞 δ 𝔠 b) (hflow : ∀ t ∈ Icc 0 T₀, ∀ s, (b t).c' s = deriv (b t).c s ×ₑ deriv (deriv (b t).c) s)
    (hc₀ : ∀ r ≥ 1, |coreConstant w r| ≤ c₀) :
    ∃ r₁ > 0, ∀ r₀ ∈ Ioc 0 r₁, ∃ (k_g : ℕ) (a_g : ℝ), 0 < a_g ∧
      ∀ Mg : ℕ → ℝ, ∃ N : ℕ → ℝ, ∃ ρₘ > 0, ∀ ρ₀ ∈ Ioc 0 ρₘ, ∃ C₀ : ℕ → ℝ, ∃ d > 0, ∀ δ ∈ Ioc 0 d, ∀ ϱ ∈ Ioc 0 (4 / 5 * δ), ∀ J m : ℕ, ∃ (k : ℕ) (C : ℝ), ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
      ∀ {V' : Set P} {g' : ℝ → P → ℝ² × ℝ} {σ paramScale : ℝ},
        IsOpen V' → Convex ℝ V' → V'.Nonempty → σ ∈ Ioc 0 1 → paramScale ∈ Ioc 0 1 → σ * paramScale ≤ ε →
        IsSmallInitialGraph L k_g a_g σ Mg V' g' →
        let V : Set P := {p | paramScale • p ∈ V'}
        let g : ℝ → P → ℝ² × ℝ := fun s p ↦ g' s (paramScale • p)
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
  obtain ⟨rSeed, hrSeed, hSeed⟩ := second_stage_family_scaled (P := P) hw hT₀ h𝔾 hb hflow hc₀
  obtain ⟨rStep, hrStep, hStep⟩ := improve_stage_family (P := P) hw hT₀ h𝔾 hb hc₀
  refine ⟨min rSeed rStep, lt_min hrSeed hrStep, ?_⟩
  intro r₀ hr₀
  obtain ⟨kg,ag,hag,hSeed⟩ := hSeed r₀ ⟨hr₀.1, hr₀.2.trans (min_le_left _ _)⟩
  refine ⟨kg,ag,hag,?_⟩
  intro Mg
  obtain ⟨N, ρSeed, hρSeed, hSeed⟩ := hSeed Mg
  obtain ⟨ρStep, hρStep, hStep⟩ := hStep r₀ ⟨hr₀.1, hr₀.2.trans (min_le_right _ _)⟩ N
  refine ⟨N, min ρSeed ρStep, lt_min hρSeed hρStep, ?_⟩
  intro ρ₀ hρ₀
  let Input (ε : ℝ) (V : Set P) (g : ℝ → P → ℝ² × ℝ) : Prop :=
    ∃ (V' : Set P) (g' : ℝ → P → ℝ² × ℝ) (σ paramScale : ℝ),
      IsOpen V' ∧ Convex ℝ V' ∧ V'.Nonempty ∧ σ ∈ Ioc 0 1 ∧ paramScale ∈ Ioc 0 1 ∧
        σ * paramScale ≤ ε ∧ IsSmallInitialGraph L kg ag σ Mg V' g' ∧
        V = {p | paramScale • p ∈ V'} ∧ g = fun s p ↦ g' s (paramScale • p)
  have hAdapter : ∃ C₁ : ℕ → ℝ, ∀ C₀ : ℕ → ℝ, (∀ n, C₁ n ≤ C₀ n) →
      ∃ d > 0, ∀ δ ∈ Ioc 0 d, ∀ ϱ ∈ Ioc 0 (4 / 5 * δ), ∀ m : ℕ, ∃ (k : ℕ) (C : ℝ), ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
        ∀ {V : Set P} {g : ℝ → P → ℝ² × ℝ}, IsOpen V → Convex ℝ V → V.Nonempty → Input ε V g →
        ∃ (S : SettingFamily P) (X : StageFamily P) (u₀ : ℝ → ℝ × P → ℝ² × ℝ) (g₀ : ℝ → ℝ × P → ℝ) (lam₀ : ℝ × P → ℝ),
          let G : ℝ := C * |Real.log ε| ^ k
          let K : Set (ℝ × P) := Icc 0 T₀ ×ˢ V
          S.ε = ε ∧ S.ϱ = ϱ ∧ S.δ = δ ∧ IsSettingFamily V L T₀ r₀ ρ₁ N b m G S ∧ HasSlowVariation V T₀ m (ε * G) S.u ∧ IsStageFamily hw V L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m G (ε ^ (5 / 4 : ℝ)) X ∧ X.α = 0 ∧ X.β = 0 ∧
          (∃ Θ₀ : ℝ × (ℝ × P) → ℝ² → ℂ, (∀ s, ∀ τ ∈ Icc 0 S.T, ∀ p ∈ V, ∀ y, X.Θ (s, (τ, p)) y = Θ₀ (s, (S.c * τ, p)) y) ∧ IsFieldSymbol w m (ε ^ 2 * G) 0 0 (univ ×ˢ K) S.R Θ₀) ∧
          (∀ p ∈ V, ∀ s, u₀ s (0, p) = g s p ∧ S.u s (0, p) = g s p) ∧ IsGraphFamily L r₀ K u₀ ∧ IsChartFamily L ρ₁ K (fun v ↦ b v.1) u₀ g₀ lam₀ ∧ (∀ j, IsBoundedFamily j N K u₀ ∧ HasSlowVariation V T₀ j (ε * N j) u₀) ∧
          (∀ p ∈ V, ∀ s, ∀ t ∈ Icc 0 T₀, chartDefect L 1 |Real.log ε|⁻¹ (coreConstant w (δ / ε)) T₀ 𝔾 b (fun s t ↦ u₀ s (t, p)) (fun s t ↦ g₀ s (t, p)) (fun t ↦ lam₀ (t, p)) 0 s t = 0) ∧
          IsBoundedFamily m (fun _ ↦ G * ε) K (S.u - u₀) := by
    obtain ⟨C₁,hSeed⟩ := hSeed ρ₀ ⟨hρ₀.1,hρ₀.2.trans (min_le_left _ _)⟩
    refine ⟨C₁,?_⟩
    intro C₀ hC₀
    obtain ⟨d,hd,hSeed⟩ := hSeed C₀ hC₀
    refine ⟨d,hd,?_⟩
    intro δ hδ ϱ hϱ m
    obtain ⟨k,C,e,he,hSeed⟩ := hSeed δ hδ ϱ hϱ m
    refine ⟨k,C,e,he,?_⟩
    intro ε hε V g _ _ _ h
    obtain ⟨V',g',σ,scale,hOpen,hConv,hNe,hσ,hScalePos,hScale,hGraph,rfl,rfl⟩ := h
    exact hSeed ε hε hOpen hConv hNe hσ hScalePos hScale hGraph
  obtain ⟨C₀,d,hd,H⟩ := stage_chain_from_seed hw (SeedInput := Input) hAdapter
    (hStep ρ₀ ⟨hρ₀.1,hρ₀.2.trans (min_le_right _ _)⟩)
  refine ⟨C₀,d,hd,?_⟩
  intro δ hδ ϱ hϱ J m
  obtain ⟨k,C,e,he,H⟩ := H δ hδ ϱ hϱ J m
  refine ⟨k,C,e,he,?_⟩
  intro ε hε V' g' σ scale hOpen hConv hNe hσ hScalePos hScale hGraph
  have hV := isOpen_parameter_dilation hOpen scale
  have hVc := convex_parameter_dilation hConv scale
  have hVn := nonempty_parameter_dilation hNe hScalePos.1.ne'
  exact H ε hε hV hVc hVn ⟨V',g',σ,scale,hOpen,hConv,hNe,hσ,hScalePos,hScale,hGraph,rfl,rfl⟩

end GPFilament
