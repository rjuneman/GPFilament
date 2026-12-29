/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.SeedFamily
public import GPFilament.Approximation.CycleFamily
import GPFilament.Approximation.StageInductionFamilyChain

/-! # The finite sequence of filament stages for a family of curves -/

@[expose] public noncomputable section

open Set Filter
open scoped Matrix Topology

namespace GPFilament

open CycleFamily

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation:74 v:74 " ×ₑ " v':75 => WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp v')

/-- A11 (Theorem 3 with the variations of the initial curve): all stages of the iteration for a family of initial curves. The wave of the stage `k` has the size `ε^((k+5)/4)`. One constant, a power of `|log ε|`,
bounds the logarithms in all stages, also for the derivatives in the parameter. -/
theorem stage_induction_family {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀) {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T₀ R 𝔞 δ 𝔠 b) (hflow : ∀ t ∈ Icc 0 T₀, ∀ s, (b t).c' s = deriv (b t).c s ×ₑ deriv (deriv (b t).c) s)
    (hc₀ : ∀ r ≥ 1, |coreConstant w r| ≤ c₀) (Mg : ℕ → ℝ) :
    ∃ r₁ > 0, ∀ r₀ ∈ Ioc 0 r₁, ∃ N : ℕ → ℝ, ∃ ρₘ > 0, ∀ ρ₀ ∈ Ioc 0 ρₘ, ∃ C₀ : ℕ → ℝ, ∃ d > 0, ∀ δ ∈ Ioc 0 d, ∀ ϱ ∈ Ioc 0 (4 / 5 * δ), ∀ J m : ℕ, ∃ (k : ℕ) (C : ℝ), ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
      ∀ {V : Set P} {g : ℝ → P → ℝ² × ℝ}, IsOpen V → Convex ℝ V → V.Nonempty → IsInitialGraph L Mg ε V g →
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
  obtain ⟨rSeed, hrSeed, hSeed⟩ := second_stage_family (P := P) hw hT₀ h𝔾 hb hflow hc₀ Mg
  obtain ⟨rStep, hrStep, hStep⟩ := improve_stage_family (P := P) hw hT₀ h𝔾 hb hc₀
  refine ⟨min rSeed rStep, lt_min hrSeed hrStep, ?_⟩
  intro r₀ hr₀
  obtain ⟨N, ρSeed, hρSeed, hSeed⟩ := hSeed r₀ ⟨hr₀.1, hr₀.2.trans (min_le_left _ _)⟩
  obtain ⟨ρStep, hρStep, hStep⟩ := hStep r₀ ⟨hr₀.1, hr₀.2.trans (min_le_right _ _)⟩ N
  refine ⟨N, min ρSeed ρStep, lt_min hρSeed hρStep, ?_⟩
  intro ρ₀ hρ₀
  exact stage_chain_from_seed hw (SeedInput := IsInitialGraph L Mg)
    (hSeed ρ₀ ⟨hρ₀.1, hρ₀.2.trans (min_le_left _ _)⟩)
    (hStep ρ₀ ⟨hρ₀.1, hρ₀.2.trans (min_le_right _ _)⟩)

end GPFilament
