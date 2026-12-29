/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.Approximation
public import GPFilament.Linear.Uniformity
import GPFilament.Conclusion.ExactBounds
import GPFilament.Linear.LiftRate

/-! # A common linear growth rate for the approximations of arbitrary order -/

@[expose] public noncomputable section

open Set

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The uniform growth assertion for each choice of background constants. -/
def UniformGrowthBounds (w : ℝ → ℝ) : Prop :=
  ∀ (K : ℝ) (P : ℕ), ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ Λ ≥ 0, ∀ {T ε₁ : ℝ} {D : ℝ → TerminalStage}, 0 < T → 0 < ε₁ →
    (∀ ε ∈ Ioo 0 ε₁, ∃ (B : FilamentData) (μ : ℝ → ℝ² → ℝ → ℂ), B.T = T ∧ B.ε = ε ∧ B.d = d ∧ (∀ x, ∀ t ∈ Icc 0 T, B.V x t = (D ε).U (ε • x) t) ∧
      ∀ t ∈ Icc 0 T, IsLiftBackground w K P B μ t ∧ ∀ x, B.c * |B.θ x t| ≤ K) →
      ∃ ε₀ ∈ Ioc 0 ε₁, ∃ C, HasStageLinearBound T Λ C ε₀ D

private theorem weaken_construction {L T : ℝ} {γ₀ : ℝ → ℝ → ℝ³}
    {w : ℝ → ℝ} {N p : ℕ} {M B B' e e' : ℝ} {D : ℝ → TerminalStage}
    (h : IsConstruction L T γ₀ w N M B p e D) (he : e' ≤ e) (hB : B ≤ B') :
    IsConstruction L T γ₀ w N M B' p e' D := by
  refine ⟨?_, h.core, h.modulus, h.exterior⟩
  intro ε hε
  have hs := h.stage ε ⟨hε.1, hε.2.trans_le he⟩
  have hG := mul_le_mul_of_nonneg_right hB (pow_nonneg (abs_nonneg (Real.log ε)) p)
  refine { hs with
    residual_le := fun t ht ↦ (hs.residual_le t ht).trans (mul_le_mul_of_nonneg_right hG (Real.rpow_nonneg hε.1.le _))
    field_le := fun k hk t ht x ↦ (hs.field_le k hk t ht x).trans
      (div_le_div_of_nonneg_right hG (pow_nonneg hε.1.le k))
    curve_le := ?_
    jets_le := ?_
    phase_le := fun k hk hk₁ t ht s ↦ (hs.phase_le k hk hk₁ t ht s).trans hG
    profile_le := fun k hk t ht s y hy ↦ (hs.profile_le k hk t ht s y hy).trans hB }
  · intro t ht s
    have h' := div_le_div_of_nonneg_right hB (abs_nonneg (Real.log ε))
    exact ⟨(hs.curve_le t ht s).1.trans h', (hs.curve_le t ht s).2.trans h'⟩
  · intro k hk t ht s
    obtain ⟨h₁, h₂, h₃⟩ := hs.jets_le k hk t ht s
    exact ⟨h₁.trans hB, h₂.trans hB, h₃.trans hB⟩

/-- The order-independent rate in the linear estimate, given uniform growth for the backgrounds. -/
theorem linear_estimate_of_growth {L T : ℝ} {γ₀ : ℝ → ℝ → ℝ³} (hγ₀ : IsAdmissibleFlow L T γ₀) {w : ℝ → ℝ} (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r)
    (hGrowth : UniformGrowthBounds w) :
    ∃ Λ ≥ 0, ∀ (N : ℕ) (M : ℝ), ∃ (δ B ε₀ : ℝ) (P : ℕ) (D : ℝ → TerminalStage) (γ₁ : ℝ → ℝ → ℝ → ℝ³) (a : ℝ → ℝ → ℝ → ℝ), 0 < δ ∧ δ < r ∧ 0 < ε₀ ∧
      IsConstruction L T γ₀ w N M B P ε₀ D ∧ HasStageLinearBound T Λ B ε₀ D ∧ ∀ ε ∈ Ioo 0 ε₀, SolvesRefinedLaw L T δ ε w γ₀ (γ₁ ε) (a ε) ∧
        ∀ t ∈ Icc 0 T, sobolevNorm L N (fun s ↦ (D ε).Γ s t - γ₁ ε s t) ≤ B * ε * |Real.log ε| ^ P := by
  obtain ⟨δ, hδ, K, P, d₁, hd₁, hApprox⟩ := arbitrary_approximation hγ₀ hw hr
  obtain ⟨d₀, hd₀, hUniform⟩ := hGrowth K P
  let d := min d₀ d₁
  have hd : 0 < d := lt_min hd₀ hd₁
  obtain ⟨Λ, hΛ, hUniform⟩ := hUniform d ⟨hd, min_le_left _ _⟩
  refine ⟨Λ, hΛ, ?_⟩
  intro N M
  obtain ⟨B, e, p, D, γ₁, a, he, hCon, hApprox⟩ := hApprox d ⟨hd, min_le_right _ _⟩ N M
  obtain ⟨e', he', C, hLinear⟩ := hUniform hγ₀.time_pos he (fun ε hε ↦ (hApprox ε hε).2)
  let A := max B C
  have hBA : B ≤ A := le_max_left _ _
  have hCA : C ≤ A := le_max_right _ _
  refine ⟨δ, A, e', p, D, γ₁, a, hδ.1, hδ.2, he'.1,
    weaken_construction hCon he'.2 hBA, ?_, ?_⟩
  · intro ε hε
    exact ExactBounds.linear_bound_mono hγ₀.time_pos (hLinear ε hε)
      (mul_le_mul_of_nonneg_right hCA (Real.rpow_nonneg hε.1.le _))
  · intro ε hε
    obtain ⟨hLaw, hClose⟩ := (hApprox ε ⟨hε.1, hε.2.trans_le he'.2⟩).1
    refine ⟨hLaw, fun t ht ↦ (hClose t ht).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBA hε.1.le) (pow_nonneg (abs_nonneg _) _)

/-- L18, for smooth solutions: the approximations of every order can be taken with one rate `Λ` in the linear estimate. The main theorems use this version
through `linear_estimate_of_growth`; Theorem 4 of the paper, with general forcings, is `linear_estimate_mild`. -/
theorem linear_estimate {L T : ℝ} {γ₀ : ℝ → ℝ → ℝ³} (hγ₀ : IsAdmissibleFlow L T γ₀) {w : ℝ → ℝ} (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r) :
    ∃ Λ ≥ 0, ∀ (N : ℕ) (M : ℝ), ∃ (δ B ε₀ : ℝ) (P : ℕ) (D : ℝ → TerminalStage) (γ₁ : ℝ → ℝ → ℝ → ℝ³) (a : ℝ → ℝ → ℝ → ℝ), 0 < δ ∧ δ < r ∧ 0 < ε₀ ∧
      IsConstruction L T γ₀ w N M B P ε₀ D ∧ HasStageLinearBound T Λ B ε₀ D ∧ ∀ ε ∈ Ioo 0 ε₀, SolvesRefinedLaw L T δ ε w γ₀ (γ₁ ε) (a ε) ∧
        ∀ t ∈ Icc 0 T, sobolevNorm L N (fun s ↦ (D ε).Γ s t - γ₁ ε s t) ≤ B * ε * |Real.log ε| ^ P :=
  linear_estimate_of_growth hγ₀ hw hr (uniform_growth hw)

end GPFilament
