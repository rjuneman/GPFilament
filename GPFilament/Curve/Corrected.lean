/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CurveExistence
public import GPFilament.Curve.Inverse
public import GPFilament.Curve.Uniqueness

/-! # Forced families and the corrected curve -/

@[expose] public noncomputable section

open Set Function
open scoped Topology ContDiff InnerProductSpace Matrix

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation:74 v:74 " ×ₑ " v':75 => WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp v')

/-- C13: Corollary 4.9 of the paper, over a background that solves the binormal flow. The residual at the origin is `O(δ)`. For small data there is a unique
solution in a fixed ball, with a tame estimate for differences, and a family of data that is `C²` in a parameter has a `C²` family of solutions. All
constants are independent of `ε`. -/
theorem forced_family {L T R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T) {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T R 𝔞 δ 𝔠 b)
    (hflow : ∀ t ∈ Icc 0 T, ∀ s, (b t).c' s = deriv (b t).c s ×ₑ deriv (deriv (b t).c) s) :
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
              ∀ n, ∀ p ∈ V, NashMoser.IsGradeC2 (graphSeminorm Fact.out hT n) z z' z'' p :=
  forced_family_of_inverse hT h𝔾 hb hflow (linear_curve_inverse hT h𝔾 hb)

/-- C12: Theorem 2 of the paper. For small `ε` the refined motion law has a solution on `[0, T]` that starts at the prescribed curve; it is the only one,
and it is `O(1/|log ε|)`-close to the prescribed flow in every Sobolev norm, together with its time derivatives. -/
theorem corrected_curve {L T δ : ℝ} {γ₀ : ℝ → ℝ → ℝ³} (hγ₀ : IsAdmissibleFlow L T γ₀) {w : ℝ → ℝ} (hw : IsVortexProfile w) (hδ : 0 < δ) :
    ∃ ε₀ > 0, ε₀ < Real.exp (-2) ∧ ∃ C : ℕ → ℝ, ∀ ε ∈ Ioo 0 ε₀, ∃ (γ : ℝ → ℝ → ℝ³) (a : ℝ → ℝ → ℝ),
      SolvesRefinedLaw L T δ ε w γ₀ γ a ∧
      (∀ γ' a', SolvesRefinedLaw L T δ ε w γ₀ γ' a' → ∀ t ∈ Icc 0 T, ∀ s, γ' s t = γ s t) ∧
      ∀ t ∈ Icc 0 T, |speed γ t - 1| ≤ C 0 * |Real.log ε|⁻¹ ∧
        ∀ m j, circleNorm L m (fun s ↦ iteratedDerivWithin j (fun t ↦ γ s t - γ₀ s t) (Icc 0 T) t) ≤ C (m + 2 * j) * |Real.log ε|⁻¹ :=
  have : Fact (0 < L) := ⟨hγ₀.length_pos⟩
  corrected_curve_of_inverse hγ₀ hw hδ (fun h𝔾 hb ↦ linear_curve_inverse hγ₀.time_pos h𝔾 hb) (fun h𝔾 ↦ graph_path_unique h𝔾)

end GPFilament

end
