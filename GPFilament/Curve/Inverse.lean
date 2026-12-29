/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.ChartCoefficients
public import GPFilament.Curve.Evolution
public import GPFilament.Curve.LinearInverse

/-! # The tame inverse of the linearised curve equation -/

@[expose] public noncomputable section

open Set Function
open scoped Topology ContDiff InnerProductSpace Matrix

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation:74 v:74 " ×ₑ " v':75 => WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp v')

/-- C10: the linearised curve equation has a unique smooth solution, with the loss of 20 derivatives and with constants that do not depend on `ε`
(Proposition 4.8). -/
theorem linear_curve_inverse {L T R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T) {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T R 𝔞 δ 𝔠 b) :
    ∃ r > 0, ∃ δ₀ > 0, ∃ C : ℕ → ℝ, ∀ {δ 𝔠 r' : ℝ} {M : ℕ → Seminorm ℝ (graphSpace L T × initialSpace L)}
      {D : graphSpace L T → graphSpace L T → graphSpace L T × initialSpace L}, r' ≤ r → 0 < δ → δ ≤ δ₀ → |𝔠| ≤ c₀ → IsDataSeminorm Fact.out hT M →
      IsCurveDerivative hT 𝔾 δ 𝔠 r' b D → ∀ z, graphSeminorm Fact.out hT 0 z ≤ r' → ∀ d, ∃ w, D z w = d ∧
        (∀ w', D z w' = d → w' = w) ∧ ∀ n, graphSeminorm Fact.out hT n w ≤ C n * (M (n + 1) d + (1 + graphSeminorm Fact.out hT (n + 1) z) * M 1 d) :=
  linear_curve_inverse_of_chart hT h𝔾 hb (linear_chart_equation h𝔾) (chart_coefficients h𝔾)

end GPFilament

end
