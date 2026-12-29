/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.Inverse
public import GPFilament.Curve.TameInverse

/-! # The curve equation as a smooth tame problem -/

@[expose] public noncomputable section

open Set Function
open scoped Topology ContDiff InnerProductSpace Matrix

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation:74 v:74 " ×ₑ " v':75 => WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp v')

/-- C11: the curve equation is a smooth tame problem, with constants and a low ball that do not depend on `ε`. -/
theorem uniform_nash_moser {L T R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T) {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T R 𝔞 δ 𝔠 b) :
    ∃ M : ℕ → Seminorm ℝ (graphSpace L T × initialSpace L), IsDataSeminorm Fact.out hT M ∧
      NashMoser.IsGraded (graphSeminorm (L := L) Fact.out hT) ∧ NashMoser.IsGradedComplete (graphSeminorm (L := L) Fact.out hT) ∧ NashMoser.IsGraded (X := graphSpace L T × initialSpace L) M ∧
      ∃ r > 0, r ≤ 1 ∧ ∃ δ₀ > 0, ∃ C : ℕ → ℝ, ∀ {δ 𝔠 : ℝ}, 0 < δ → δ ≤ δ₀ → |𝔠| ≤ c₀ →
        ∃ Φ D Q Ψ S, NashMoser.IsSmoothTameProblem (Y := graphSpace L T × initialSpace L) C r (graphSeminorm (L := L) Fact.out hT) M Φ D Q Ψ S ∧
          IsCurveMap hT 𝔾 δ 𝔠 r b Φ ∧ IsCurveDerivative hT 𝔾 δ 𝔠 r b D :=
  uniform_nash_moser_of_inverse hT h𝔾 hb (linear_curve_inverse hT h𝔾 hb)

end GPFilament

end
