/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.ChartCoefficients
public import GPFilament.Curve.Evolution
public import GPFilament.Curve.PathUniqueness

/-! # Uniqueness for paths of small graphs -/

@[expose] public noncomputable section

open Set Function
open scoped Topology ContDiff InnerProductSpace Matrix

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation:74 v:74 " ×ₑ " v':75 => WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp v')

/-- C16: two smooth paths of small graphs that solve the curve equation and agree at time zero are equal. The radius `ρ₂` does not depend on the interval
or on `ε`. -/
theorem graph_path_unique {L R ρ ρ₁ : ℝ} [Fact (0 < L)] {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) :
    ∃ ρ₂ > 0, ρ₂ ≤ ρ ∧ ∀ {T 𝔞 δ 𝔠 : ℝ} {b : ℝ → Background} {f f' : ℝ → ℝ → ℝ²} {β β' : ℝ → ℝ} {g g' : ℝ → ℝ → ℝ} {lam lam' : ℝ → ℝ},
      0 < T → 0 < δ → δ ≤ 1 / 2 → IsBackgroundPath L T R 𝔞 δ 𝔠 b → IsGraphPath L T ρ₂ ρ₁ b f β g lam → IsGraphPath L T ρ₂ ρ₁ b f' β' g' lam' →
      (∀ t ∈ Icc 0 T, toCircle L (fun s ↦ (derivWithin (f s) (Icc 0 T) t, derivWithin β (Icc 0 T) t)) =
        𝔾 (toCircle L fun s ↦ (stateJet (f · t) (β t) s, backgroundJet (b t) δ 𝔠 s))) →
      (∀ t ∈ Icc 0 T, toCircle L (fun s ↦ (derivWithin (f' s) (Icc 0 T) t, derivWithin β' (Icc 0 T) t)) =
        𝔾 (toCircle L fun s ↦ (stateJet (f' · t) (β' t) s, backgroundJet (b t) δ 𝔠 s))) →
      (∀ s, f s 0 = f' s 0) → β 0 = β' 0 → ∀ t ∈ Icc 0 T, (∀ s, f s t = f' s t) ∧ β t = β' t :=
  graph_path_unique_of_chart h𝔾 (linear_chart_equation h𝔾) (chart_coefficients h𝔾)

end GPFilament

end
