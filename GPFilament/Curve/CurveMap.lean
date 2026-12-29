/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CurveMapTame
public import GPFilament.Curve.CurveMapOrigin

/-! # Tameness of the curve map -/

@[expose] public noncomputable section

open Set
open scoped ContDiff InnerProductSpace Matrix

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation:74 v:74 " ×ₑ " w:75 => WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp w)

/-- C15: the curve map has two derivatives on a ball in the lowest grade, with tame bounds. The ball and the constants do not depend on `ε`. -/
theorem curve_map_tame {L T R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T) {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T R 𝔞 δ 𝔠 b) :
    ∃ M : ℕ → Seminorm ℝ (graphSpace L T × initialSpace L), IsDataSeminorm Fact.out hT M ∧
      NashMoser.IsGraded (graphSeminorm (L := L) Fact.out hT) ∧ NashMoser.IsGradedComplete (graphSeminorm (L := L) Fact.out hT) ∧
      NashMoser.IsGraded (X := graphSpace L T × initialSpace L) M ∧
      ∃ r > 0, r ≤ 1 ∧ ∃ C : ℕ → ℝ, ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → ∃ Φ D Q,
        NashMoser.IsTameMap (Y := graphSpace L T × initialSpace L) C r (graphSeminorm (L := L) Fact.out hT) M Φ D Q ∧
          IsCurveMap hT 𝔾 δ 𝔠 r b Φ ∧ IsCurveDerivative hT 𝔾 δ 𝔠 r b D := by
  refine ⟨CurveMap.dataSeminorm Fact.out hT, CurveMap.dataSeminorm_spec Fact.out hT,
    CurveMap.graph_graded Fact.out hT, CurveMap.graph_complete Fact.out hT,
    CurveMap.data_graded Fact.out hT, ?_⟩
  by_cases hc : 0 ≤ c₀
  · obtain ⟨r, hr, hr₁, hs⟩ := CurveMap.graph_small (L := L) Fact.out hT h𝔾.pos.1
    let S : CurveMap.Setup (L := L) hT := ⟨R,ρ,ρ₁,𝔞,c₀,U,𝔾,h𝔾,b,hb,hc,r,hr,hr₁,hs⟩
    obtain ⟨C,hC⟩ := S.tame
    exact ⟨r,hr,hr₁,C,fun δ hδ 𝔠 h𝔠 ↦ ⟨S.residual hδ h𝔠,S.firstDerivative hδ h𝔠,
      S.secondDerivative hδ h𝔠,hC δ hδ 𝔠 h𝔠,S.residual_spec hδ h𝔠,S.derivative_spec hδ h𝔠⟩⟩
  · exact ⟨1,zero_lt_one,le_rfl,fun _ ↦ 1,fun _ _ 𝔠 h𝔠 ↦ (hc ((abs_nonneg 𝔠).trans h𝔠)).elim⟩

/-- C15: over a background that solves the binormal flow the residual at the origin is `O(δ)` in every grade. -/
theorem curve_map_origin {L T R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T) {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T R 𝔞 δ 𝔠 b)
    (hflow : ∀ t ∈ Icc 0 T, ∀ s, (b t).c' s = deriv (b t).c s ×ₑ deriv (deriv (b t).c) s) :
    ∃ C : ℕ → ℝ, ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → ∀ {r : ℝ} {M : ℕ → Seminorm ℝ (graphSpace L T × initialSpace L)}
      {Φ : graphSpace L T → graphSpace L T × initialSpace L}, 0 ≤ r → IsDataSeminorm Fact.out hT M → IsCurveMap hT 𝔾 δ 𝔠 r b Φ →
        ∀ n, M n (Φ 0) ≤ C n * δ := by
  by_cases hc : 0 ≤ c₀
  · obtain ⟨r, hr, hr₁, hs⟩ := CurveMap.graph_small (L := L) Fact.out hT h𝔾.pos.1
    let S : CurveMap.Setup (L := L) hT := ⟨R,ρ,ρ₁,𝔞,c₀,U,𝔾,h𝔾,b,hb,hc,r,hr,hr₁,hs⟩
    exact S.origin hflow
  · exact ⟨fun _ ↦ 1,fun _ _ 𝔠 h𝔠 ↦ (hc ((abs_nonneg 𝔠).trans h𝔠)).elim⟩

end GPFilament

end
