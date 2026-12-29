/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.ForcedEnergy
public import GPFilament.Linear.Linear
import GPFilament.Linear.LiftRate

/-! # Uniform growth of the linear stage over a common family of backgrounds -/

@[expose] public noncomputable section

open Set

namespace GPFilament

open ForcedEnergy

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The uniform stage bound from the lift coefficient rate bounds. -/
theorem uniform_growth_from_lift_rate {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ)
    (hLift : LiftRateBounds w K P) : ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ Λ ≥ 0, ∀ {T ε₁ : ℝ} {D : ℝ → TerminalStage}, 0 < T → 0 < ε₁ →
    (∀ ε ∈ Ioo 0 ε₁, ∃ (B : FilamentData) (μ : ℝ → ℝ² → ℝ → ℂ), B.T = T ∧ B.ε = ε ∧ B.d = d ∧ (∀ x, ∀ t ∈ Icc 0 T, B.V x t = (D ε).U (ε • x) t) ∧
      ∀ t ∈ Icc 0 T, IsLiftBackground w K P B μ t ∧ ∀ x, B.c * |B.θ x t| ≤ K) →
      ∃ ε₀ ∈ Ioc 0 ε₁, ∃ C, HasStageLinearBound T Λ C ε₀ D := by
  obtain ⟨d₀, hd₀, hE⟩ := forced_energy_from_lift_rate hw K P hLift
  refine ⟨d₀, hd₀, ?_⟩
  intro d hd
  obtain ⟨g, _, C, hC, e, he, hE⟩ := hE d hd
  refine ⟨C/2, by positivity, ?_⟩
  intro T ε₁ D hT hε₁ hB
  let ε₀ := min ε₁ (min e (Real.exp (-1)))
  have h₀ : ε₀ ∈ Ioc 0 ε₁ := ⟨lt_min hε₁ (lt_min he (Real.exp_pos _)), min_le_left _ _⟩
  have h₁ : ε₀ ≤ Real.exp (-1) := (min_le_right _ _).trans (min_le_right _ _)
  have h₂ : ε₀ ≤ e := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨ε₀, h₀, stage_linear_of_energy hT (by positivity) hC.le h₁ ?_⟩
  intro ε hε F Φ hF hΦ hΦ₀ hEq
  obtain ⟨B, μ, hBT, hBε, hBd, hV, HB⟩ := hB ε ⟨hε.1, hε.2.trans_le h₀.2⟩
  have hc : B.c = ε^2 * |Real.log ε| := by rw [FilamentData.c, hBε]
  have hEqB : IsSchrodingerSolution B.c B.T (fun x t ↦ 1 - 2 * ‖B.V x t‖ ^ 2)
      (fun x t ↦ -B.V x t ^ 2) F Φ := by
    intro x t ht
    dsimp only
    rw [hBT, hc, hV x t (hBT ▸ ht)]
    exact hEq x t (hBT ▸ ht)
  have hεe : B.ε ≤ e := hBε.symm ▸ hε.2.le.trans h₂
  have ⟨hzero, htime⟩ := hE (B := B) (μ := μ)
    (fun t ht ↦ HB t (hBT ▸ ht)) hBd hεe (hBT.symm ▸ hF) (hBT.symm ▸ hΦ) hEqB
  let Q (t : ℝ) := B.fullEnergy t g (Φ · t)
  have htime' (t : ℝ) (ht : t ∈ Icc 0 T) :
      0 ≤ Q t ∧ (ε^2 * |Real.log ε|)^2 * hNorm 1 (Φ · t)^2 ≤ C*Q t ∧
        ∃ v, HasDerivWithinAt Q v (Icc 0 T) t ∧
          v ≤ C * (|Real.log ε| *Q t + (ε^2 * |Real.log ε|)⁻¹*√(Q t)*hNorm 1 (F · t)) := by
    simpa only [hBT, hBε, hc, Q] using htime t (hBT.symm ▸ ht)
  choose q' hq' hqbound using fun t ht ↦ (htime' t ht).2.2
  let Q' (t : ℝ) := if ht : t ∈ Icc 0 T then q' t ht else 0
  refine ⟨Q, Q', fun t ht ↦ (hq' t ht).continuousWithinAt, hzero hΦ₀, ?_, ?_, ?_⟩
  · intro t ht
    have hs := Ioo_subset_Icc_self ht
    simp only [Q', dite_eq_left hs]
    exact (hq' t hs).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  · intro t ht
    exact ⟨(htime' t ht).1, (htime' t ht).2.1⟩
  · intro t ht
    have hs := Ioo_subset_Icc_self ht
    dsimp only [Q']
    rw [dite_eq_left hs]
    refine (hqbound t hs).trans_eq ?_
    ring

/-- L17 (Lemma 8.12): the linear estimate about a family of approximations with a common background structure. The rate `Λ` depends only on the constants `K`, `P` of this structure and on
the radius `d`, so it does not depend on the orders of the approximation. -/
theorem uniform_growth {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) : ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ Λ ≥ 0, ∀ {T ε₁ : ℝ} {D : ℝ → TerminalStage}, 0 < T → 0 < ε₁ →
    (∀ ε ∈ Ioo 0 ε₁, ∃ (B : FilamentData) (μ : ℝ → ℝ² → ℝ → ℂ), B.T = T ∧ B.ε = ε ∧ B.d = d ∧ (∀ x, ∀ t ∈ Icc 0 T, B.V x t = (D ε).U (ε • x) t) ∧
      ∀ t ∈ Icc 0 T, IsLiftBackground w K P B μ t ∧ ∀ x, B.c * |B.θ x t| ≤ K) →
      ∃ ε₀ ∈ Ioc 0 ε₁, ∃ C, HasStageLinearBound T Λ C ε₀ D :=
  uniform_growth_from_lift_rate hw K P (lift_rate hw K P)

end GPFilament
