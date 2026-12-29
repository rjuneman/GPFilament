/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageData
import GPFilament.Approximation.TubeStepStage
import GPFilament.Approximation.CycleWaveBounds

/-! # Restriction of derivative order and enlargement of the stage bounds -/

@[expose] public noncomputable section

open Set

namespace GPFilament.StageInduction

open CurveStep

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem setting_mono {L T r ρ G H : ℝ} {S : StageSetting} {b : ℝ → Background}
    {N : ℕ → ℝ} {m n : ℕ} (h : IsStageSetting L T r ρ N b n G S)
    (hm : m ≤ n) (hGH : G ≤ H) (hεH : S.ε * H ≤ 1) :
    IsStageSetting L T r ρ N b m H S := by
  have B := CurveStep.setting_mono h hm
  obtain ⟨h₁, hlog, ht, hlogt, hlogr, hr, _⟩ := h.logs
  exact ⟨B.scale, ⟨h₁.trans hGH, hlog.trans hGH, ht.trans hGH, hlogt.trans hGH, hlogr.trans hGH,
    hr.trans (mul_le_mul_of_nonneg_right hGH h.scale.2.2.2.2.1.le), hεH⟩,
    B.graph, B.small, B.slow,
    finite_family_mono B.forcing.1 le_rfl (fun _ _ ↦ mul_le_mul_of_nonneg_left hGH h.scale.1.le),
    B.forcing.2⟩

private theorem wave_budget_mono {ε T A B D E : ℝ} {m : ℕ}
    {F H a b : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (h : IsOuterWave ε T m A B D F H a b) (hDE : D ≤ E) : IsOuterWave ε T m A B E F H a b :=
  ⟨h.smooth, h.initial, h.wave, h.amplitude, h.value, h.gradient, h.rate, h.size,
    ⟨CycleWave.slab_mono h.size_rate.1 le_rfl hDE, CycleWave.sobolev_mono h.size_rate.2 le_rfl hDE⟩⟩

theorem stage_mono {w : ℝ → ℝ} {hw : IsVortexProfile w} {L r₀ ρ₀ ρ₁ G H A : ℝ} [Fact (0 < L)]
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)}
    {b : ℝ → Background} {C₀ : ℕ → ℝ} {S : StageSetting} {m n : ℕ} {X : StageData}
    (h : IsStage hw L r₀ ρ₀ ρ₁ 𝔾 b C₀ S n G A X) (hm : m ≤ n) (hGH : G ≤ H)
    (hε : 0 ≤ S.ε) (hc : 0 ≤ S.c) (hA : 0 ≤ A) :
    IsStage hw L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m H A X := by
  have h' := TubeStep.stage_mono h hm
  have mul_bound (x : ℝ) (hx : 0 ≤ x) : x * G ≤ x * H := mul_le_mul_of_nonneg_left hGH hx
  have hNear := mul_bound (S.ε ^ (5 / 4 : ℝ)) (Real.rpow_nonneg hε _)
  have hRate := mul_bound (S.c * S.ε ^ (5 / 4 : ℝ)) (mul_nonneg hc (Real.rpow_nonneg hε _))
  have hRest := mul_bound (S.ε * A) (mul_nonneg hε hA)
  have hCorr := mul_bound (S.ε ^ 2) (sq_nonneg _)
  have hBase : IsStageBase w L r₀ ρ₁ 𝔾 b S m H A X := by
    have B := h'.toIsStageBase
    refine ⟨B.chart, B.start,
      ⟨finite_family_mono B.near.1 le_rfl (fun _ _ ↦ hNear),
        finite_family_mono B.near.2 le_rfl (fun _ _ ↦ hRate)⟩,
      ⟨finite_family_mono B.rest.1 le_rfl (fun _ _ ↦ hRest), B.rest.2⟩,
      ⟨B.outer.1, fun k hk hk' v hv ↦ (B.outer.2 k hk hk' v hv).trans hNear⟩, ?_⟩
    obtain ⟨h₀, hP, hCut, hΘ⟩ := B.correction
    exact ⟨h₀,hP,hCut,TubeComparison.field_mono hΘ le_rfl hCorr⟩
  refine ⟨hBase, h'.field, ?_, ?_⟩
  · obtain ⟨he, he', B, β₀, hB, hBε, hBA, hβ₀, hβε, hβB, hβ, hWave⟩ := h'.wave
    exact ⟨he, he', B, β₀, hB, hBε.trans hCorr, hBA.trans (mul_bound A hA), hβ₀,
      hβε.trans hCorr, hβB.trans (mul_bound _ (mul_nonneg (pow_nonneg hε _) hA)), hβ,
      wave_budget_mono hWave hRest⟩
  · obtain ⟨Φ, βₐ, hΦ, hField, hχ, hR, A', hA'₀, hA'₁, hA'ε, hTail⟩ := h'.tube
    exact ⟨Φ, βₐ, hΦ, hField, hχ,
      TubeComparison.field_mono hR le_rfl (mul_bound _ (mul_nonneg (sq_nonneg _) hA)),
      A', hA'₀, hA'₁, hA'ε, hTail.mono le_rfl (mul_bound _ (mul_nonneg (pow_nonneg hε _) hA'₀))⟩

end GPFilament.StageInduction
