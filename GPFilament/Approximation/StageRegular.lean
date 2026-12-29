/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageRegularField
public import GPFilament.Approximation.StageData
import GPFilament.Approximation.ChartVelocity
import GPFilament.Approximation.ChartForcingInputs
import GPFilament.Approximation.CurveStepBounds

/-! # All-order regularity and finite energy of an approximation stage -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament

open StageRegular

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 600000 in
/-- A9: at fixed `ε` all derivatives of the wave and of the field of a stage are bounded, those of the residual are square integrable, and the field has finite energy. -/
theorem stage_regular {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀) {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T₀ R 𝔞 δ 𝔠 b) (hc₀ : ∀ r ≥ 1, |coreConstant w r| ≤ c₀) :
    ∃ r₁ > 0, ∀ r₀ ∈ Ioc 0 r₁, ∀ (N : ℕ → ℝ) (ρ₀ : ℝ) (C₀ : ℕ → ℝ), ∃ d > 0, ∃ (m : ℕ), ∀ {S : StageSetting} {G A : ℝ} {X : StageData}, S.ϱ ≤ d → S.δ ≤ d → 0 < A →
      IsStageSetting L T₀ r₀ ρ₁ N b m G S → IsStage hw L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m G A X → IsOuterRegular S.T X.α → IsOuterRegular S.T X.β → (∀ k, ∃ B, HasSobolevBound S.T k B X.β) →
        IsOuterRegular S.T X.a ∧ IsOuterRegular S.T X.b ∧ (∀ k, ∃ B, HasSobolevBound S.T k B X.b) ∧ IsSlabBounded T₀ X.U ∧ IsSlabSobolev T₀ (gpResidual S.ε T₀ X.U) ∧
        ∀ t ∈ Icc 0 T₀, MeasureTheory.MemLp (fderiv ℝ (X.U · t)) 2 ∧ MeasureTheory.MemLp (fun x ↦ 1 - ‖X.U x t‖ ^ 2) 2 := by
  obtain ⟨r₁,hr₁,_,hvelocity⟩ := chart_velocity h𝔾
  refine ⟨r₁,hr₁,fun r₀ hr₀ N ρ₀ C₀ ↦ ⟨1,zero_lt_one,1,?_⟩⟩
  intro S G A X _ _ _ hS hX hα hβ hβs
  obtain ⟨hc,_,he,he₁,hδ,_,hlog,_,_,_⟩ := CurveStep.curve_scales hS
  have hT := hS.scale.2.2.1
  have hcT := hS.scale.2.2.2.1
  have hbg := hb _ hlog _ (hc₀ _ hδ)
  have hz : ContDiffOn ℝ ∞ (uncurry X.z) (univ ×ˢ Icc 0 S.T) := by
    have hu := ModulationTime.smooth_mul hc hcT hS.slow.1
    exact (hX.near.1.1.add hu).congr (fun p _ ↦ by
      change X.z p.1 p.2 = X.z p.1 p.2 - S.u p.1 (S.c*p.2) + S.u p.1 (S.c*p.2)
      abel)
  let Γ (s t : ℝ) := (chartGeometry L b S.u S.gᵤ S.lamᵤ s t).1
  let γ (s τ : ℝ) := (chartGeometry L (fun τ ↦ b (S.c*τ)) X.z X.g X.lam s τ).1
  have hΓ : IsConstantSpeedFamily L T₀ Γ := by
    have H := hvelocity (w := w) (R₁ := S.δ/S.ε) (c := 1) (α := fun _ _ ↦ 0) hT₀ he he₁ zero_lt_one (one_mul T₀)
      hbg hS.slow.1 (ChartForcing.graph_small_mono hS.graph.1 hr₀.2)
      (by simpa only [one_mul] using hS.graph.2) contDiffOn_const
    simpa only [Γ,one_mul] using H.1
  have hγ : IsConstantSpeedFamily L S.T γ :=
    (hvelocity (w := w) (R₁ := S.δ/S.ε) hT₀ he he₁ hc hcT hbg hz (ChartForcing.graph_small_mono hX.chart.1 hr₀.2)
      hX.chart.2 hα.smooth).1
  obtain ⟨D,_,hD⟩ := ModulationTime.compact_family hT₀ 0 hΓ.embedded.smooth hΓ.embedded.periodic
  obtain ⟨E,_,hE⟩ := ModulationTime.compact_family hT 0 hγ.embedded.smooth hγ.embedded.periodic
  let M := max 1 (max S.ϱ (max D E))
  have hM : 1 ≤ M := le_max_left _ _
  have hMa : S.ϱ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hΓb (t : ℝ) (ht : t ∈ Icc 0 (S.c*S.T)) (s : ℝ) : ‖Γ s t‖ ≤ M := by
    have hbD : D ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have H : ‖Γ s t‖ ≤ D := by
      simpa only [norm_iteratedFDerivWithin_zero,uncurry] using
        (hD.bound 0 le_rfl (s,t) ⟨mem_univ _,hcT ▸ ht⟩)
    exact H.trans hbD
  have hγb (t : ℝ) (ht : t ∈ Icc 0 S.T) (s : ℝ) : ‖γ s t‖ ≤ M := by
    have hbE : E ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have H : ‖γ s t‖ ≤ E := by
      simpa only [norm_iteratedFDerivWithin_zero,uncurry] using
        (hE.bound 0 le_rfl (s,t) ⟨mem_univ _,ht⟩)
    exact H.trans hbE
  obtain ⟨hfield,houtside,B,B₀,_,_,_,_,_,_,_,hwave⟩ := hX.wave
  obtain ⟨hF,hH,hHb,hU,hR,hen⟩ := field_estimates hT he he₁ hM hMa hΓb
    hγ.embedded.smooth hγ.embedded.periodic hγb hα hβ hβs hX.field.1.1 hX.field.1.2
    hX.field.2 hfield houtside hwave.wave
  obtain ⟨har,hbr,hbs⟩ := regular_wave le_rfl hT hwave hF hH hHb
  exact ⟨har,hbr,hbs,hcT ▸ hU,hcT ▸ hR,hcT ▸ hen⟩

end GPFilament
