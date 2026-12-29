/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftBackgroundMaterial

/-! # Passage to the smaller comparison radius in the background hypotheses -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.LiftBackground

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem speed_enlarge {w : ℝ → ℝ} {K : ℝ} {P : ℕ} {B : FilamentData}
    {μ : ℝ → ℝ² → ℝ → ℂ} {t C : ℝ} (h : IsTubeBackground w K P B μ t) (hKC : K ≤ C) :
    speed B.γ t ∈ Icc C⁻¹ C :=
  ⟨(inv_anti₀ (h.positive.1.trans_le h.scales.1) hKC).trans h.speed_mem.1,
    h.speed_mem.2.trans hKC⟩

theorem copied_fields {w : ℝ → ℝ} {K : ℝ} {P : ℕ} {B : FilamentData}
    {μ : ℝ → ℝ² → ℝ → ℂ} {t C d' : ℝ} (h : IsTubeBackground w K P B μ t)
    (hg : IsGaugeBackground K B t) (hKC : K ≤ C) (hd' : d' ∈ Ioc 0 B.d)
    (hRate : IsRateBackground w C {B with d := d'} t)
    (hAlong : ∀ s, ∀ y : ℝ², B.r₁ ≤ ‖y‖ → ‖y‖ < 4*d'/B.ε →
      |phaseDrift B.c (B.V · t) (B.Y · t) (B.point t s y) (B.tangent t s)| ≤
        C * (B.ε + B.c * ‖y‖))
    (hResidual : ∀ n ≤ 3, ∀ x, ‖iteratedFDerivWithin ℝ n
      (uncurry (rescaledResidual B.c B.T B.V)) (univ ×ˢ Icc 0 B.T) (x,t)‖ ≤ B.ε ^ 10) :
    IsLiftBackground w C P {B with d := d'} μ t := by
  let B' : FilamentData := {B with d := d'}
  have he := h.positive.2.2.1
  have hd := h.positive.2.2.2
  have hρ := radius_le he hd'.2
  have hR : B'.R ≤ 5 * B.d / B.ε := by
    unfold B' FilamentData.R
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hd'.2 (by norm_num : (0:ℝ) ≤ 4)).trans (by linarith)) he.le
  have hBall : ball (0 : ℝ²) (8*d'/B.ε) ⊆ ball 0 (8*B.d/B.ε) :=
    ball_subset_ball hρ
  refine
    { toIsRateBackground := hRate
      toIsMovingTube := restrict_moving h.toIsMovingTube hd' hKC
      curveJets := fun f hf k hk q hq s ↦ (h.curveJets f hf k hk q hq s).trans hKC
      tubeSmooth := ?_
      tubeField := fun τ ht s y hy ↦
        let hy := h.tubeField τ ht s y (hBall hy)
        ⟨hy.1,hy.2.1⟩
      phasePeriodic := fun τ ht y hy ↦ h.phasePeriodic τ ht y (hBall hy)
      coreJets := ?_
      phaseJets := ?_
      modulusJets := ?_
      material := fun τ ht s y hy ↦ hg.material τ ht s y (ball_subset_ball hR hy)
      alongDrift := hAlong
      residual := hResidual }
  · refine ⟨h.tubeSmooth.1.mono ?_,h.tubeSmooth.2.1.mono ?_,h.tubeSmooth.2.2.mono ?_⟩
    · exact fun _ hp ↦ ⟨⟨hp.1.1,hBall hp.1.2⟩,hp.2⟩
    · exact fun _ hp ↦ ⟨⟨hp.1.1,hBall hp.1.2⟩,hp.2⟩
    · exact fun _ hp ↦ ⟨⟨hp.1.1,hp.1.2.1,hp.1.2.2.trans_le hρ⟩,hp.2⟩
  · intro i k q hik hq s y hy
    refine (h.coreJets i k q hik hq s y hy).trans ?_
    split_ifs <;> first | exact le_rfl | gcongr
  · intro i k q hi hik hq s y hr hy
    refine (h.phaseJets i k q hi hik hq s y hr (hy.trans_le hρ)).trans ?_
    split_ifs <;> first | exact le_rfl | gcongr
  · intro i k q hik hq s y hr hy
    refine (h.modulusJets i k q hik hq s y hr (hy.trans_le hρ)).trans ?_
    have hr₁ := h.scales.2.1.trans hr
    have hl := Real.log_nonneg hr₁
    gcongr

end GPFilament.LiftBackground
