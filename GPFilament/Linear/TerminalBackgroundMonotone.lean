/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TubeBackground
public import GPFilament.Approximation.EllipticSplit
public import GPFilament.Approximation.StageData
import GPFilament.Linear.TerminalTubePieces
import GPFilament.Approximation.TubeComparison

/-! # Increasing the common background constant and restricting the symbol order -/

@[expose] public noncomputable section

open Set
open scoped ContDiff

namespace GPFilament.TerminalBackground

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem tube_mono {w : ℝ → ℝ} {K J : ℝ} {P : ℕ} {B : FilamentData}
    {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ} (h : IsTubeBackground w K P B μ t) (hKJ : K ≤ J) :
    IsTubeBackground w J P B μ t := by
  have he := h.positive.2.2.1
  have hK := h.positive.1.trans_le h.scales.1
  refine
    { toIsMovingTube := ⟨h.positive,h.frameSmooth,h.fieldSmooth,
        fun τ hτ ↦ TerminalTube.controlled_tube_mono (h.tubes τ hτ) hKJ⟩
      scales := ⟨h.scales.1.trans hKJ,h.scales.2.1,h.scales.2.2.1.trans hKJ,h.scales.2.2.2⟩
      speed_mem := ⟨(inv_anti₀ hK hKJ).trans h.speed_mem.1,h.speed_mem.2.trans hKJ⟩
      curveJets := fun f hf k hk q hq s ↦ (h.curveJets f hf k hk q hq s).trans hKJ
      tangential := fun s ↦ (h.tangential s).trans (mul_le_mul_of_nonneg_right hKJ (by positivity))
      tubeSmooth := h.tubeSmooth
      tubeField := h.tubeField
      phasePeriodic := h.phasePeriodic
      coreJets := ?_
      phaseJets := ?_
      phaseRate := ?_
      modulusJets := ?_ }
  · intro i k q hik hq s y hy
    refine (h.coreJets i k q hik hq s y hy).trans ?_
    split_ifs <;> gcongr
  · intro i k q hi hik hq s y hr hR
    have hr₀ := zero_lt_one.trans_le (h.scales.2.1.trans hr)
    refine (h.phaseJets i k q hi hik hq s y hr hR).trans ?_
    split_ifs <;> gcongr
  · intro k q hk hq hsum s y hy
    refine (h.phaseRate k q hk hq hsum s y hy).trans ?_
    split_ifs <;> first | assumption | exact le_rfl
  · intro i k q hik hq s y hr hR
    have hlog := Real.log_nonneg (h.scales.2.1.trans hr)
    refine (h.modulusJets i k q hik hq s y hr hR).trans ?_
    gcongr

theorem outer_mono {B : FilamentData} {K J t : ℝ} (h : IsOuterBackground K B t)
    (hKJ : K ≤ J) (he : 0 ≤ B.ε) : IsOuterBackground J B t :=
  ⟨h.modulus,fun x hx u i hi q hq ↦ (h.slope x hx u i hi q hq).trans (by gcongr),
    fun x hx ↦ (h.rate x hx).trans (mul_le_mul_of_nonneg_right hKJ (sq_nonneg _))⟩

theorem gauge_mono {B : FilamentData} {K J t : ℝ} (h : IsGaugeBackground K B t)
    (hKJ : K ≤ J) (he : 0 ≤ B.ε) : IsGaugeBackground J B t :=
  ⟨h.smooth,h.material,fun x ↦
    ⟨fun i hi ↦ ((h.velocity x).1 i hi).trans (by gcongr),
      fun i hi ↦ ((h.velocity x).2 i hi).trans (by gcongr)⟩,
    h.support,fun x ↦
    ⟨(h.gauge x).1.trans hKJ,(h.gauge x).2.1.trans (by gcongr),(h.gauge x).2.2⟩,h.outer⟩

theorem split_order {w : ℝ → ℝ} {S : StageSetting} {A : ℝ} {m n : ℕ}
    {f : ℝ × ℝ → ℝ² → ℂ}
    (h : IsSplitSymbol w n A S.ε (univ ×ˢ Icc 0 S.T) S.R f) (hm : m ≤ n) :
    IsSplitSymbol w m A S.ε (univ ×ˢ Icc 0 S.T) S.R f := by
  obtain ⟨f₁,f₂,hf,hf₁,hf₂⟩ := h
  exact ⟨f₁,f₂,hf,TubeComparison.field_mono hf₁ hm le_rfl,TubeComparison.field_mono hf₂ hm le_rfl⟩

end GPFilament.TerminalBackground
