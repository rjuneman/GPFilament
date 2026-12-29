/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftStaticEnvelopes
import GPFilament.Linear.RegionalGeometry
import GPFilament.Linear.RegionalTubeEnergy
import GPFilament.Linear.ProjectionsSizes
import GPFilament.Linear.PairingEnvelopes

/-! # The mixed estimate from the two parts of the lift source -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Real
open scoped ContDiff

namespace GPFilament.LiftStatic

open TubePairing

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem static_mixed_from_envelopes {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ)
    (P : ℕ) :
    ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∀ {M : ℝ}, 0 ≤ M → ∃ C ≥ 0, ∃ ε₀ > 0, ∀ {B : FilamentData} {t : ℝ},
      IsStaticBackground w K B t → B.d = d → B.ε ≤ ε₀ →
      ∀ {a : ℝ → ℝ²}, ContDiff ℝ ∞ a →
        ∀ {G₀ G₁ : ℝ → ℝ² → ℂ},
          HasSourceEnvelope B t G₀ a (M * (B.ε ^ 2 * (1 + |Real.log B.ε|) ^ 2))
            (fun r ↦ M * staticPhase B.ε r) (fun r ↦ M * staticAmplitude B.ε r) →
          HasSourceEnvelope B t G₁ (fun s ↦ B.ε • deriv a s) (M * B.ε)
            (fun r ↦ M * derivativePhase B.ε P r) (fun r ↦ M * derivativeAmplitude B.ε r) →
          ∀ {u : ℝ³ → ℂ}, IsSobolevSmooth u →
            |sourcePairing B t G₀ u + sourcePairing B t G₁ u| ≤
              C * B.ε * (√(B.coeffSq a) +
                |Real.log B.ε| * √(B.coeffSq (fun s ↦ B.ε • deriv a s))) *
                  √(B.transverseEnergy t w u + B.farForm t u) := by
  obtain ⟨δ,hδ,hpair⟩ := sourcePairing_bound hw K
  obtain ⟨C,hC,e₁,he₁,hsize⟩ := block_envelopes P
  refine ⟨min δ 1,lt_min hδ zero_lt_one,?_⟩
  intro d hd M hM
  obtain ⟨J,hJ,e₂,he₂,hJpair⟩ := hpair d ⟨hd.1,hd.2.trans (min_le_left _ _)⟩
  refine ⟨J * M * C,by positivity,min e₁ (min e₂ (min (1 / 4) (Real.exp (-1)))),
    lt_min he₁ (lt_min he₂ (lt_min (by norm_num) (Real.exp_pos _))),?_⟩
  intro B t H hBd he a ha G₀ G₁ hG₀ hG₁ u hu
  have he' := H.scales.2.2.2.1
  have he₁' := he.trans (min_le_left _ _)
  have he₂' := he.trans ((min_le_right _ _).trans (min_le_left _ _))
  have he₄ : B.ε ≤ 1 / 4 := he.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have heL : B.ε ≤ Real.exp (-1) := he.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hR : 1 ≤ B.R := by
    linarith [H.scales.2.2.2.2.2.1,H.scales.2.2.2.2.2.2.2.1]
  have hRe : B.R = 4 * d / B.ε := by rw [FilamentData.R,hBd]
  obtain ⟨hs₀,hs₁⟩ := hsize he' he₁' he₄ heL hd.1 (hd.2.trans (min_le_right _ _)) (hRe ▸ hR)
  rw [← hRe] at hs₀ hs₁
  let L := |Real.log B.ε|
  let E := B.transverseEnergy t w u + B.farForm t u
  let i (r : ℝ) := r⁻¹
  have hi : ContinuousOn i (Icc 1 B.R) :=
    continuousOn_id.inv₀ (fun _ hr ↦ (zero_lt_one.trans_le hr.1).ne')
  have hp := Projections.projectionPhase_continuousOn B.ε P (R := B.R)
  have hc : 0 ≤ B.c := by unfold FilamentData.c; positivity
  have hstaticP : ContinuousOn (staticPhase B.ε) (Icc 1 B.R) :=
    (hi.const_mul (B.ε ^ 2)).add ((hi.pow 2).const_mul B.c)
  have hstaticA : ContinuousOn (staticAmplitude B.ε) (Icc 1 B.R) :=
    hi.const_mul (B.ε ^ 2 + B.c)
  have hderP : ContinuousOn (derivativePhase B.ε P) (Icc 1 B.R) :=
    (hp.const_mul B.ε).add (hi.const_mul B.c)
  have hderA : ContinuousOn (derivativeAmplitude B.ε) (Icc 1 B.R) :=
    (hi.const_mul B.ε).add continuousOn_const
  have hp₀ (r : ℝ) (hr : r ∈ Icc 1 B.R) : 0 ≤ staticPhase B.ε r :=
    add_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (zero_le_one.trans hr.1))) (mul_nonneg hc (sq_nonneg _))
  have hq₀ (r : ℝ) (hr : r ∈ Icc 1 B.R) : 0 ≤ staticAmplitude B.ε r :=
    mul_nonneg (add_nonneg (sq_nonneg _) hc) (inv_nonneg.mpr (zero_le_one.trans hr.1))
  have hp₁ (r : ℝ) (hr : r ∈ Icc 1 B.R) : 0 ≤ derivativePhase B.ε P r :=
    add_nonneg (mul_nonneg he'.le (Projections.projectionPhase_nonneg he'.le P hr.1))
      (mul_nonneg hc (inv_nonneg.mpr (zero_le_one.trans hr.1)))
  have hq₁ (r : ℝ) (hr : r ∈ Icc 1 B.R) : 0 ≤ derivativeAmplitude B.ε r :=
    add_nonneg (mul_nonneg he'.le (inv_nonneg.mpr (zero_le_one.trans hr.1))) hc
  have hscale₀ := (pairing_size_calculus hR hstaticP hstaticA hp₀ hq₀).2.1 M hM
  have hscale₀' := ((pairing_size_calculus hR hstaticA hstaticA hq₀ hq₀).2.1 M hM).2
  have hscale₁ := ((pairing_size_calculus hR hderP hderP hp₁ hp₁).2.1 M hM).1
  have hscale₁' := ((pairing_size_calculus hR hderA hderA hq₁ hq₁).2.1 M hM).2
  have ha' := ((ha.of_le (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).deriv'.continuous.const_smul B.ε)
  have hh₀ := hJpair H hBd he₂' hu ha.continuous hG₀
  have hh₁ := hJpair H hBd he₂' hu ha' hG₁
  rw [hscale₀.1,hscale₀'] at hh₀
  rw [hscale₁,hscale₁'] at hh₁
  have hb₀ : (M * (B.ε ^ 2 * (1 + L) ^ 2)) * √L + M * amplitudeSize B.R (staticAmplitude B.ε) +
      M * phaseSize B.R (staticPhase B.ε) ≤ M * (C * B.ε) := by
    have hh := mul_le_mul_of_nonneg_left hs₀ hM
    dsimp only [L] at *
    nlinarith only [hh]
  have hb₁ : M * B.ε * √L + M * amplitudeSize B.R (derivativeAmplitude B.ε) +
      M * phaseSize B.R (derivativePhase B.ε P) ≤ M * (C * B.ε * L) := by
    have hh := mul_le_mul_of_nonneg_left hs₁ hM
    dsimp only [L] at *
    nlinarith only [hh]
  have h₀ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb₀ (mul_nonneg hJ (Real.sqrt_nonneg (B.coeffSq a)))) (Real.sqrt_nonneg E)
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb₁ (mul_nonneg hJ (Real.sqrt_nonneg
      (B.coeffSq (fun s ↦ B.ε • deriv a s))))) (Real.sqrt_nonneg E)
  exact ((abs_add_le _ _).trans (add_le_add (hh₀.trans h₀) (hh₁.trans h₁))).trans_eq (by unfold L E; ring)

end GPFilament.LiftStatic

end
