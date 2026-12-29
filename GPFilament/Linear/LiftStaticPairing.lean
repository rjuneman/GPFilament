/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftData
import GPFilament.Linear.TubePairing
public import GPFilament.Linear.TubePairingDisc
import GPFilament.Linear.PairingEnvelopes
import GPFilament.Linear.RegionalGeometry

/-! # Passing from source envelopes to the mixed block bound -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Real
open scoped ContDiff InnerProductSpace

namespace GPFilament.LiftStatic

open TubePairing

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The bounds of a continuous source, including the volume factor, on the core and exterior. -/
structure HasSourceEnvelope (B : FilamentData) (t : ℝ) (G : ℝ → ℝ² → ℂ)
    (a : ℝ → ℝ²) (k : ℝ) (p q : ℝ → ℝ) : Prop where
  coreSize_nonneg : 0 ≤ k
  continuous : ContinuousOn (fun z : ℝ × ℝ² ↦ G z.1 z.2) (univ ×ˢ closedBall 0 B.R)
  phase_continuous : ContinuousOn p (Icc 1 B.R)
  amplitude_continuous : ContinuousOn q (Icc 1 B.R)
  radial_nonneg : ∀ r ∈ Icc 1 B.R, 0 ≤ p r ∧ 0 ≤ q r
  core : ∀ s y, ‖y‖ ≤ 2 * B.r₁ → ‖G s y‖ ≤ k * ‖a s‖
  exterior : ∀ s y, 2 * B.r₁ ≤ ‖y‖ → ‖y‖ ≤ B.R →
    |⟪Complex.I * B.V (B.point t s y) t,G s y⟫_ℝ| ≤ p ‖y‖ * ‖a s‖ ∧
      |⟪B.V (B.point t s y) t,G s y⟫_ℝ| ≤ q ‖y‖ * ‖a s‖

/-- The tube pairing in the normalization of the coefficient norm. -/
def sourcePairing (B : FilamentData) (t : ℝ) (G : ℝ → ℝ² → ℂ) (u : ℝ³ → ℂ) : ℝ :=
  B.ε⁻¹ * ∫ s in (0 : ℝ)..B.L, ∫ y in ball 0 B.R, ⟪G s y,u (B.point t s y)⟫_ℝ

theorem sourcePairing_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) :
    ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ C ≥ 0, ∃ ε₀ > 0, ∀ {B : FilamentData} {t : ℝ},
      IsStaticBackground w K B t → B.d = d → B.ε ≤ ε₀ →
      ∀ {u : ℝ³ → ℂ}, IsSobolevSmooth u → ∀ {a : ℝ → ℝ²}, Continuous a →
      ∀ {G k p q}, HasSourceEnvelope B t G a k p q →
      |sourcePairing B t G u| ≤ C * √(B.coeffSq a) *
        (k * √|Real.log B.ε| + amplitudeSize B.R q + phaseSize B.R p) *
          √(B.transverseEnergy t w u + B.farForm t u) := by
  obtain ⟨C,d₀,hd₀,hpair⟩ := tube_pairing hw K
  refine ⟨d₀,hd₀,?_⟩
  intro d hd
  obtain ⟨D,e,he,h⟩ := hpair d hd
  let M := max 0 (max D (max C (C * d ^ (-(1 / 3) : ℝ))))
  refine ⟨M,le_max_left _ _,e,he,?_⟩
  intro B t H hBd hε u hu a ha G k p q hG
  have hb := h H hBd hε hu hG.coreSize_nonneg hG.continuous ha.norm
    hG.phase_continuous hG.amplitude_continuous hG.radial_nonneg
    (fun s y hy ↦ by simpa only [abs_norm] using hG.core s y hy)
    (fun s y hy hy' ↦ by simpa only [abs_norm] using hG.exterior s y hy hy')
  let E := B.transverseEnergy t w u + B.farForm t u
  let core := k * √|Real.log B.ε|
  have hR : 1 ≤ B.R := by
    linarith [H.scales.2.2.2.2.2.1,H.scales.2.2.2.2.2.2.2.1]
  have hp : 0 ≤ phaseSize B.R p := phaseSize_nonneg hR (fun r hr ↦ (hG.radial_nonneg r hr).1)
  have hc : 0 ≤ core := mul_nonneg hG.coreSize_nonneg (Real.sqrt_nonneg _)
  have hdM : D ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hCM : C ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hcdM : C * d ^ (-(1 / 3) : ℝ) ≤ M :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hb' : |sourcePairing B t G u| ≤ √(B.coeffSq a) * √E *
      (D * k * √|Real.log B.ε| + C * amplitudeSize B.R q +
        C * d ^ (-(1 / 3) : ℝ) * phaseSize B.R p) := hb
  calc
    _ ≤ _ := hb'
    _ ≤ √(B.coeffSq a) * √E * (M * core + M * amplitudeSize B.R q + M * phaseSize B.R p) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      rw [mul_assoc D]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hdM hc)
        (mul_le_mul_of_nonneg_right hCM (Real.sqrt_nonneg _))) (mul_le_mul_of_nonneg_right hcdM hp)
    _ = _ := by unfold core E; ring

end GPFilament.LiftStatic

end
