/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftTimePairing
import GPFilament.Linear.LiftStaticEnvelopes
import GPFilament.Linear.LiftStaticPairing
import GPFilament.Linear.RegionalComparison
import GPFilament.Linear.ProjectionsAuxiliary
import GPFilament.Linear.PairingEnvelopes

/-! # The lift of a time-independent coefficient differentiated along the motion -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Real Function
open scoped ContDiff InnerProductSpace

namespace GPFilament

open LiftTime LiftStatic TubePairing

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 800000 in
/-- L11, L13 (`linear-eq-zetabound`, first part): the derivative along the motion of a lift with a coefficient `a` that does not depend on the time. Its mass costs a logarithm, and its pairing with a
field is small. -/
theorem lift_time {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) : ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ C, ∃ ε₀ > 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ},
    IsLiftBackground w K P B μ t → B.d = d → B.ε ≤ ε₀ → ∀ {a : ℝ → ℝ²}, ContDiff ℝ ∞ a → Periodic a B.L →
      let Z : ℝ³ → ℂ := (movingDeriv B.T B.Y B.θ (fun x t ↦ B.lift t a x) · t)
      IsSobolevSmooth Z ∧ ∫ x, ‖Z x‖ ^ 2 ≤ C * |Real.log B.ε| * B.coeffSq a ∧
        ∀ {u : ℝ³ → ℂ}, IsSobolevSmooth u → B.c * |∫ x, ⟪Complex.I * Z x, u x⟫_ℝ| ≤ C * B.ε * √(B.coeffSq a) * √(B.transverseEnergy t w u + B.farForm t u) := by
  obtain ⟨A,hA,hAB⟩ := basisRate_bounds hw K P
  obtain ⟨d₁,hd₁,hpair⟩ := sourcePairing_bound hw K
  obtain ⟨D,hD,e₁,he₁,hsize⟩ := block_envelopes P
  obtain ⟨e₂,he₂,hcore⟩ := Regional.eventually_log_small (M := max K 0) (η := 1)
    (p := 1) (q := 0) zero_lt_one zero_lt_one
  refine ⟨min 1 d₁,lt_min zero_lt_one hd₁,?_⟩
  intro d hd
  obtain ⟨J,hJ,e₃,he₃,hpair'⟩ := hpair d ⟨hd.1,hd.2.trans (min_le_right _ _)⟩
  let N := 3 * max K 0 * A
  let M := 36 * max K 0 * A ^ 2 * Real.pi
  let C := M + J * N * D
  let ε₀ := min (1 / 4) (min (Real.exp (-1)) (min e₁ (min e₂ e₃)))
  refine ⟨C,ε₀,lt_min (by norm_num) (lt_min (Real.exp_pos _) (lt_min he₁ (lt_min he₂ he₃))),?_⟩
  intro B μ t H hBd he a ha hp Z
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have he₀ := H.scales.2.2.2.1
  have hε₄ := he.trans (min_le_left _ _)
  have he' := he.trans (min_le_right _ _)
  have hεL := he'.trans (min_le_left _ _)
  have he'' := he'.trans (min_le_right _ _)
  have he₁' := he''.trans (min_le_left _ _)
  have he''' := he''.trans (min_le_right _ _)
  have hε₁ : B.ε ≤ 1 := hε₄.trans (by norm_num)
  have hm : B.ε ^ (3 / 4 : ℝ) ≤ 1 / 2 := by
    calc
      _ ≤ B.ε ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge he₀ hε₁ (by norm_num)
      _ = Real.sqrt B.ε := (Real.sqrt_eq_rpow _).symm
      _ ≤ 1 / 2 := (Real.sqrt_le_sqrt hε₄).trans_eq (by norm_num)
  have hcore' : K * B.ε * |Real.log B.ε| ≤ 1 := by
    have hh := hcore he₀ (he'''.trans (min_le_left _ _))
    rw [Real.rpow_one,Real.rpow_zero,mul_one] at hh
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left K 0) he₀.le)
      (le_add_of_nonneg_left zero_le_one) (abs_nonneg _) (by positivity)).trans hh
  have hd' : d ≤ 1 := hd.2.trans (min_le_left _ _)
  have htube := hAB H (hBd ▸ hd') hε₁ hm hcore'
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  refine ⟨materialLift_sobolev H ha hp,
    (material_mass_bound H (hBd ▸ hd') hε₄ hεL ha hp hA (fun s i y hy ↦ (htube s i y hy).1)).trans ?_,?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity : 0 ≤ J * N * D)) (abs_nonneg _))
      (Projections.coeffSq_nonneg he₀.le H.scales.1.le a)
  intro u hu
  let G (s : ℝ) (y : ℝ²) := (B.area t s y : ℂ) * (Complex.I * (B.c : ℂ) * Z (B.point t s y))
  have hg := material_source_envelope H ha hp hA htube
  have hb := hpair' Hs hBd (he'''.trans (min_le_right _ _)) hu ha.continuous hg
  have hR : 1 ≤ B.R := by linarith [H.scales.2.2.2.2.2.1,H.scales.2.2.2.2.2.2.2.1]
  have hRB : B.R = 4 * d / B.ε := by rw [FilamentData.R,hBd]
  obtain ⟨hs,_⟩ := hsize he₀ he₁' hε₄ hεL hd.1 hd' (hRB ▸ hR)
  rw [← hRB] at hs
  have hc : 0 ≤ B.c := by unfold FilamentData.c; positivity
  have hsize' : B.c * √|Real.log B.ε| + amplitudeSize B.R (staticAmplitude B.ε) +
      phaseSize B.R (staticPhase B.ε) ≤ D * B.ε := by
    refine le_trans ?_ hs
    let L := |Real.log B.ε|
    have hL : 0 ≤ L := abs_nonneg _
    have hl : L ≤ (1 + L) ^ 2 := by nlinarith only [hL,sq_nonneg L]
    have hb : B.c ≤ B.ε ^ 2 * (1 + L) ^ 2 := mul_le_mul_of_nonneg_left hl (sq_nonneg _)
    have h := mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg L)
    dsimp only [L] at h
    linarith only [h]
  have hscale {p : ℝ → ℝ} (hc : ContinuousOn p (Icc 1 B.R))
      (hn : ∀ r ∈ Icc 1 B.R, 0 ≤ p r) :=
    (pairing_size_calculus hR hc hc hn hn).2.1 N hN
  change |sourcePairing B t G u| ≤ J * √(B.coeffSq a) *
    (N * B.c * √|Real.log B.ε| + amplitudeSize B.R (fun r ↦ N * staticAmplitude B.ε r) +
      phaseSize B.R (fun r ↦ N * staticPhase B.ε r)) *
      √(B.transverseEnergy t w u + B.farForm t u) at hb
  have hi : ContinuousOn (fun r : ℝ ↦ r⁻¹) (Icc 1 B.R) :=
    continuousOn_id.inv₀ (fun _ hr ↦ (zero_lt_one.trans_le hr.1).ne')
  have hp' : ContinuousOn (staticPhase B.ε) (Icc 1 B.R) :=
    (hi.const_mul (B.ε ^ 2)).add ((hi.pow 2).const_mul B.c)
  have hq' : ContinuousOn (staticAmplitude B.ε) (Icc 1 B.R) :=
    hi.const_mul (B.ε ^ 2 + B.c)
  have hpn (r : ℝ) (hr : r ∈ Icc 1 B.R) : 0 ≤ staticPhase B.ε r := by
    have := zero_lt_one.trans_le hr.1
    unfold staticPhase
    positivity
  have hqn (r : ℝ) (hr : r ∈ Icc 1 B.R) : 0 ≤ staticAmplitude B.ε r := by
    have := zero_lt_one.trans_le hr.1
    unfold staticAmplitude
    positivity
  rw [(hscale hp' hpn).1,(hscale hq' hqn).2] at hb
  change B.c * |∫ x, ⟪Complex.I * materialLift B a t x,u x⟫_ℝ| ≤ _
  rw [← abs_of_nonneg hc,← abs_mul,material_pairing_eq H ha hp hu.1.continuous]
  refine hb.trans ?_
  calc
    _ = J * N * (B.c * √|Real.log B.ε| + amplitudeSize B.R (staticAmplitude B.ε) +
        phaseSize B.R (staticPhase B.ε)) * √(B.coeffSq a) *
          √(B.transverseEnergy t w u + B.farForm t u) := by ring
    _ ≤ J * N * (D * B.ε) * √(B.coeffSq a) * √(B.transverseEnergy t w u + B.farForm t u) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsize' (mul_nonneg hJ hN)) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)
    _ = (J * N * D) * B.ε * √(B.coeffSq a) * √(B.transverseEnergy t w u + B.farForm t u) := by ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_left hM

end GPFilament

end
