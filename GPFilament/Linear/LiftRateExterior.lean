/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateTimeJets
public import GPFilament.Linear.LiftStaticExteriorTime

/-! # Time derivatives of the dephased exterior translations -/

@[expose] public noncomputable section

open Set Metric
open scoped ContDiff

namespace GPFilament.LiftRate

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "e" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

/-- The time-dependent part of the dephased normal translation, differentiated in time. -/
def exteriorJetRate (w : ℝ → ℝ) (B : FilamentData) (μ : ℝ → ℝ² → ℝ → ℂ)
    (s : ℝ) (i : Fin 2) (y : ℝ²) (q : ℕ) (t : ℝ) : ℂ :=
  (w ‖y‖ : ℂ) * (tubeJet B.T μ 1 0 q s y t (fun _ ↦ e i) +
    Complex.I * (tubeJet B.T B.Θ 1 0 q s y t (fun _ ↦ e i) : ℝ))

theorem exteriorJet_time_rates {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (hd : B.d ≤ 1) (s : ℝ) (i : Fin 2) {y : ℝ²} (hr : B.r₁ ≤ ‖y‖) (hy : ‖y‖ ≤ B.R) :
    HasDerivWithinAt (fun τ ↦ gramExteriorJet w B μ i s τ y)
      (exteriorJetRate w B μ s i y 1 t) (Icc 0 B.T) t ∧
    HasDerivWithinAt (exteriorJetRate w B μ s i y 1)
      (exteriorJetRate w B μ s i y 2 t) (Icc 0 B.T) t := by
  let D : Set ℝ² := {z | B.r₁ / 2 < ‖z‖ ∧ ‖z‖ < 8 * B.d / B.ε}
  have hD : IsOpen D := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hy' := (gram_scaled_radius H hd hy).2
  have hyμ : y ∈ D := ⟨by linarith only [hr,H.scales.2.2.2.2.2.1],hy'⟩
  have hyΘ := mem_ball_zero_iff.mpr hy'
  have hT := H.toIsMovingTube.positive.2.1
  have ht := H.scales.2.2.2.2.2.2.2.2
  let u : Fin 1 → ℝ² := fun _ ↦ e i
  have hμ₁ := gram_hasDeriv_jet_t hT hD hyμ H.tubeSmooth.2.2 ht s 1 u
  have hΘ₁ := gram_hasDeriv_jet_t hT isOpen_ball hyΘ H.tubeSmooth.1 ht s 1 u
  have hμ₂ := hasDerivWithin_tubeJet_time hT hD hyμ H.tubeSmooth.2.2 ht s 1 u
  have hΘ₂ := hasDerivWithin_tubeJet_time hT isOpen_ball hyΘ H.tubeSmooth.1 ht s 1 u
  constructor
  · have H' := (((hμ₁.add ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t hΘ₁).const_mul
      Complex.I)).const_mul (w ‖y‖ : ℂ)).const_add
        ((gramRadial w i y : ℂ) + Complex.I * gramAngular w i y))
    simpa only [gramExteriorJet,exteriorJetRate,u,gramJetValue_one,Function.comp_apply,
      Complex.ofRealCLM_apply,Pi.add_apply] using H'
  · change HasDerivWithinAt (fun r ↦ exteriorJetRate w B μ s i y 1 r) _ _ _
    have H' := (hμ₂.add ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t hΘ₂).const_mul
      Complex.I)).const_mul (w ‖y‖ : ℂ)
    simpa only [exteriorJetRate,u,Function.comp_apply,Complex.ofRealCLM_apply,Pi.add_apply] using H'

theorem exteriorJet_time₂_bound {w K P B μ t} (hw : IsVortexProfile w)
    (H : IsLiftBackground w K P B μ t) (hd : B.d ≤ 1) (he₁ : B.ε ≤ 1)
    (s : ℝ) (i : Fin 2) {y : ℝ²} (hr : B.r₁ ≤ ‖y‖) (hy : ‖y‖ ≤ B.R) :
    let M := K * (4 * (P.factorial : ℝ) * Real.exp 1) + 5
    let j := exteriorJetRate w B μ s i y 2 t
    |j.re| ≤ M / ‖y‖ ^ 2 + B.ε ^ (9 / 8 : ℝ) ∧
      |j.im| ≤ M / ‖y‖ ^ 2 + 2 * B.ε ^ (1 / 8 : ℝ) := by
  intro M j
  let u : Fin 1 → ℝ² := fun _ ↦ e i
  let m := tubeJet B.T μ 1 0 2 s y t u
  let p := tubeJet B.T B.Θ 1 0 2 s y t u
  have hu (j : Fin 1) : ‖u j‖ ≤ 1 := by simp [u]
  have hm := (gram_jet_eval_le u hu 0 2 s y t (F := μ)).trans
    (modulus_time₂_bounds H hd he₁ s hr hy).2
  have hp := (gram_jet_eval_le u hu 0 2 s y t (F := B.Θ)).trans
    (normal_phase_time₂ H hd s hr hy)
  have he := H.scales.2.2.2.1
  have hr₀ := zero_lt_one.trans_le (H.scales.2.2.2.2.2.1.trans hr)
  have hw₀ : |w ‖y‖| ≤ 1 := by
    rw [abs_of_pos (hw.pos hr₀)]
    exact (hw.lt_one hr₀).le
  have hpow : B.ε ^ (9/8:ℝ) ≤ B.ε ^ (1/8:ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge he he₁ (by norm_num)
  have hmul {v k : ℝ} (hv : |v| ≤ k) : |w ‖y‖ * v| ≤ k := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hw₀ (abs_nonneg _)).trans (by simpa using hv)
  have hj : j = (w ‖y‖ : ℂ) * (m + Complex.I * (p : ℂ)) := rfl
  change _ ∧ _
  rw [hj]
  have hre : ((w ‖y‖ : ℂ) * (m + Complex.I * (p : ℂ))).re = w ‖y‖ * m.re := by
    simp [Complex.mul_re,Complex.mul_im]
  have him : ((w ‖y‖ : ℂ) * (m + Complex.I * (p : ℂ))).im = w ‖y‖ * (m.im + p) := by
    simp [Complex.mul_re,Complex.mul_im]
  rw [hre,him]
  exact ⟨hmul ((Complex.abs_re_le_norm m).trans hm),hmul
    (((abs_add_le ..).trans (add_le_add ((Complex.abs_im_le_norm m).trans hm)
      (by simpa only [Real.norm_eq_abs] using hp))).trans (by
        dsimp only [M]
        linarith only [hpow]))⟩

end GPFilament.LiftRate

end
