/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftTime
public import GPFilament.Linear.SymplecticDerivMoment
import GPFilament.Linear.SymplecticDerivMatrix
import GPFilament.Linear.Projections
import GPFilament.Linear.LiftGram
import GPFilament.Linear.RegionalLongitudinal
import GPFilament.Linear.RegionalComparison
import GPFilament.Linear.ProjectionsAuxiliary

/-! # The axial derivative and mass of the symplectic coefficients -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Real
open scoped ContDiff

namespace GPFilament

open SymplecticDeriv LiftTime Projections

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 900000 in
/-- L13 (`linear-eq-sympderivative`): the derivative of the symplectic coefficients along the filament, and their size. Only the derivative along the filament of the complete field enters. -/
theorem symplectic_deriv {w χ : ℝ → ℝ} (hw : IsVortexProfile w) (hχ : Continuous χ) (hχ₀ : ∀ r, 0 ≤ χ r) (hχ₁ : 0 < χ 0) {ϱ : ℝ} (hχ₂ : ∀ r, ϱ ≤ r → χ r = 0) (K : ℝ) (P : ℕ) :
    ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ C, ∃ ε₀ > 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ}, IsLiftBackground w K P B μ t → B.d = d → B.ε ≤ ε₀ → ∀ {h : ℝ³ → ℂ}, IsSobolevSmooth h →
      let β := B.coreCoeff t w χ h
      let b := B.symplecticCoeff t h
      let u : ℝ³ → ℂ := fun x ↦ h x - B.lift t β x
      B.coeffSq (fun s ↦ B.ε • deriv b s) ≤ C * |Real.log B.ε| * (B.longForm t h + B.transverseEnergy t w u + B.c * (B.coeffSq β + B.coeffSq b)) ∧
        B.coeffSq b ≤ C * |Real.log B.ε| * ∫ x, ‖h x‖ ^ 2 := by
  obtain ⟨m,hm,hlower⟩ := Regional.lower_V_off_core hw
  obtain ⟨δ,hδ,hrate⟩ := moment_deriv_bound hw K P hm
  obtain ⟨ρ,hρ,hproj⟩ := compare_projections hw hχ hχ₀ hχ₁ hχ₂ K P
  obtain ⟨D,hD,hgram⟩ := lift_gram hw K P
  obtain ⟨A,hA,hM⟩ := moment_mass_bound hw K P
  obtain ⟨e₀,he₀,hsmall⟩ := Regional.eventually_log_small (M := max 1 K) (η := 1)
    (p := 1) (q := 0) zero_lt_one zero_lt_one
  refine ⟨min 1 (min δ ρ),lt_min zero_lt_one (lt_min hδ hρ),?_⟩
  intro d hd
  have hd₁ := hd.2.trans (min_le_left _ _)
  have hdδ := hd.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hdρ := hd.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨M,hM₀,e₁,he₁,hR⟩ := hrate d ⟨hd.1,hdδ⟩
  obtain ⟨_,e₂,he₂,hProj⟩ := hproj d ⟨hd.1,hdρ⟩
  obtain ⟨e₃,he₃,hGram⟩ := hgram d ⟨hd.1,hd₁⟩
  let C₁ := 2 * D ^ 2 * M
  let C₂ := 16 * D ^ 4
  let C₃ := D ^ 2 * A
  let C := C₁ + C₂ + C₃
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  have hC₃ : 0 ≤ C₃ := by dsimp only [C₃]; positivity
  let e := min (Real.exp (-1)) (min (1 / 4) (min e₀ (min e₁ (min e₂ e₃))))
  refine ⟨C,e,lt_min (Real.exp_pos _) (lt_min (by norm_num) (lt_min he₀ (lt_min he₁ (lt_min he₂ he₃)))),?_⟩
  intro B μ t H hBd he h hh β b u
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have hε := H.scales.2.2.2.1
  have heL := he.trans (min_le_left _ _)
  have he' := he.trans (min_le_right _ _)
  have he₄ := he'.trans (min_le_left _ _)
  have he'' := he'.trans (min_le_right _ _)
  have he₀' := he''.trans (min_le_left _ _)
  have he''' := he''.trans (min_le_right _ _)
  have he₁' := he'''.trans (min_le_left _ _)
  have he'''' := he'''.trans (min_le_right _ _)
  have he₂' := he''''.trans (min_le_left _ _)
  have he₃' := he''''.trans (min_le_right _ _)
  have he1 : B.ε ≤ 1 := he₄.trans (by norm_num)
  let L := |Real.log B.ε|
  have hlog : 1 ≤ L := log_ge_one hε heL
  have hmod : B.ε ^ (3 / 4 : ℝ) ≤ 1 / 2 := by
    calc
      _ ≤ B.ε ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hε he1 (by norm_num)
      _ = Real.sqrt B.ε := (Real.sqrt_eq_rpow _).symm
      _ ≤ 1 / 2 := (Real.sqrt_le_sqrt he₄).trans_eq (by norm_num)
  have hs := hsmall hε he₀'
  rw [Real.rpow_one,Real.rpow_zero,mul_one] at hs
  have hlog₀ : B.ε * (1 + L) ≤ 1 :=
    (le_mul_of_one_le_left (show 0 ≤ B.ε * (1 + L) by positivity) (le_max_left 1 K)).trans
      ((le_of_eq (by dsimp only [L]; ring)).trans hs)
  have hlogK : K * B.ε * L ≤ 1 := (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right 1 K) hε.le)
    (le_add_of_nonneg_left zero_le_one) (abs_nonneg _) (by positivity)).trans hs
  have hV := hlower Hs hmod
  obtain ⟨hBC,hu,_,hF,_,_,_⟩ := hProj H hBd he₂' hh
  have hβ : ContDiff ℝ ∞ β ∧ Function.Periodic β B.L := hBC β (by simp [β])
  have hg (s : ℝ) := hGram H hBd he₃' s
  obtain ⟨hbM,hbD⟩ := coefficient_bounds H hD
    (fun s ↦ ⟨(hg s).1,(hg s).2.1.1,fun i j ↦ ((hg s).2.2 i j).1⟩) hh
  have hrate := hR H hBd he₁' he₄ heL hlog₀ hlogK hV hh hβ.1 hβ.2 hu hF
  have hmass := hM H (hBd ▸ hd₁) he₄ heL hh
  have hβn := coeffSq_nonneg hε.le H.scales.1.le β
  have hbn := coeffSq_nonneg hε.le H.scales.1.le b
  have hQ := Regional.longForm_nonneg Hs h
  have hU := Regional.transverseEnergy_nonneg Hs u
  have hc : 0 ≤ B.c := by unfold FilamentData.c; positivity
  have hεc : B.ε ^ 2 ≤ B.c := by
    change B.ε ^ 2 ≤ B.ε ^ 2 * L
    exact le_mul_of_one_le_right (sq_nonneg _) hlog
  constructor
  · refine hbD.trans ?_
    have h₁ := mul_le_mul_of_nonneg_left hrate (show 0 ≤ 2 * D ^ 2 by positivity)
    have h₂ : (16 * D ^ 4 * B.ε ^ 2) * B.coeffSq b ≤ C₂ * L * (B.c * B.coeffSq b) := by
      exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hεc hC₂) hbn).trans
        (le_mul_of_one_le_right (show 0 ≤ C₂ * B.c * B.coeffSq b by positivity) hlog)).trans_eq (by ring)
    change _ ≤ C * L * _
    unfold C
    nlinarith only [h₁,h₂,show 0 ≤ (C₂ + C₃) * L *
      (B.longForm t h + B.transverseEnergy t w u + B.c * B.coeffSq β) by positivity,
      show 0 ≤ (C₁ + C₃) * L * (B.c * B.coeffSq b) by positivity]
  · have hMassNonneg : 0 ≤ ∫ x, ‖h x‖ ^ 2 := integral_nonneg (fun _ ↦ sq_nonneg _)
    refine hbM.trans ((mul_le_mul_of_nonneg_left hmass (sq_nonneg D)).trans ?_)
    change _ ≤ C * L * _
    nlinarith only [show 0 ≤ (C₁ + C₂) * L * (∫ x, ‖h x‖ ^ 2) by positivity]

end GPFilament

end
