/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.DerivativeData
import GPFilament.Linear.DerivativeCore
import GPFilament.Linear.DerivativeHead
import GPFilament.Linear.DerivativePhaseRate
import GPFilament.Linear.DerivativeFlux
import GPFilament.Linear.Regional
import GPFilament.Linear.RegionalComparison

/-! # The uniform bound for the coefficient derivative -/

@[expose] public noncomputable section

open MeasureTheory Set Metric Function
open scoped ContDiff

namespace GPFilament

open Regional GPFilament.Derivative DiscPhase

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 1500000 in
/-- L9 (`linear-eq-complementderivative`): the coefficient derivative of the form is bounded by the auxiliary norm, without a logarithm, for every field. -/
theorem form_derivative {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) : ∃ C, ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ ε₀ > 0, ∀ {B : FilamentData} {t : ℝ},
    IsRateBackground w K B t → B.d = d → B.ε ≤ ε₀ → ∀ {h : ℝ³ → ℂ}, IsSobolevSmooth h →
      |formRate B.c B.T B.V B.Y B.θ t h| ≤ C * B.auxEnergy t w h := by
  obtain ⟨Cr,hCr,hRaw⟩ := raw_core_bound hw K
  obtain ⟨Ch,hCh,hHead⟩ := head_mass_control hw K
  obtain ⟨Cg,hCg,hGrad⟩ := phase_control hw K
  obtain ⟨Cf,hCf,hFlux⟩ := flux_point hw K
  obtain ⟨Cp,hCp,hPhase⟩ := phase_rate_bound hw K hCg.le (abs_nonneg (6*K))
  obtain ⟨d₀,hd₀,hMass⟩ := core_mass (K := K) hw
  obtain ⟨R₀,hR₀,hDisc⟩ := splitEnergy_integrable hw
  obtain ⟨a,ha,hA⟩ := lower_V_off_core hw
  let C₀ := Cr+Ch+Cg
  let C := Cr+Cp+Cf*|6*K|
  refine ⟨C,d₀,hd₀,?_⟩
  intro d hd
  obtain ⟨Cm,εm,hεm,hM⟩ := hMass d hd
  obtain ⟨εa,hεa,hSmallA⟩ := eventually_small_rpow (show (0:ℝ) < 3/4 by norm_num) (C := 1)
    (show (0:ℝ) < 1/2 by norm_num)
  obtain ⟨εb,hεb,hSmallB⟩ := eventually_small_rpow (show (0:ℝ) < 7/8 by norm_num) (C := C₀) zero_lt_one
  obtain ⟨εg,hεg,hLog⟩ := eventually_log_small (M := max Cm 0) zero_lt_one (show (0:ℝ) < 3/4 by norm_num)
  let ε₀ := min 1 (min εa (min εb (min εm (min εg (4*d/R₀)))))
  refine ⟨ε₀,by dsimp only [ε₀]; positivity [hd.1],?_⟩
  intro B t H hdB hε h hh
  let Hs := H.toIsStaticBackground
  let E := energy B t w h
  let M := headDiscMass B t w h
  let δ := B.ε^(7/8:ℝ)
  let e₀ := B.ε^(3/4:ℝ)
  let m (x : EuclideanSpace ℝ (Fin 3)) := ‖h x‖^2
  have he := (scales Hs).2.1
  have hK := (scales Hs).1
  have hδ : 0 ≤ δ := Real.rpow_nonneg he.le _
  have he₀ : 0 ≤ e₀ := Real.rpow_nonneg he.le _
  have hε₁ : B.ε ≤ 1 := hε.trans (min_le_left _ _)
  have hsmall : e₀ ≤ 1/2 := by
    have hb := hSmallA he (hε.trans ((min_le_right _ _).trans (min_le_left _ _)))
    simpa only [one_mul] using hb
  have hsmallB : C₀*δ ≤ 1 := hSmallB he (hε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hεm' := hε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hεg' := hε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))))
  have hεR := hε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))))
  have hR : R₀ ≤ B.R := by
    rw [le_div_iff₀ hR₀] at hεR
    unfold FilamentData.R
    rw [hdB,le_div_iff₀ he,mul_comm]
    exact hεR
  have hpow : δ ≤ e₀ := Real.rpow_le_rpow_of_exponent_ge he hε₁ (by norm_num)
  have hV := hA Hs hsmall
  have hE := energy_nonneg Hs h
  have hG₀ : Cr ≤ C₀ := (le_add_of_nonneg_right hCh.le).trans (le_add_of_nonneg_right hCg.le)
  have hG₁ : Ch ≤ C₀ := (le_add_of_nonneg_left hCr.le).trans (le_add_of_nonneg_right hCg.le)
  have hG₂ : Cg ≤ C₀ := le_add_of_nonneg_left (add_nonneg hCr.le hCh.le)
  have hsmall₀ := (mul_le_mul_of_nonneg_right hG₀ hδ).trans hsmallB
  have hsmall₁ := (mul_le_mul_of_nonneg_right hG₁ hδ).trans hsmallB
  have hsmall₂ := (mul_le_mul_of_nonneg_right hG₂ hδ).trans hsmallB
  obtain ⟨Z,hZ,hZZ⟩ := extend_reduced Hs hw hsmall hh.1
  have hi : IntervalIntegrable (fun s ↦ splitEnergy w B.R (B.reduced t w h s)) volume 0 B.L := by
    have H := hDisc hR hZ B.L Hs.scales.1.le
    simpa only [splitEnergy_agree (scales Hs).2.2.2.1 (hZZ _)] using H
  have hMM : e₀*M ≤ E := by
    have hM' := hM Hs hdB hεm' hh
    have hFar := farForm_le_longForm Hs ha hV hh.1
    have hNF := add_nonneg (transverseEnergy_nonneg Hs h) (farForm_nonneg Hs h)
    have hl := hLog he hεg'
    rw [Real.rpow_zero,mul_one] at hl
    have hle : Cm*e₀*|Real.log B.ε| ≤ 1 := by
      refine le_trans ?_ hl
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left Cm 0) he₀)
        (abs_nonneg (Real.log B.ε))
      nlinarith only [hm,mul_nonneg (le_max_right Cm 0) he₀]
    have hA := mul_le_mul_of_nonneg_left hM' he₀
    have hB := mul_le_mul_of_nonneg_right hle hNF
    change _ ≤ B.transverseEnergy t w h+B.longForm t h
    change e₀*M ≤ _ at hA
    nlinarith only [hA,hB,hFar]
  have hHeadM : e₀*(∫ x in headSet B t, m x) ≤ |6*K| *E := by
    have hm := hHead Hs hsmall hsmall₁ hh.1
    have h := mul_le_mul_of_nonneg_left hm he₀
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 6)]
    change e₀*(∫ x in headSet B t, m x) ≤ 6*|K| *E
    nlinarith only [h,mul_le_mul_of_nonneg_left hMM (show 0 ≤ 6*|K| by positivity)]
  have hRawI := hRaw H hsmall hpow hsmall₀ hh hi hMM
  have hGradI := hGrad Hs hsmall hpow hsmall₂ hh hi hMM
  have hPhaseI := hPhase H hsmall hh hGradI hHeadM
  have hMassI : Integrable m := by
    have hi := (Moving.l2 hh).integrable_norm_rpow (by norm_num) (by norm_num)
    norm_num [m,Real.rpow_two] at hi ⊢
    exact hi
  have hHeadI : Integrable ((headSet B t).indicator m) :=
    (integrable_indicator_iff headSet_measurable).2 hMassI.integrableOn
  have hFluxI : |∫ x, flux B t h x| ≤ Cf*|6*K| *E := by
    refine abs_integral_le_integral_abs.trans
      ((integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) (hHeadI.const_mul (Cf*e₀))
        (.of_forall (hFlux H hsmall hpow h))).trans ?_)
    rw [integral_const_mul,integral_indicator headSet_measurable]
    exact ((by ring : Cf*e₀*(∫ x in headSet B t, m x) = Cf*(e₀*(∫ x in headSet B t, m x))).le.trans
      ((mul_le_mul_of_nonneg_left hHeadM hCf).trans_eq (by ring)))
  have hEq := (formRate_phase (c := B.c) Hs.scales.2.2.1 Hs.data (time_mem Hs) (aSpace_bounded Hs) ha
    (fun x hx ↦ hV x (aSpace_tsupport Hs hx)) hh).2
  change formRate B.c B.T B.V B.Y B.θ t h = (∫ x, (1-aSpace B t x)*rawRate B t h x) +
    (∫ x, aSpace B t x*phaseRate B t h x) + ∫ x, flux B t h x at hEq
  rw [hEq]
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add hRawI hPhaseI) hFluxI).trans ?_)
  have hAux : E ≤ B.auxEnergy t w h := le_add_of_nonneg_right (mul_nonneg (sq_nonneg _)
    (integral_nonneg fun _ ↦ sq_nonneg _))
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hAux hCr.le) le_rfl)
    (mul_le_mul_of_nonneg_left hAux (mul_nonneg hCf (abs_nonneg _)))).trans_eq (by dsimp only [C]; ring)

end GPFilament

end
