/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.PhaseFormRate
import all GPFilament.Analysis.RoughSlab

/-! # The moving form and its rate in phase and amplitude -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace Laplacian

namespace GPFilament

open Moving PhaseForm

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e" => fun i : Fin 3 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ³)

/-- L4: the form in phase and amplitude outside a core. The cutoff `a` is supported where `V` does not vanish. -/
theorem movingForm_phase {c T : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ} {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ} (H : IsMovingData T V Y θ)
    {t : ℝ} (ht : t ∈ Icc 0 T) {a : ℝ³ → ℝ} (ha : IsBoundedSmooth a) {m : ℝ} (hm : 0 < m) (hV : ∀ x ∈ tsupport a, m ≤ ‖V x t‖)
    {h : ℝ³ → ℂ} (hh : IsSobolevSmooth h) :
    let ψ := quotient (V · t) h
    Integrable (fun x ↦ a x * phaseDensity c T V Y θ t ψ x) ∧
      movingForm c (V · t) (Y · t) (θ · t) h h = (∫ x, (1 - a x) * movingDensity c (V · t) (Y · t) (θ · t) h h x)
        + (∫ x, a x * phaseDensity c T V Y θ t ψ x)
        - ∫ x, ∑ i, fderiv ℝ a x (e i) * (modulusSlope (V · t) x (e i) * ‖h x‖ ^ 2
          + ‖V x t‖ ^ 2 * ((ψ x).re * (ψ x).im) * phaseDrift c (V · t) (Y · t) x (e i)) := by
  intro ψ
  have hv := smooth_at_time H.field.1 ht
  have hy := smooth_velocity H ht
  have hi := (movingForm_eq_operator (c := c) hT H ht hh hh).1
  let F (i : Fin 3) (x : ℝ³) := massFlux (V · t) h i x + currentFlux c (V · t) (Y · t) ψ i x
  have hF (i : Fin 3) : JetEnvelope (tsupport a) 1 (F i) := formFlux_jet hT H ht hm hV hh i
  have he (x : ℝ³) (hx : x ∈ tsupport a) :
      movingDensity c (V · t) (Y · t) (θ · t) h h x = phaseDensity c T V Y θ t ψ x + ∑ i, dx i (F i) x := by
    have hn : V x t ≠ 0 := norm_ne_zero_iff.mp (hm.trans_le (hV x hx)).ne'
    have hp := (smoothAt_quotient hv hh.1 hn).differentiableAt (by simp)
    have h₁ (i : Fin 3) : DifferentiableAt ℝ (massFlux (V · t) h i) x := by
      change DifferentiableAt ℝ (fun x ↦ modulusSlope (V · t) x (e i) * densityWeight h x) x
      simp only [modulus_eq]
      exact (Complex.reCLM.differentiableAt.comp x ((smoothAt_logJet hv hn i).differentiableAt (by simp))).mul
        ((weight_smooth hh.1).differentiable (by simp) x)
    have h₂ (i : Fin 3) : DifferentiableAt ℝ (currentFlux c (V · t) (Y · t) ψ i) x :=
      (((weight_smooth hv).differentiable (by simp) x).mul
        ((Complex.reCLM.differentiableAt.comp x hp).mul (Complex.imCLM.differentiableAt.comp x hp))).mul
        ((drift_smoothAt hv hy hn i).differentiableAt (by simp))
    have hD (i : Fin 3) : dx i (F i) x = dx i (massFlux (V · t) h i) x +
        dx i (currentFlux c (V · t) (Y · t) ψ i) x := by
      change fderiv ℝ (fun x ↦ massFlux (V · t) h i x + currentFlux c (V · t) (Y · t) ψ i x) x (e i) = _
      rw [fderiv_fun_add (h₁ i) (h₂ i)]
      rfl
    rw [density_raw_eq hv hh.1 hn,raw_phase_eq hv hy hn hp]
    simp only [hD,Finset.sum_add_distrib,add_assoc]
    rw [add_comm (∑ i, dx i (currentFlux c (V · t) (Y · t) ψ i) x)]
  exact cutoff_split ha hi hF he

/-- L9: the coefficient derivative in phase and amplitude outside a core. -/
theorem formRate_phase {c T : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ} {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ} (H : IsMovingData T V Y θ)
    {t : ℝ} (ht : t ∈ Icc 0 T) {a : ℝ³ → ℝ} (ha : IsBoundedSmooth a) {m : ℝ} (hm : 0 < m) (hV : ∀ x ∈ tsupport a, m ≤ ‖V x t‖)
    {h : ℝ³ → ℂ} (hh : IsSobolevSmooth h) :
    let ψ := quotient (V · t) h
    Integrable (fun x ↦ a x * phaseRateDensity c T V Y θ t ψ x) ∧
      formRate c T V Y θ t h = (∫ x, (1 - a x) * rateDensity c T V Y θ t h x) + (∫ x, a x * phaseRateDensity c T V Y θ t ψ x)
        + ∫ x, ((∑ i, ∑ j, (fderiv ℝ (Y · t) x (e i) j + fderiv ℝ (Y · t) x (e j) i) * fderiv ℝ a x (e i) * modulusSlope (V · t) x (e j)
            - ∑ i, fderiv ℝ a x (e i) * fderiv ℝ (fun x ↦ densityMotion T V Y θ x t - fieldDivergence (Y · t) x) x (e i) / 2) * ‖h x‖ ^ 2
          + ‖V x t‖ ^ 2 * ((ψ x).re * (ψ x).im) * ∑ i, fderiv ℝ a x (e i) * driftRate c T V Y θ x t (e i)) := by
  intro ψ
  have hhPath : IsSlabSobolev T (fun x _ ↦ h x) := Rough.constant_slab hT hh
  have hi : Integrable (rateDensity c T V Y θ t h) := (movingForm_deriv hT H hhPath ht).1
  let F (i : Fin 3) (x : ℝ³) := rateFlux c T V Y θ t h i x
  have hF (i : Fin 3) : JetEnvelope (tsupport a) 1 (F i) := rateFlux_jet hT H ht hm hV hh i
  have he (x : ℝ³) (hx : x ∈ tsupport a) : rateDensity c T V Y θ t h x =
      phaseRateDensity c T V Y θ t ψ x + ∑ i, dx i (F i) x :=
    rate_phase_eq hT H ht hh (norm_ne_zero_iff.mp (hm.trans_le (hV x hx)).ne')
  obtain ⟨hI,hE⟩ := cutoff_split ha hi hF he
  refine ⟨hI,?_⟩
  rw [formRate,hE,sub_eq_add_neg,← integral_neg]
  congr 1
  apply integral_congr_ae
  exact .of_forall fun x ↦ by
    by_cases hx : x ∈ tsupport a
    · have hC (i : Fin 3) :=
        dx_sliceEll_difference hT H ht (norm_ne_zero_iff.mp (hm.trans_le (hV x hx)).ne') i
      simp only [F,rateFlux,rateFluxCoeff]
      simp only [hC]
      simp only [Fin.sum_univ_three,dx,ψ]
      ring
    · have hz (i : Fin 3) : fderiv ℝ a x (e i) = 0 := by
        by_contra hn
        exact hx (support_fderiv_subset ℝ (fun h₀ ↦ hn (by rw [h₀]; rfl)))
      simp only [Fin.sum_univ_three,F,dx,hz,zero_mul,zero_div,add_zero,sub_zero,neg_zero,mul_zero]

end GPFilament
