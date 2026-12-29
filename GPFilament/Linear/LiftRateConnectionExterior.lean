/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateConnectionDensity
public import GPFilament.Linear.LiftRateExterior
import GPFilament.Linear.LiftGramAlgebra

/-! # The exterior phase and amplitude formula for the connection density -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.LiftRate

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

def connectionExteriorWeight (B : FilamentData) (μ : ℝ → ℝ² → ℝ → ℂ)
    (s : ℝ) (y : ℝ²) (r : ℝ) : ℝ :=
  B.c * B.area r s y * (matchingCutoff (B.R/4) y)^2 * Real.exp (2 * (μ s y r).re)

def exteriorSum (w : ℝ → ℝ) (B : FilamentData) (μ : ℝ → ℝ² → ℝ → ℂ)
    (a : ℝ → ℝ²) (s : ℝ) (y : ℝ²) (r : ℝ) : ℂ :=
  ∑ i, (a s i : ℂ) * gramExteriorJet w B μ i s r y

def exteriorSumRate (w : ℝ → ℝ) (B : FilamentData) (μ : ℝ → ℝ² → ℝ → ℂ)
    (a : ℝ → ℝ²) (s : ℝ) (y : ℝ²) (q : ℕ) (r : ℝ) : ℂ :=
  ∑ i, (a s i : ℂ) * exteriorJetRate w B μ s i y q r

theorem exteriorSum_derivatives {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (hd : B.d ≤ 1) (a : ℝ → ℝ²) (s : ℝ) {y : ℝ²} (hr : B.r₁ ≤ ‖y‖) (hy : ‖y‖ ≤ B.R) :
    HasDerivWithinAt (exteriorSum w B μ a s y) (exteriorSumRate w B μ a s y 1 t) (Icc 0 B.T) t ∧
      HasDerivWithinAt (exteriorSumRate w B μ a s y 1) (exteriorSumRate w B μ a s y 2 t) (Icc 0 B.T) t := by
  constructor
  · exact HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ ↦
      ((exteriorJet_time_rates H hd s i hr hy).1.const_mul (a s i : ℂ))
  · exact HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ ↦
      ((exteriorJet_time_rates H hd s i hr hy).2.const_mul (a s i : ℂ))

theorem connectionDensity_exterior {w K P B μ t} (hw : IsVortexProfile w)
    (H : IsLiftBackground w K P B μ t) (hd : B.d ≤ 1)
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L)
    (s : ℝ) {y : ℝ²} (hr : B.r₁ ≤ ‖y‖) (hy : y ∈ ball 0 B.R) :
    connectionDensity B a t (s,y) = connectionExteriorWeight B μ s y t *
      connectionBracket (exteriorSum w B μ a s y t) (exteriorSumRate w B μ a s y 1 t)
        ((valueTimeJet B.T μ s y 1 t).im) := by
  let S := Icc 0 B.T
  let D : Set ℝ² := {z | B.r₁ / 2 < ‖z‖ ∧ ‖z‖ < 8 * B.d / B.ε}
  have hD : IsOpen D := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  let χ := matchingCutoff (B.R/4) y
  let U := (χ : ℂ) * residualUnit y
  let m := μ s y
  let m₁ := valueTimeJet B.T μ s y 1 t
  let e (r : ℝ) := U * Complex.exp (m r)
  let G := exteriorSum w B μ a s y
  let j := exteriorSumRate w B μ a s y 1 t
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hT := H.toIsMovingTube.positive.2.1
  have hy₀ := (mem_ball_zero_iff.mp hy).le
  have hyμ : y ∈ D := ⟨by linarith only [hr,H.scales.2.2.2.2.2.1],
    (gram_scaled_radius H hd hy₀).2⟩
  have hm : HasDerivWithinAt m m₁ S t := by
    simpa only [m₁,m,valueTimeJet,gramJetValue_zero] using
      gram_hasDeriv_jet_t hT hD hyμ H.tubeSmooth.2.2 ht s 0 (fun _ ↦ 0)
  have he (r : ℝ) (htr : r ∈ S) : dephasedLift B a s y r = e r * G r := by
    unfold dephasedLift G exteriorSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [LiftStatic.translationCore_exterior hw H htr s i hr hy]
    dsimp only [e,U,m,χ]
    ring
  have hg := (exteriorSum_derivatives H hd a s hr hy₀).1
  have hj : HasDerivWithinAt (dephasedLift B a s y) (e t * (j + m₁ * G t)) S t := by
    have H' := (hm.cexp.const_mul U).mul hg
    change HasDerivWithinAt (fun r ↦ e r * G r) _ _ _ at H'
    exact (H'.congr he (he t ht)).congr_deriv (by dsimp only [e]; ring)
  have he₁ : dephasedRate B a s y t = e t * (j + m₁ * G t) :=
    (((dephasedLift_derivatives H a s hy).1).derivWithin (uniqueDiffOn_Icc hT t ht)).symm.trans
      (hj.derivWithin (uniqueDiffOn_Icc hT t ht))
  rw [connectionDensity_eq H ha hp s hy,he t ht,he₁]
  have hI := connection_inner (e t) (G t) j m₁ 0
  simp only [Complex.ofReal_zero,add_zero] at hI
  rw [hI]
  have hen : (e t).re^2 + (e t).im^2 = χ^2 * Real.exp (2*(m t).re) := by
    have hyne : y ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans_le (H.scales.2.2.2.2.2.1.trans hr)).ne'
    rw [pow_two,pow_two,← Complex.normSq_apply,Complex.normSq_eq_norm_sq]
    simp only [e,U,norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs,mul_pow,
      sq_abs,lift_residual_unit_sq hyne,mul_one]
    rw [show (Real.exp (m t).re)^2 = Real.exp (2*(m t).re) by rw [pow_two,← Real.exp_add,← two_mul]]
  rw [hen]
  dsimp only [connectionExteriorWeight,χ,m,G,j,m₁]
  ring

theorem connectionExteriorWeight_rate {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    (hd : B.d ≤ 1) (s : ℝ) {y : ℝ²} (hr : B.r₁ ≤ ‖y‖) (hy : y ∈ ball 0 B.R) :
    HasDerivWithinAt (connectionExteriorWeight B μ s y)
      (connectionExteriorWeight B μ s y t *
        (fieldDivergence (B.Y · t) (B.point t s y) + 2*(valueTimeJet B.T μ s y 1 t).re))
      (Icc 0 B.T) t := by
  have Ht := H t ht
  let D : Set ℝ² := {z | B.r₁ / 2 < ‖z‖ ∧ ‖z‖ < 8 * B.d / B.ε}
  have hD : IsOpen D := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hyμ : y ∈ D := ⟨by linarith only [hr,Ht.scales.2.2.2.2.2.1],
    (gram_scaled_radius Ht hd (mem_ball_zero_iff.mp hy).le).2⟩
  have hT := Ht.toIsMovingTube.positive.2.1
  have hm : HasDerivWithinAt (μ s y) (valueTimeJet B.T μ s y 1 t) (Icc 0 B.T) t := by
    simpa only [valueTimeJet,gramJetValue_zero] using
      gram_hasDeriv_jet_t hT hD hyμ Ht.tubeSmooth.2.2 ht s 0 (fun _ ↦ 0)
  have hμ := (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t hm).const_mul 2
  have hA := ((area_material_derivative H ht s hy).const_mul B.c).mul_const ((matchingCutoff (B.R/4) y)^2)
  have h := hA.mul hμ.exp
  change HasDerivWithinAt (connectionExteriorWeight B μ s y) _ _ _ at h
  refine h.congr_deriv ?_
  simp only [connectionExteriorWeight,Function.comp_apply,Complex.reCLM_apply]
  ring

end GPFilament.LiftRate

end
