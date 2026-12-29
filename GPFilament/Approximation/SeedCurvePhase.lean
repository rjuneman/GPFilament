/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.SeedCurveBatch
public import GPFilament.Approximation.SeedCurveEndpoint
import GPFilament.Inner.RelativePhaseUnique

/-! # Agreement of the old seed profiles in the interpolation chart -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.SeedCurve

open CurveStep ModulationTime ProfileUpdate TubeOperator TubeStep TubeComparison LeadingProfile

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem slow_sample_congr {K : Set (ℝ × P)} {γ γ' e₁ e₁' e₂ e₂' : ℝ → ℝ × P → ℝ³}
    (h : ∀ t ∈ K, (γ · t) = (γ' · t) ∧ (e₁ · t) = (e₁' · t) ∧ (e₂ · t) = (e₂' · t)) :
    EqOn (sample 1 K γ e₁ e₂) (sample 1 K γ' e₁' e₂') (uSet K) := by
  intro p hp
  have H := h p.2 hp.2
  have he {f g : ℝ → ℝ × P → ℝ³} (hf : ∀ t ∈ K, (f · t) = (g · t)) :
      TubeOperator.timeVelocity 1 K f p.1 p.2 = TubeOperator.timeVelocity 1 K g p.1 p.2 := by
    have H' : EqOn (f p.1) (g p.1) K := fun t ht ↦ congrFun (hf t ht) p.1
    unfold TubeOperator.timeVelocity
    rw [fderivWithin_congr H' (H' hp.2)]
  have h₁ : e₁ p.1 p.2 = e₁' p.1 p.2 := congrFun H.2.1 p.1
  have h₂ : e₂ p.1 p.2 = e₂' p.1 p.2 := congrFun H.2.2 p.1
  unfold sample
  simp only [H.1,H.2.1,H.2.2,h₁,h₂,he (fun t ht ↦ (h t ht).1),
    he (fun t ht ↦ (h t ht).2.1),he (fun t ht ↦ (h t ht).2.2)]

theorem stageResidual_sample_congr {w : ℝ → ℝ} {K : Set (ℝ × P)} {R ε : ℝ}
    {γ γ' e₁ e₁' e₂ e₂' : ℝ → ℝ × P → ℝ³} {κ κ' Ξ Ξ' : Family (ℝ × P)}
    (h : ∀ t ∈ K, (γ · t) = (γ' · t) ∧ (e₁ · t) = (e₁' · t) ∧ (e₂ · t) = (e₂' · t))
    (hk : EqOn (fun z : (ℝ × (ℝ × P)) × ℝ² ↦ Complex.exp (κ z.1 z.2))
      (fun z ↦ Complex.exp (κ' z.1 z.2)) (uSet K ×ˢ ball 0 R))
    (hx : EqOn (uncurry Ξ) (uncurry Ξ') (uSet K ×ˢ ball 0 R))
    {v : ℝ × (ℝ × P)} (hv : v ∈ uSet K) {y : ℝ²} (hy : y ∈ ball 0 R) :
    stageResidual w (coefficients ε 1 (sample 1 K γ e₁ e₂)) K κ Ξ v y =
      stageResidual w (coefficients ε 1 (sample 1 K γ' e₁' e₂')) K κ' Ξ' v y := by
  have hS := slow_sample_congr h hv
  rw [stageResidual_congr isOpen_ball hk hx hv hy]
  let f (v : ℝ × (ℝ × P)) (y : ℝ²) := Complex.exp (κ' v y)*innerFactor w (Ξ' v) y
  have H : (coefficients ε 1 (sample 1 K γ e₁ e₂)).apply K f v y =
      (coefficients ε 1 (sample 1 K γ' e₁' e₂')).apply K f v y := by
    simp only [TubeCoefficients.apply,coefficients,hS]
  exact congrArg (fun z : ℂ ↦
    (z + (1 - ‖f v y‖^2 : ℝ)*f v y) / Complex.exp (κ' v y+logPart w (Ξ' v) y)) H

theorem inner_phase_exp_eq {w : ℝ → ℝ} {ε R ρ : ℝ} {Q : Type}
    {Φ Φ' : ℝ → Q → ℝ² → ℝ} {β β' : ℝ → Q → ℝ} {v : ℝ × Q} {y : ℝ²} {j : ℤ}
    (hε : 0 < ε) (hy : ε*‖y‖ < ρ)
    (hβ : β' v.1 v.2 = β v.1 v.2+2*Real.pi*j)
    (hΦ : ∀ z : ℝ², 0 < ‖z‖ → ‖z‖ < ρ → Φ' v.1 v.2 z = Φ v.1 v.2 z+2*Real.pi*j) :
    Complex.exp (innerExponent w ε R Φ' β' v y) = Complex.exp (innerExponent w ε R Φ β v y) := by
  have H : innerExponent w ε R Φ' β' v y =
      innerExponent w ε R Φ β v y + 2*Real.pi*Complex.I*j := by
    unfold innerExponent
    rw [hβ]
    by_cases h : y = 0
    · subst y
      simp only [LeadingProfile.cutoff_zero (by simp : ‖(0 : ℝ²)‖ ≤ 1),zero_mul,add_zero]
      push_cast
      ring
    · have hY : ‖ε • y‖ = ε*‖y‖ := by rw [norm_smul,Real.norm_of_nonneg hε.le]
      rw [hΦ _ (by rw [hY]; exact mul_pos hε (norm_pos_iff.mpr h)) (by rwa [hY])]
      push_cast
      ring
  rw [H,Complex.exp_add]
  have hE := Complex.exp_int_mul_two_pi_mul_I j
  rw [show (2*(Real.pi:ℂ)*Complex.I*j) = (j:ℂ)*(2*Real.pi*Complex.I) by ring,hE,mul_one]

end GPFilament.SeedCurve
