/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftEnergyExteriorComponents
public import GPFilament.Linear.LiftEnergySums
import GPFilament.Linear.RegionalGeometry
import GPFilament.Linear.LiftGramArea
import GPFilament.Linear.LiftEnergyPointwise
import GPFilament.Linear.LiftEnergyVortex
import GPFilament.Linear.LiftGramAlgebra

/-! # Pointwise normal gradient and amplitude bounds for a reduced lift -/

@[expose] public noncomputable section

open Set Metric Filter Function
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The regularized inverse radius used in the lift energies. -/
def energyRadiusWeight (y : ℝ²) : ℝ := (max 1 ‖y‖)⁻¹

theorem energy_weight_nonneg (y : ℝ²) : 0 ≤ energyRadiusWeight y := by unfold energyRadiusWeight; positivity

theorem energy_weight_le_one (y : ℝ²) : energyRadiusWeight y ≤ 1 :=
  (inv_le_one₀ (zero_lt_one.trans_le (le_max_left 1 ‖y‖))).2 (le_max_left _ _)

theorem energy_weight_eq_inv {y : ℝ²} (hy : 1 ≤ ‖y‖) : energyRadiusWeight y = ‖y‖⁻¹ := by
  rw [energyRadiusWeight,max_eq_right hy]

/-- The factor containing the phase drops out of the real amplitude pairing. -/
theorem lift_inner_mul_right (z u : ℂ) : ⟪z,z * u⟫_ℝ = ‖z‖ ^ 2 * u.re := by
  rw [Complex.sq_norm]
  simp only [Moving.real_inner_complex,Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
  ring

set_option maxHeartbeats 850000 in
theorem lift_transverse_pointwise {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ C ≥ 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ},
      IsLiftBackground w K P B μ t → B.d ≤ 1 → B.ε ≤ 1 → K * B.ε * |Real.log B.ε| ≤ 1 →
      ∀ {a : ℝ → ℝ²}, ContDiff ℝ ∞ a → Periodic a B.L → ∀ s (y : ℝ²), y ∈ ball 0 B.R →
        ‖B.reduced t w (B.lift t a) s y‖ ≤ C * ‖a s‖ * energyRadiusWeight y ∧
        ‖fderiv ℝ (B.reduced t w (B.lift t a) s) y‖ ≤ C * ‖a s‖ * energyRadiusWeight y ^ 2 ∧
        |⟪GLSolvability.vortex w y, B.reduced t w (B.lift t a) s y⟫_ℝ| ≤
          C * ‖a s‖ * energyRadiusWeight y ^ 2 := by
  obtain ⟨A,hA,hcore⟩ := lift_raw_core_jet hw K
  obtain ⟨D,hD,hext⟩ := lift_exterior_component_jets hw K P
  obtain ⟨E,hE,hamp⟩ := lift_exterior_factor_jet hw K P
  let L := max 1 (2 * K)
  let C := 2 * A * L ^ 2 + 2 * D * L + 2 * E
  have hL : 1 ≤ L := le_max_left _ _
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro B μ t H hd he hs a ha hp s y hy
  let z := B.reduced t w (B.lift t a) s
  have hχ : |matchingCutoff (B.R / 4) y| ≤ 1 := gram_cutoff_abs_le B y
  have hW : ‖GLSolvability.vortex w y‖ ≤ 1 := lift_vortex_norm_le hw y
  have hy' := (mem_ball_zero_iff.mp hy).le
  have hr₁ := H.scales.2.2.2.2.2.1
  have hRK := H.scales.2.2.2.2.2.2.1
  have hLC : L ≤ L ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_right hL (zero_le_one.trans hL)]
  have hpA : 0 ≤ 2 * A * L ^ 2 := by positivity
  have hpD : 0 ≤ 2 * D * L := by positivity
  have hA₁ : 2 * A * L ≤ C := by
    change 2 * A * L ≤ 2 * A * L ^ 2 + 2 * D * L + 2 * E
    linarith only [mul_le_mul_of_nonneg_left hLC (show 0 ≤ 2 * A by positivity),hpD,hE]
  have hA₂ : 2 * A * L ^ 2 ≤ C := by
    change _ ≤ 2 * A * L ^ 2 + 2 * D * L + 2 * E
    linarith only [hpD,hE]
  have hD₁ : 2 * D ≤ C := by
    change _ ≤ 2 * A * L ^ 2 + 2 * D * L + 2 * E
    linarith only [mul_le_mul_of_nonneg_left hL (show 0 ≤ 2 * D by positivity),hpA,hE]
  have hD₂ : 2 * D * L ≤ C := by
    change _ ≤ 2 * A * L ^ 2 + 2 * D * L + 2 * E
    linarith only [hpA,hE]
  have hE₂ : 2 * E ≤ C := by
    change _ ≤ 2 * A * L ^ 2 + 2 * D * L + 2 * E
    linarith only [hpA,hpD]
  by_cases hr : ‖y‖ < B.r₁
  · have hh := lift_sum_chart_jet ha (fun j ↦ (hcore H hs j s y (by linarith)).1)
    have hEq : (fun q ↦ ∑ j : Fin 2, (a s j : ℂ) * translationCore B t s j q) =ᶠ[𝓝 y] z := by
      filter_upwards [isOpen_ball.mem_nhds hy, (isOpen_lt continuous_norm continuous_const).mem_nhds hr]
        with q hq hqr using (lift_reduced_eq_core H hp s hq hqr.le).symm
    have hz := hh.normal.congr hEq
    have hR : max 1 ‖y‖ ≤ L :=
      max_le_max_left _ (by linarith [hr.le,hRK,zero_le_one.trans hr₁])
    have hR₀ : 0 < max 1 ‖y‖ := zero_lt_one.trans_le (le_max_left _ _)
    have hval : 2 * ‖a s‖ * A ≤ C * ‖a s‖ * energyRadiusWeight y := by
      rw [energyRadiusWeight,← div_eq_mul_inv]
      apply (le_div_iff₀ hR₀).2
      calc
        _ ≤ (2 * ‖a s‖ * A) * L := mul_le_mul_of_nonneg_left hR (by positivity)
        _ = (2 * A * L) * ‖a s‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hA₁ (norm_nonneg _)
    have hgrad : 2 * ‖a s‖ * A ≤ C * ‖a s‖ * energyRadiusWeight y ^ 2 := by
      rw [energyRadiusWeight,inv_pow,← div_eq_mul_inv]
      apply (le_div_iff₀ (sq_pos_of_pos hR₀)).2
      calc
        _ ≤ (2 * ‖a s‖ * A) * L ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR₀.le hR 2) (by positivity)
        _ = (2 * A * L ^ 2) * ‖a s‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hA₂ (norm_nonneg _)
    refine ⟨hz.value.trans hval,hz.gradient.trans hgrad,?_⟩
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right hW (norm_nonneg _)).trans (by simpa only [one_mul] using hz.value.trans hgrad))
  · have hr' := le_of_not_gt hr
    have hry := hr₁.trans hr'
    have hEq : (fun q ↦ ∑ j : Fin 2, (a s j : ℂ) * liftExteriorReduced w B μ t j s q) =ᶠ[𝓝 y] z := by
      have hh : B.r₁ / 2 < ‖y‖ := by linarith
      filter_upwards [isOpen_ball.mem_nhds hy, (isOpen_lt continuous_const continuous_norm).mem_nhds hh]
        with q hq hqr using (lift_reduced_eq_exterior_sum hw H hp s hq hqr).symm
    have hh := lift_sum_chart_jet ha (fun j ↦ (hext H hd he j s y hr' hy').2)
    have hz := hh.normal.congr hEq
    rw [energy_weight_eq_inv hry]
    have hval : 2 * ‖a s‖ * (D / ‖y‖) ≤ C * ‖a s‖ * ‖y‖⁻¹ := by
      rw [show 2 * ‖a s‖ * (D / ‖y‖) = (2 * D) * ‖a s‖ * ‖y‖⁻¹ by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD₁ (norm_nonneg _))
        (inv_nonneg.mpr (norm_nonneg _))
    have hgrad : 2 * ‖a s‖ * (D / ‖y‖ ^ 2) ≤ C * ‖a s‖ * ‖y‖⁻¹ ^ 2 := by
      rw [show 2 * ‖a s‖ * (D / ‖y‖ ^ 2) = (2 * D) * ‖a s‖ * ‖y‖⁻¹ ^ 2 by rw [inv_pow]; ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD₁ (norm_nonneg _)) (sq_nonneg _)
    refine ⟨hz.value.trans hval,hz.gradient.trans hgrad,?_⟩
    by_cases hrc : ‖y‖ ≤ 2 * B.r₁
    · have hRy : ‖y‖ ≤ L := by linarith [le_max_right 1 (2 * K)]
      refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right hW (norm_nonneg _)).trans ?_)
      rw [one_mul]
      refine hz.value.trans ?_
      rw [inv_pow,← div_eq_mul_inv]
      apply (le_div_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le hry))).2
      calc
        _ = (2 * D * ‖a s‖) * ‖y‖ := by field_simp [(zero_lt_one.trans_le hry).ne']
        _ ≤ (2 * D * ‖a s‖) * L := mul_le_mul_of_nonneg_left hRy (by positivity)
        _ = (2 * D * L) * ‖a s‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hD₂ (norm_nonneg _)
    · have hcr := Regional.cut_one H.toIsRateBackground.toIsStaticBackground (le_of_not_ge hrc)
      have hsum : z y = ∑ j : Fin 2, (a s j : ℂ) *
          ((matchingCutoff (B.R / 4) y : ℂ) * GLSolvability.vortex w y * liftExteriorFactor w B μ t j s y) := by
        rw [← hEq.eq_of_nhds]
        simp only [liftExteriorReduced,hcr,sub_self,Complex.ofReal_zero,Complex.ofReal_one,
          zero_mul,zero_add,one_mul]
      change |⟪GLSolvability.vortex w y,z y⟫_ℝ| ≤ C * ‖a s‖ * ‖y‖⁻¹ ^ 2
      rw [hsum,Fin.sum_univ_two,inner_add_right]
      have hterm (j : Fin 2) :
          |⟪GLSolvability.vortex w y, (a s j : ℂ) *
            ((matchingCutoff (B.R / 4) y : ℂ) * GLSolvability.vortex w y * liftExteriorFactor w B μ t j s y)⟫_ℝ| ≤
              ‖a s‖ * (E / ‖y‖ ^ 2) := by
        have hprod : (a s j : ℂ) * ((matchingCutoff (B.R / 4) y : ℂ) * GLSolvability.vortex w y *
            liftExteriorFactor w B μ t j s y) = GLSolvability.vortex w y *
            ((a s j : ℂ) * (matchingCutoff (B.R / 4) y : ℂ) * liftExteriorFactor w B μ t j s y) := by ring
        rw [hprod,lift_inner_mul_right,← Complex.ofReal_mul]
        simp only [Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero,
          abs_mul,abs_of_nonneg (sq_nonneg ‖GLSolvability.vortex w y‖)]
        have hh := mul_le_mul (EuclideanSpace.abs_apply_le_norm (a s) j) hχ (abs_nonneg _) (norm_nonneg _)
        calc
          _ ≤ 1 * ((‖a s‖ * 1) * (E / ‖y‖ ^ 2)) :=
            mul_le_mul (pow_le_one₀ (norm_nonneg _) hW) (mul_le_mul hh (hamp H hd he j s y hr' hy').2
              (abs_nonneg _) (by positivity)) (by positivity) zero_le_one
          _ = _ := by ring
      refine ((abs_add_le _ _).trans (add_le_add (hterm 0) (hterm 1))).trans ?_
      rw [show ‖a s‖ * (E / ‖y‖ ^ 2) + ‖a s‖ * (E / ‖y‖ ^ 2) = (2 * E) * ‖a s‖ * ‖y‖⁻¹ ^ 2 by
        rw [inv_pow]; ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE₂ (norm_nonneg _)) (sq_nonneg _)

end GPFilament.LiftSize

end
