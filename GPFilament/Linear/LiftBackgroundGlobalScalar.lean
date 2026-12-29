/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftBackgroundMaterialCoefficients
public import GPFilament.Linear.LiftBackgroundFarDensity
public import GPFilament.Linear.LiftBackgroundOuterDensity
public import GPFilament.Linear.LiftBackgroundSupport
public import GPFilament.Linear.LiftBackgroundVolume

/-! # Scalar coefficients through the velocity cutoff and beyond its support -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff Laplacian

namespace GPFilament.LiftBackground

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Uniform coefficient controls and sharper support bounds at an off-core point. -/
structure ScalarBounds (B : FilamentData) (t : ℝ) (x : ℝ³) (C : ℝ) : Prop where
  phase : |phaseMotion B.T B.V B.Y B.θ x t| ≤ C * B.ε
  phaseGrad : ‖fderiv ℝ (phaseMotion B.T B.V B.Y B.θ · t) x‖ ≤ C * B.ε
  phaseDecay : ‖fderiv ℝ (phaseMotion B.T B.V B.Y B.θ · t) x‖ ≤
    C * phaseRateWeight B.ε (B.dist t x)
  phaseLaplace : |(Δ (phaseMotion B.T B.V B.Y B.θ · t)) x| ≤ C * B.ε
  phaseRate : |scalarMotion B.T B.Y (phaseMotion B.T B.V B.Y B.θ) x t| ≤ C * B.ε^(1/8 : ℝ)
  realMotion : |scalarMotion B.T B.Y (logModulus B) x t| ≤ C
  densityGrad : ‖fderiv ℝ (densityMotion B.T B.V B.Y B.θ · t) x‖ ≤ C * B.ε
  densityRate : |scalarMotion B.T B.Y (densityMotion B.T B.V B.Y B.θ) x t| ≤ C
  exterior : x ∉ baseTube B t →
    phaseMotion B.T B.V B.Y B.θ x t = 0 ∧
    fderiv ℝ (phaseMotion B.T B.V B.Y B.θ · t) x = 0 ∧
    (Δ (phaseMotion B.T B.V B.Y B.θ · t)) x = 0 ∧
    scalarMotion B.T B.Y (phaseMotion B.T B.V B.Y B.θ) x t = 0 ∧
    ‖fderiv ℝ (densityMotion B.T B.V B.Y B.θ · t) x‖ ≤ 2 * B.ε^2

theorem global_scalar {K d : ℝ} (hK : 1 ≤ K) (hd : 0 < d) (P : ℕ)
    {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ C ≥ 2, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ},
      B.d = d → B.ε ≤ 1 → B.ε*K ≤ 4*d → 0 < B.T →
      (∀ t ∈ Icc 0 B.T, IsTubeBackground w K P B μ t ∧
        IsOuterBackground K B t ∧ IsGaugeBackground K B t) →
      ∀ {t : ℝ}, t ∈ Icc 0 B.T → ∀ {x : ℝ³}, B.r₁ ≤ B.dist t x →
        ScalarBounds B t x C := by
  obtain ⟨M,hM,hMat⟩ := material_coefficients hK hd P
  obtain ⟨J,hJ,hFar⟩ := far_density hK hd P hw
  let C := M + J + 2
  have hC : 2 ≤ C := by dsimp [C]; linarith
  have hMC : M ≤ C := by dsimp [C]; linarith
  have hJC : J ≤ C := by dsimp [C]; linarith
  refine ⟨C,hC,?_⟩
  intro B μ hBd he₁ he₄ hT h t ht x hr
  obtain ⟨hb,ho,hg⟩ := h t ht
  have he := hb.positive.2.2.1
  have hC₀ : 0 ≤ C := by linarith
  have hr₀ := zero_lt_one.trans_le (hb.scales.2.1.trans hr)
  have hW : 0 ≤ phaseRateWeight B.ε (B.dist t x) := by
    unfold phaseRateWeight
    positivity
  have h96 : (13/2 : ℝ)*B.d/B.ε < 7*d/B.ε := by
    rw [hBd]
    exact div_lt_div_of_pos_right (by linarith) he
  have hZ (hx : 39/8*d/B.ε ≤ B.dist t x) :
      phaseMotion B.T B.V B.Y B.θ x t = 0 ∧
      fderiv ℝ (phaseMotion B.T B.V B.Y B.θ · t) x = 0 ∧
      (Δ (phaseMotion B.T B.V B.Y B.θ · t)) x = 0 ∧
      scalarMotion B.T B.Y (phaseMotion B.T B.V B.Y B.θ) x t = 0 := by
    apply phase_motion_zero hb.toIsMovingTube hg ht
    rw [hBd]
    exact (div_lt_div_of_pos_right (by linarith) he).trans_le hx
  have hExt : x ∉ baseTube B t →
      phaseMotion B.T B.V B.Y B.θ x t = 0 ∧
      fderiv ℝ (phaseMotion B.T B.V B.Y B.θ · t) x = 0 ∧
      (Δ (phaseMotion B.T B.V B.Y B.θ · t)) x = 0 ∧
      scalarMotion B.T B.Y (phaseMotion B.T B.V B.Y B.θ) x t = 0 ∧
      ‖fderiv ℝ (densityMotion B.T B.V B.Y B.θ · t) x‖ ≤ 2 * B.ε^2 := by
    intro hx
    have H : 8*d/B.ε ≤ B.dist t x := by
      rw [← hBd]
      exact le_of_not_gt hx
    obtain ⟨z₀,z₁,z₂,z₃⟩ := hZ ((div_le_div_of_nonneg_right (by linarith) he.le).trans H)
    have h7 : 7*d/B.ε ≤ B.dist t x := (div_le_div_of_nonneg_right (by linarith) he.le).trans H
    exact ⟨z₀,z₁,z₂,z₃,(outer_density_zero_velocity hb.toIsMovingTube ht hg
      (fun τ hτ ↦ (h τ hτ).2.1) he₁ (h96.trans_le h7)).2.1⟩
  by_cases hx : B.dist t x < 39/8*d/B.ε
  · have hx' := hx.trans (div_lt_div_of_pos_right (show 39/8*d < 5*d by linarith) he)
    obtain ⟨q₀,q₁,q₂,q₃,q₄,r₀,k₁,k₂⟩ := hMat hw hBd he₁ hT
      (fun τ hτ ↦ ⟨(h τ hτ).1,(h τ hτ).2.2⟩) ht hr hx'
    have hCε := mul_le_mul_of_nonneg_right hMC he.le
    exact ⟨q₀.trans hCε,q₁.trans hCε,q₂.trans (mul_le_mul_of_nonneg_right hMC hW),
      q₃.trans hCε,q₄.trans (mul_le_mul_of_nonneg_right hMC (by positivity)),r₀.trans hMC,
      k₁.trans hCε,k₂.trans hMC,hExt⟩
  · obtain ⟨z₀,z₁,z₂,z₃⟩ := hZ (le_of_not_gt hx)
    have H : |scalarMotion B.T B.Y (logModulus B) x t| ≤ C ∧
        ‖fderiv ℝ (densityMotion B.T B.V B.Y B.θ · t) x‖ ≤ C * B.ε ∧
        |scalarMotion B.T B.Y (densityMotion B.T B.V B.Y B.θ) x t| ≤ C := by
      by_cases h7 : B.dist t x < 7*d/B.ε
      · have hb₁ : 4*d < B.ε * B.dist t x := by
          rw [mul_comm B.ε (B.dist t x)]
          exact (div_lt_iff₀ he).mp
            ((div_lt_div_of_pos_right (show 4*d < 39/8*d by linarith) he).trans_le (le_of_not_gt hx))
        have hb₂ : B.ε * B.dist t x < 8*d := by
          rw [mul_comm B.ε (B.dist t x)]
          exact (lt_div_iff₀ he).mp (h7.trans (div_lt_div_of_pos_right (by linarith) he))
        obtain ⟨r,k₁,k₂⟩ := hFar hBd hT he he₁ he₄ (fun τ hτ ↦ (h τ hτ).1) ht hg hb₁ hb₂
        exact ⟨r.trans hJC,k₁.trans (mul_le_mul_of_nonneg_right hJC he.le),k₂.trans hJC⟩
      · obtain ⟨r,k₁,k₂⟩ := outer_density_zero_velocity hb.toIsMovingTube ht hg
          (fun τ hτ ↦ (h τ hτ).2.1) he₁ (h96.trans_le (le_of_not_gt h7))
        refine ⟨r.trans (by linarith),k₁.trans ?_,k₂.trans hC⟩
        calc
          _ ≤ 2*B.ε := by nlinarith only [mul_nonneg he.le (sub_nonneg.mpr he₁)]
          _ ≤ _ := mul_le_mul_of_nonneg_right hC he.le
    refine ⟨?_,?_,?_,?_,?_,H.1,H.2.1,H.2.2,hExt⟩
    · simpa only [z₀,abs_zero] using (mul_nonneg hC₀ he.le)
    · simpa only [z₁,norm_zero] using (mul_nonneg hC₀ he.le)
    · simpa only [z₁,norm_zero] using (mul_nonneg hC₀ hW)
    · simpa only [z₂,abs_zero] using (mul_nonneg hC₀ he.le)
    · simpa only [z₃,abs_zero] using (show 0 ≤ C * B.ε^(1/8 : ℝ) by positivity)

end GPFilament.LiftBackground
