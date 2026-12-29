/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.Filament

/-! # Pointwise estimates for the coefficient rates from their scalar terms -/

@[expose] public noncomputable section

open Set Metric Function
open scoped Laplacian InnerProductSpace

namespace GPFilament.LiftBackground

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e" => fun i : Fin 3 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ³)

theorem abs_three_products (a b : Fin 3 → ℝ) {A B : ℝ}
    (ha : ∀ i, |a i| ≤ A) (hb : ∀ i, |b i| ≤ B) :
    |∑ i, a i * b i| ≤ 3*A*B := by
  have hA := (abs_nonneg _).trans (ha 0)
  rw [← Real.norm_eq_abs]
  refine (norm_sum_le _ _).trans ?_
  have h (i : Fin 3) : ‖a i * b i‖ ≤ A*B := by
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (ha i) (hb i) (abs_nonneg _) hA
  exact (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ h i)).trans_eq (by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    ring)

theorem coeff_rate_bounds {B : FilamentData} {t : ℝ} {x : ℝ³}
    {D M L₀ L₁ Q₀ Q₁ Q₂ Qₜ Rₜ V₀ : ℝ}
    (hc : 0 ≤ B.c) (_hV₀ : 0 ≤ V₀) (hV : ‖B.V x t‖ ≤ V₀)
    (hD : ∀ i, |phaseDrift B.c (B.V · t) (B.Y · t) x (e i)| ≤ D)
    (hM : ∀ i, |modulusSlope (B.V · t) x (e i)| ≤ M)
    (hL₀ : |scalarMotion B.T B.Y (densityMotion B.T B.V B.Y B.θ) x t| ≤ L₀)
    (hL₁ : ‖fderiv ℝ (densityMotion B.T B.V B.Y B.θ · t) x‖ ≤ L₁)
    (hQ₀ : |phaseMotion B.T B.V B.Y B.θ x t| ≤ Q₀)
    (hQ₁ : ‖fderiv ℝ (phaseMotion B.T B.V B.Y B.θ · t) x‖ ≤ Q₁)
    (hQ₂ : |(Δ (phaseMotion B.T B.V B.Y B.θ · t)) x| ≤ Q₂)
    (hQₜ : |scalarMotion B.T B.Y (phaseMotion B.T B.V B.Y B.θ) x t| ≤ Qₜ)
    (hRr : |scalarMotion B.T B.Y (residualReal B.c B.T B.V) x t| ≤ Rₜ)
    (hRi : |scalarMotion B.T B.Y (residualImag B.c B.T B.V) x t| ≤ Rₜ) :
    |mixedRate B.c B.T B.V B.Y B.θ x t| ≤
      B.c*L₀ + 3*D*L₁ + 2*Rₜ + 2*Q₂ + 12*M*Q₁ + 4*V₀^2*Q₀ ∧
    |potentialRate B.c B.T B.V B.Y B.θ x t| ≤ Rₜ + B.c*Qₜ + 3*D*Q₁ := by
  let k := densityMotion B.T B.V B.Y B.θ
  let a := phaseMotion B.T B.V B.Y B.θ
  have hKi (i : Fin 3) : |fderiv ℝ (k · t) x (e i)| ≤ L₁ := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ (k · t) x).le_opNorm _).trans (by simpa using hL₁)
  have hAi (i : Fin 3) : |fderiv ℝ (a · t) x (e i)| ≤ Q₁ := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ (a · t) x).le_opNorm _).trans (by simpa using hQ₁)
  have hFluxK := abs_three_products _ _ hD hKi
  have hFluxA := abs_three_products _ _ hD hAi
  have hFluxM := abs_three_products _ _ hM hAi
  have hAmp : |4*‖B.V x t‖^2 * a x t| ≤ 4*V₀^2*Q₀ := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4*‖B.V x t‖^2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hV 2)
      (by norm_num)) hQ₀ (abs_nonneg _) (by positivity)
  constructor
  · unfold mixedRate
    calc
      _ ≤ (B.c*L₀ + 3*D*L₁ + 2*Rₜ + 2*(Q₂+2*(3*M*Q₁))) + 4*V₀^2*Q₀ :=
        (abs_sub _ _).trans (add_le_add ?_ hAmp)
      _ = _ := by ring
    refine (abs_add_le ..).trans (add_le_add ?_ ?_)
    · refine (abs_sub _ _).trans (add_le_add ((abs_add_le ..).trans (add_le_add ?_ hFluxK)) ?_)
      · rw [abs_mul,abs_of_nonneg hc]
        exact mul_le_mul_of_nonneg_left hL₀ hc
      · rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        exact mul_le_mul_of_nonneg_left hRi (by norm_num)
    · rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      refine mul_le_mul_of_nonneg_left ((abs_add_le ..).trans (add_le_add hQ₂ ?_)) (by norm_num)
      rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left hFluxM (by norm_num)
  · unfold potentialRate
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) hFluxA)
    · rwa [abs_neg]
    · rw [abs_mul,abs_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left hQₜ hc

end GPFilament.LiftBackground
