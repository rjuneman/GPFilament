/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftGramValueExterior
import GPFilament.Linear.LiftGramCoreEstimates

/-! # Comparison of the core Gram density with the planar vortex -/

@[expose] public noncomputable section

open Set Metric
open scoped InnerProductSpace

namespace GPFilament.LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem gram_core_value_error {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) :
    ∃ C ≥ 0, ∀ {P : ℕ} {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ},
      IsLiftBackground w K P B μ t → B.ε ≤ 1 →
      ∀ s (y : ℝ²), ‖y‖ ≤ B.r₁ → y ∈ ball 0 B.R →
        |gramDensity B 0 1 s t y - speed B.γ t * gramVortexDensity w y| ≤
          C * Real.sqrt B.ε := by
  obtain ⟨A,hA,hAw⟩ := gram_vortex_fderiv_le hw
  let L := max K 0
  refine ⟨(3 / 2) * L * (3 * (A + 3) + 3 * A) + L ^ 3 * A ^ 2,by positivity,?_⟩
  intro P B μ t H he₁ s y hr hy
  let Z (j : Fin 2) := translationCore B t s j y
  let W (j : Fin 2) := fderiv ℝ (GLSolvability.vortex w) y (EuclideanSpace.single j 1)
  have he := H.toIsMovingTube.positive.2.2.1
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hK := (zero_lt_one.trans_le (gram_background_K H)).le
  have hL : L = K := max_eq_left hK
  have hδ : B.ε ^ (7 / 8 : ℝ) ≤ Real.sqrt B.ε := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge he he₁ (by norm_num)
  have hs : Real.sqrt B.ε ≤ 1 := Real.sqrt_le_one.mpr he₁
  have hes : B.ε ≤ Real.sqrt B.ε := by
    calc
      B.ε = Real.sqrt B.ε * Real.sqrt B.ε := (Real.mul_self_sqrt he.le).symm
      _ ≤ _ := mul_le_of_le_one_right (Real.sqrt_nonneg _) hs
  have hW (j : Fin 2) : ‖W j‖ ≤ A := by
    let u := EuclideanSpace.single j (1 : ℝ)
    have hu : ‖u‖ = 1 := by simp [u]
    have hD : ‖fderiv ℝ (GLSolvability.vortex w) y‖ ≤ A :=
      (hAw y).trans (mul_le_of_le_one_right hA
        ((inv_le_one₀ (zero_lt_one.trans_le (le_max_left 1 ‖y‖))).2 (le_max_left _ _)))
    have hh := ((fderiv ℝ (GLSolvability.vortex w) y).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right hD (norm_nonneg u))
    simpa only [hu,mul_one] using hh
  have hΔ (j : Fin 2) : ‖Z j - W j‖ ≤ 3 * Real.sqrt B.ε :=
    (gram_translation_core_error hw H he₁ s j hr).trans (mul_le_mul_of_nonneg_left hδ (by norm_num))
  have hZ (j : Fin 2) : ‖Z j‖ ≤ A + 3 := by
    have hh := (norm_add_le (Z j - W j) (W j)).trans (add_le_add (hΔ j) (hW j))
    rw [sub_add_cancel] at hh
    linarith
  have hden : gramDensity B 0 1 s t y = B.area t s y * ⟪Complex.I * Z 0,Z 1⟫_ℝ := by
    unfold gramDensity
    rw [translation_eq_core_at H ht s 0 hy, translation_eq_core_at H ht s 1 hy, lift_pairing_mul]
    simp [Z,Complex.norm_exp,Complex.mul_re]
  have hA₁ := (gram_area_value H s (mem_ball_zero_iff.mp hy).le).1
  have hA₂ := (gram_area_value H s (mem_ball_zero_iff.mp hy).le).2
  let f := ⟪Complex.I * Z 0,Z 1⟫_ℝ
  let f₀ := gramVortexDensity w y
  have hpair (a b : ℂ) : |⟪Complex.I * a,b⟫_ℝ| ≤ ‖a‖ * ‖b‖ := by
    simpa only [norm_mul,Complex.norm_I,one_mul] using abs_real_inner_le_norm (Complex.I * a) b
  have hf₀ : |f₀| ≤ A ^ 2 :=
    (hpair (W 0) (W 1)).trans ((mul_le_mul (hW 0) (hW 1) (norm_nonneg _) hA).trans_eq (by ring))
  have hf : |f - f₀| ≤ (3 * (A + 3) + 3 * A) * Real.sqrt B.ε := by
    have hdiff : f - f₀ = ⟪Complex.I * (Z 0 - W 0),Z 1⟫_ℝ +
        ⟪Complex.I * W 0,Z 1 - W 1⟫_ℝ := by
      change ⟪Complex.I * Z 0,Z 1⟫_ℝ - ⟪Complex.I * W 0,W 1⟫_ℝ = _
      rw [mul_sub,inner_sub_left,inner_sub_right]
      ring
    rw [hdiff]
    exact ((abs_add_le _ _).trans (add_le_add
      ((hpair _ _).trans (mul_le_mul (hΔ 0) (hZ 1) (norm_nonneg _) (by positivity)))
      ((hpair _ _).trans (mul_le_mul (hW 0) (hΔ 1) (norm_nonneg _) hA)))).trans_eq (by ring)
  have hAr : |B.area t s y - speed B.γ t| ≤ K ^ 3 * Real.sqrt B.ε := by
    calc
      _ ≤ K ^ 2 * B.ε * ‖y‖ := hA₂
      _ ≤ K ^ 2 * Real.sqrt B.ε * K := by
        gcongr
        exact hr.trans H.scales.2.2.2.2.2.2.1
      _ = _ := by ring
  rw [hden]
  change |B.area t s y * f - speed B.γ t * f₀| ≤ _
  rw [show B.area t s y * f - speed B.γ t * f₀ =
    B.area t s y * (f - f₀) + (B.area t s y - speed B.γ t) * f₀ by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,hL]
  exact (add_le_add (mul_le_mul hA₁ hf (abs_nonneg _) (by positivity))
    (mul_le_mul hAr hf₀ (abs_nonneg _) (by positivity))).trans_eq (by ring)

end GPFilament.LiftSize

end
