/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateMaterialForm
public import GPFilament.Linear.LiftRateRemainderEnergy
import GPFilament.Linear.RegionalGeometry
import GPFilament.Linear.RegionalComparison

/-! # The mixed form estimate for the material lift -/

@[expose] public noncomputable section

open Set Function MeasureTheory
open scoped ContDiff InnerProductSpace

namespace GPFilament.LiftRate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The full form against the first material derivative of a lift. -/
theorem material_form_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ C ≥ 0, ∃ ε₀ > 0,
      ∀ {B μ} (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (_ht : t ∈ Icc 0 B.T),
        B.d = d → B.ε ≤ ε₀ → ∀ {a : ℝ → ℝ²}, ContDiff ℝ ∞ a → Periodic a B.L →
          |∫ x, ⟪LiftStatic.jacobiSource B a x t,timeLift B a x t⟫_ℝ| ≤ C*energy B a ∧
            ∀ {u : ℝ³ → ℂ}, IsSobolevSmooth u →
              |movingForm B.c (B.V · t) (B.Y · t) (B.θ · t) (timeLift B a · t) u| ≤
                C*(B.auxEnergy t w u + energy B a) := by
  obtain ⟨ds,hds,hForm⟩ := material_form_of_remainder_bound hw K P
  obtain ⟨e,he,hSmall⟩ := Regional.eventually_log_small (M := max 1 K) (η := 1)
    (p := 1) (q := 0) zero_lt_one zero_lt_one
  refine ⟨min 1 ds,lt_min zero_lt_one hds,?_⟩
  intro d hd
  have hd₁ := hd.2.trans (min_le_left _ _)
  obtain ⟨F,hF,R₀,hR₀,hRemainder⟩ := materialRemainder_aux_bound hw K P d hd.1 hd₁
  obtain ⟨C,hC,ef,hef,hF'⟩ := hForm d ⟨hd.1,hd.2.trans (min_le_right _ _)⟩ F hF
  let ε₀ := min ef (min e (min (4*d/R₀) (min (1/4) (Real.exp (-1)))))
  refine ⟨C,hC,ε₀,lt_min hef (lt_min he (lt_min (by positivity [hd.1])
    (lt_min (by norm_num) (Real.exp_pos _)))),?_⟩
  intro B μ H t ht hBd he' a ha hp
  have Ht := H t ht
  have he₀ := Ht.scales.2.2.2.1
  have he₁ := he'.trans (min_le_right _ _)
  have he₂ := he₁.trans (min_le_right _ _)
  have he₃ := he₂.trans (min_le_right _ _)
  have he₄ := he₃.trans (min_le_left _ _)
  have hε₁ : B.ε ≤ 1 := he₄.trans (by norm_num)
  have hm : B.ε^(3/4:ℝ) ≤ 1/2 := by
    calc
      _ ≤ B.ε^(1/2:ℝ) := Real.rpow_le_rpow_of_exponent_ge he₀ hε₁ (by norm_num)
      _ = √B.ε := (Real.sqrt_eq_rpow _).symm
      _ ≤ 1/2 := (Real.sqrt_le_sqrt he₄).trans_eq (by norm_num)
  have hlog : 1 ≤ |Real.log B.ε| := by
    have h := Real.log_le_log he₀ (he₃.trans (min_le_right _ _))
    rw [Real.log_exp] at h
    exact (by linarith : 1 ≤ -Real.log B.ε).trans (neg_le_abs _)
  have hsmall : K*B.ε*|Real.log B.ε| ≤ 1 := by
    have h := hSmall he₀ (he₁.trans (min_le_left _ _))
    rw [Real.rpow_one,Real.rpow_zero,mul_one] at h
    refine le_trans ?_ h
    calc
      _ ≤ max 1 K*B.ε*|Real.log B.ε| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) he₀.le) (abs_nonneg _)
      _ ≤ _ := by
        have hp := mul_nonneg (zero_le_one.trans (le_max_left 1 K)) he₀.le
        nlinarith only [hp]
  have hR : R₀ ≤ B.R := by
    have h := (le_div_iff₀ hR₀).mp (he₂.trans (min_le_left _ _))
    unfold FilamentData.R
    rw [hBd]
    exact (le_div_iff₀ he₀).mpr (by simpa only [mul_comm] using h)
  exact hF' Ht hBd (he'.trans (min_le_left _ _)) ha hp
    (hRemainder H ht hBd hε₁ hlog hsmall hm hR ha hp)

end GPFilament.LiftRate

end
