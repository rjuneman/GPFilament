/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftBackgroundModulus

/-! # The modulus at and beyond the comparison radius -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped Topology

namespace GPFilament.LiftBackground

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem profile_lower_tail {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ R ≥ 1, ∀ r ≥ R, (3/4:ℝ) ≤ w r := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp (hw.tendsto_atTop.eventually
    (Ioi_mem_nhds (by norm_num : (3/4:ℝ) < 1)))
  exact ⟨max R 1,le_max_right _ _,fun r hr ↦ (hR r ((le_max_left _ _).trans hr)).le⟩

theorem norm_field_outside {w : ℝ → ℝ} (hw : IsVortexProfile w) {K : ℝ} {P : ℕ} {B : FilamentData}
    {μ : ℝ → ℝ² → ℝ → ℂ} {t R : ℝ}
    (h : IsTubeBackground w K P B μ t) (ho : IsOuterBackground K B t)
    (he₁ : B.ε ≤ 1) (he₀ : B.ε ≤ Real.log (3/2))
    (hSmall : modulusConstant K P B.d * B.ε ≤ Real.log (3/2))
    (hwR : ∀ r ≥ R, (3/4:ℝ) ≤ w r)
    (x : ℝ³) (hx : R ≤ B.dist t x) (hr : B.r₁ ≤ B.dist t x) :
    ‖B.V x t‖ ∈ Icc (1/2) 2 := by
  have he := h.positive.2.2.1
  have hd := h.positive.2.2.2
  have ht := h.scales.2.2.2
  have hl : Real.exp (Real.log (3/2)) = (3/2:ℝ) := Real.exp_log (by norm_num)
  have hlo : Real.exp (-Real.log (3/2)) = (2/3:ℝ) := by
    rw [Real.exp_neg,hl]
    norm_num
  by_cases hTube : B.dist t x < 8 * B.d/B.ε
  · obtain ⟨s,y,rfl,hy⟩ := point_of_distance h.toIsMovingTube ht hTube
    have hr' : B.r₁ ≤ ‖y‖ := hr.trans_eq hy.symm
    have hy' := hy.trans_lt hTube
    have hr₀ := zero_lt_one.trans_le (h.scales.2.1.trans hr')
    have hμ := abs_le.mp ((modulus_re_small h he₁ s y hr' hy').trans hSmall)
    have hLo := Real.exp_le_exp.mpr hμ.1
    have hHi := Real.exp_le_exp.mpr hμ.2
    rw [hlo] at hLo
    rw [hl] at hHi
    rw [norm_field_at hw h s (by linarith only [hr', h.scales.2.1]) hy']
    have H := mul_le_mul (hwR ‖y‖ (hx.trans_eq hy.symm)) hLo (show (0:ℝ) ≤ 2/3 by norm_num) (hw.pos hr₀).le
    have H' := mul_le_mul (hw.lt_one hr₀).le hHi (Real.exp_pos _).le zero_le_one
    exact ⟨(by norm_num : (1/2:ℝ) ≤ (3/4)*(2/3)).trans H,
      H'.trans (by norm_num)⟩
  · have hOut : 23/4*B.d/B.ε ≤ B.dist t x :=
      (div_le_div_of_nonneg_right (by linarith) he.le).trans (le_of_not_gt hTube)
    obtain ⟨hnz,H⟩ := ho.modulus x hOut
    have hh := H 0 (by decide) 0 (by decide)
    have hℓ : |Real.log ‖B.V x t‖| ≤ B.ε := by
      simpa only [norm_iteratedFDeriv_zero,iteratedDerivWithin_zero,Nat.cast_zero,ite_true,
        zero_add,Real.norm_eq_abs,show (15/8:ℕ) = 1 by decide,Nat.cast_one,Real.rpow_one] using hh
    obtain ⟨ha,hb⟩ := abs_le.mp (hℓ.trans he₀)
    have hE := Real.exp_log (norm_pos_iff.mpr hnz)
    have ha' := Real.exp_le_exp.mpr ha
    have hb' := Real.exp_le_exp.mpr hb
    rw [hE,hlo] at ha'
    rw [hE,hl] at hb'
    exact ⟨(by norm_num : (1/2:ℝ) ≤ 2/3).trans ha', hb'.trans (by norm_num)⟩

end GPFilament.LiftBackground
