/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateSpatialJets
import GPFilament.Linear.StaticLiftScaledDirections

/-! # Two transverse derivatives of the centered profile -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.LiftRate

open StaticLift LiftStatic

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²

theorem centered_second_normal_time_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ)
    (d : ℝ) (hd : d ∈ Ioc 0 (1/4)) :
    ∃ C ≥ 0, ∀ {B μ} (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ},
      t ∈ Icc 0 B.T → B.d = d → B.ε ≤ 1 → B.c ≤ B.ε → 1 ≤ |Real.log B.ε| →
      K*B.ε*|Real.log B.ε| ≤ 1 → B.ε^(3/4:ℝ) ≤ 1/2 → B.ε^(1/8:ℝ)*|Real.log B.ε| ≤ 1 →
      ∀ s (y a b : ℝ²), y ∈ ball 0 B.R → ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
        let p : Q := (s,y)
        TimeBound (Icc 0 B.T) t (fun r ↦ along (vertical b) (along (vertical a) (centeredField B p · r)) p)
          (C/(1+‖y‖)^2) := by
  obtain ⟨A,hA,hAB⟩ := centered_field_spatial_jets hw K P d hd
  refine ⟨4*A,by positivity,?_⟩
  intro B μ H t ht hBd he hc hl hs hm hpow s y a b hy ha hb p
  let S := Icc 0 B.T
  let δ := 1+‖y‖
  let D := {q : Q | ‖(dilatedChart δ y q).2‖ < B.R}
  let z : Q := (s,0)
  let f (r : ℝ) := (centeredField B p · r)
  let V : Q := (0,δ⁻¹ • b)
  have Ht := H t ht
  have hT := Ht.toIsMovingTube.positive.2.1
  have hδ : 0 < δ := by unfold δ; positivity
  have hd' := hBd.trans_le (hd.2.trans (by norm_num : (1:ℝ)/4 ≤ 1))
  have hz₀ : dilatedChart δ y z = p := by simp [z,p,dilatedChart]
  have hz : z ∈ D := by change ‖(dilatedChart δ y z).2‖ < B.R; rw [hz₀]; exact mem_ball_zero_iff.mp hy
  have hD : IsOpen D := (isOpen_lt continuous_norm continuous_const).preimage (dilatedChart_smooth δ y).continuous.snd
  have hV : ‖V‖ ≤ δ⁻¹ := by
    simp only [V,Prod.norm_def,norm_zero,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hδ)]
    exact max_le (inv_nonneg.mpr hδ.le) (mul_le_of_le_one_right (inv_nonneg.mpr hδ.le) hb)
  obtain ⟨h₀,h₁⟩ := hAB H ht hBd he hc hl hs hm hpow s y a hy ha
  have hn := (centered_field_chart_jets Ht hd' s hy a h₀ h₁).2
  have hJ : ChartJet B.T D t z 1 (fun _ _ ↦ V) δ⁻¹ := (ChartJet.const V).mono le_rfl hV
  have h := (hn.along hT hD hz ht hJ).timeBound hz ht
  have hEq (r : ℝ) (hr : r ∈ S) : along (vertical b) (along (vertical a) (f r)) p =
      along (fun _ ↦ V) (along (vertical a) (f r) ∘ dilatedChart δ y) z := by
    have hs := (hAB H hr hBd he hc hl hs hm hpow s y a hy ha).1.normal_smooth_from_scaled
    have hdiff := (along_smooth (X := vertical a) contDiffAt_const hs).differentiableAt (by simp)
    have heq : scaledDirection δ y (vertical b) = fun _ ↦ V := rfl
    rw [← heq,along_scaledDirection hδ.ne']
    · rw [hz₀]
    · rwa [hz₀]
  refine (h.congr ht hEq).mono ?_
  change 2*2^1*(A/δ)*δ⁻¹ ≤ 4*A/δ^2
  simp only [div_eq_mul_inv,← inv_pow]
  rw [inv_pow]
  ring_nf
  exact le_rfl

end GPFilament.LiftRate

end
