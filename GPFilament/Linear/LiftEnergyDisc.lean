/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.DiscPhase

/-! # A disc energy bound by the gradient, amplitude, and core moments -/

@[expose] public noncomputable section

open Set Metric MeasureTheory
open scoped ContDiff InnerProductSpace

namespace GPFilament.LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The signed potential and outer boundary term can be dropped from the disc form. -/
theorem discForm_le_lift_density {w : ℝ → ℝ} (hw : IsVortexProfile w)
    {R : ℝ} (hR : 0 < R) {U : Set ℝ²} (hU : IsOpen U)
    (hball : closedBall 0 R ⊆ U) {z : ℝ² → ℂ} (hz : ContDiffOn ℝ 1 z U) :
    discForm w R z ≤ ∫ y in ball 0 R,
      planarGradSq z y + 2 * ⟪vortex w y, z y⟫_ℝ ^ 2 := by
  have hwc : Continuous fun y : ℝ² ↦ w ‖y‖ := by
    simpa only [hw.norm_vortex] using hw.contDiff_vortex.continuous.norm
  have hgrad : ContinuousOn (planarGradSq z) U := by
    have hfd := (hz.fderiv_of_isOpen hU (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1)).continuousOn
    unfold planarGradSq
    exact continuousOn_finsetSum _ (fun j _ ↦
      (hfd.clm_apply continuousOn_const).norm.pow 2)
  have he : ContinuousOn (fun y ↦ planarGradSq z y + 2 * ⟪vortex w y, z y⟫_ℝ ^ 2) U :=
    hgrad.add ((hw.contDiff_vortex.continuous.continuousOn.inner hz.continuousOn).pow 2 |>.const_mul 2)
  have hf : ContinuousOn (planarFormDensity w z) U :=
    (hgrad.sub ((continuousOn_const.sub (hwc.pow 2).continuousOn).mul (hz.continuousOn.norm.pow 2))).add
      ((hw.contDiff_vortex.continuous.continuousOn.inner hz.continuousOn).pow 2 |>.const_mul 2)
  have hb : 0 ≤ logDeriv w R := by
    rw [logDeriv_apply]
    exact div_nonneg (hw.toGL.deriv_pos hR).le (hw.pos hR).le
  unfold discForm
  refine (sub_le_self _ (mul_nonneg hb (mul_nonneg hR.le
    (intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦ sq_nonneg _)))).trans ?_
  apply setIntegral_mono_on
    (((hf.mono hball).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)
    (((he.mono hball).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)
    measurableSet_ball
  intro y _
  dsimp only [planarFormDensity]
  have hw₀ : 0 ≤ w ‖y‖ := hw.norm_vortex y ▸ norm_nonneg _
  have hw₁ : w ‖y‖ ≤ 1 := by
    rcases eq_or_ne y 0 with rfl | hy
    · simp [hw.apply_zero]
    · exact (hw.lt_one (norm_pos_iff.mpr hy)).le
  exact add_le_add_left (sub_le_self _
    (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hw₀ hw₁)) (sq_nonneg _))) _

/-- Disc coercivity bounds the split energy by quantities that involve no angular-mean projection. -/
theorem splitEnergy_le_lift_density {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ c > 0, ∃ C R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀, ∀ {U : Set ℝ²} {z : ℝ² → ℂ},
      IsOpen U → closedBall 0 R ⊆ U → ContDiffOn ℝ 1 z U →
      c * splitEnergy w R z ≤ (∫ y in ball 0 R,
        planarGradSq z y + 2 * ⟪vortex w y, z y⟫_ℝ ^ 2) +
        C * ∑ j, cutoffMoment w (fun r ↦ max 0 (1 - r)) R z j ^ 2 := by
  let χ (r : ℝ) := max 0 (1 - r)
  have hχ : Continuous χ := continuous_const.max (continuous_const.sub continuous_id)
  obtain ⟨κ,hκ,C,R₀,hR₀,hD⟩ := disc_coercivity hw hχ (fun _ ↦ le_max_left _ _)
    (by norm_num [χ]) (ϱ := 1) (fun r hr ↦ max_eq_left (sub_nonpos.mpr hr))
  refine ⟨min (2 * Real.pi) κ, lt_min (by positivity) hκ, C, R₀, hR₀, ?_⟩
  intro R hR U z hU hball hz
  have hRp := hR₀.trans_le hR
  have h₁ : 0 ≤ ∫ r in (0 : ℝ)..R, (w r * deriv (zeroPhase w z) r) ^ 2 * r :=
    intervalIntegral.integral_nonneg hRp.le (fun _ hr ↦ mul_nonneg (sq_nonneg _) hr.1)
  have h₂ : 0 ≤ ∫ y in ball (0 : ℝ²) R, planarEnergyDensity w (withoutZeroPhase w z) y :=
    integral_nonneg (fun _ ↦ by unfold planarEnergyDensity planarGradSq; positivity)
  unfold splitEnergy
  rw [mul_add]
  exact ((add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) h₁)
    (mul_le_mul_of_nonneg_right (min_le_right _ _) h₂)).trans (hD R hR hU hball hz)).trans
      (add_le_add_left (discForm_le_lift_density hw hRp hU hball hz) _)

end GPFilament.LiftSize

end
