/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateWeakPairingSplit
import GPFilament.Linear.LiftRateCoefficientEnvelopes
import GPFilament.Linear.LiftTube

/-! # Inverse-radius envelopes for the weak flux and lower-order source -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.LiftRate

open LiftStatic LiftSize Moving

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²

theorem weak_lower_envelope {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    {m A D : ℝ} (hm : 0 < m) (hA : 0 ≤ A) (hD : 0 ≤ D)
    {W : Q → ℂ} (hW : ContDiff ℝ ∞ W)
    (hB : ∀ s y, y ∈ ball 0 B.R → ‖W (s,y)‖ ≤ A*B.ε/(1+‖y‖) ∧
      ‖along (horizontal (B.e₁ · t) (B.e₂ · t)) W (s,y)‖ ≤ A*B.ε/(1+‖y‖))
    (hC : ∀ s y, y ∈ ball 0 B.R → ‖weakTangentCorrection B t m (s,y)‖ ≤ D*B.ε)
    {b : ℝ → ℝ²} (hb : Continuous b) (i : Fin 2) :
    let A₀ := (2*K+6*K^2)*A
    let L := weakLowerSource B t m W (fun s ↦ b s i)
    (∀ s y, y ∈ ball 0 B.R → ‖scaledWeakSource B t W (s,y)‖ ≤ A₀*(max 1 ‖y‖)⁻¹) ∧
      (∀ s y, ‖y‖ ≤ B.R → ‖L s y‖ ≤ ((A+D*A₀)*B.ε)*(max 1 ‖y‖)⁻¹*‖b s‖) := by
  intro A₀ L
  have Ht := H t ht
  have Hs := Ht.toIsRateBackground.toIsStaticBackground
  have hK := zero_le_one.trans (gram_background_K Ht)
  have he := Ht.scales.2.2.2.1
  have hA₀ : 0 ≤ A₀ := by unfold A₀; positivity
  have hS (s : ℝ) (y : ℝ²) (hy : y ∈ ball 0 B.R) : ‖scaledWeakSource B t W (s,y)‖ ≤ A₀/(1+‖y‖) := by
    have h := (area_time_bound H ht s hy).value
    rw [Real.norm_eq_abs] at h
    unfold scaledWeakSource
    rw [norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos he]
    exact (mul_le_mul (div_le_div_of_nonneg_right h he.le) (hB s y hy).1 (norm_nonneg _) (by positivity)).trans_eq (by
      unfold A₀
      field_simp [he.ne'])
  have hinv (y : ℝ²) : (1+‖y‖)⁻¹ ≤ (max 1 ‖y‖)⁻¹ := inv_anti₀
    (zero_lt_one.trans_le (le_max_left 1 ‖y‖)) (max_le (by linarith [norm_nonneg y]) (by linarith))
  refine ⟨fun s y hy ↦ (hS s y hy).trans (by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (hinv y) hA₀),?_⟩
  intro s y hy
  have hc : ContinuousOn (uncurry L) (univ ×ˢ closedBall 0 B.R) :=
    weakLowerSource_continuousOn Hs hm hW ((EuclideanSpace.proj i).continuous.comp hb)
  have hc₀ : ContinuousOn (L s) (closedBall 0 B.R) := hc.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun z hz ↦ ⟨mem_univ _,hz⟩)
  have hR := LiftGeometry.radius_pos Ht.toIsMovingTube
  have hc₁ : Continuous (fun z : ℝ² ↦ ((A+D*A₀)*B.ε)*(max 1 ‖z‖)⁻¹*‖b s‖) :=
    (((continuous_const.max continuous_norm).inv₀ (fun _ ↦
      (zero_lt_one.trans_le (le_max_left 1 _)).ne')).const_mul _).mul_const _
  have hclos : y ∈ closure (ball (0:ℝ²) B.R) := by
    rw [closure_ball _ hR.ne']
    exact mem_closedBall_zero_iff.mpr hy
  have hc₂ := hc₀.norm y (mem_closedBall_zero_iff.mpr hy)
  refine ContinuousWithinAt.closure_le hclos (hc₂.mono ball_subset_closedBall) hc₁.continuousWithinAt ?_
  intro z hz
  have hl (z : ℝ²) (hz : z ∈ ball 0 B.R) : ‖L s z‖ ≤ (A+D*A₀)*B.ε/(1+‖z‖)*‖b s‖ := by
    unfold L weakLowerSource weakFluxCorrection
    refine (norm_add_le ..).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,norm_mul,norm_star]
    have hb' := EuclideanSpace.abs_apply_le_norm (b s) i
    refine (add_le_add (mul_le_mul hb' (hB s z hz).2 (norm_nonneg _) (norm_nonneg _))
      (mul_le_mul hb' (mul_le_mul (hC s z hz) (hS s z hz) (norm_nonneg _) (by positivity)) (by positivity) (norm_nonneg _))).trans_eq ?_
    simp only [div_eq_mul_inv]
    ring
  refine (hl z hz).trans ?_
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hinv z) (by positivity)) (norm_nonneg _)

end GPFilament.LiftRate

end
