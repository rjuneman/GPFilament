/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftData
import GPFilament.Linear.LiftEnergyChartJet
import GPFilament.Linear.LiftTube
import GPFilament.Linear.ExteriorPullback

/-! # The nonradial part of the core phase rate -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.Projections

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem corePhase_rate_difference {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (s : ℝ) {y : ℝ²} (hy : ‖y‖ ≤ 2 * B.r₁) :
    |deriv (fun u ↦ B.Θ u y t) s - deriv (fun u ↦ B.Θ u 0 t) s| ≤
      K * B.ε * |Real.log B.ε| * ‖y‖ := by
  let δ := K * B.ε * |Real.log B.ε|
  let R := 2 * B.r₁
  let D := closedBall (0 : ℝ²) R
  let W := ball (0 : ℝ²) (8 * B.d / B.ε)
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hT := H.toIsMovingTube.positive.2.1
  have hR : 0 < R := by linarith [H.scales.2.2.2.2.2.1]
  have hsub : D ⊆ W := by
    intro z hz
    change z ∈ ball (0 : ℝ²) (8 * B.d / B.ε)
    rw [LiftGeometry.radius_eq]
    exact mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt
      (by linarith [H.scales.2.2.2.2.2.2.2.1,LiftGeometry.radius_pos H.toIsMovingTube]))
  have hdiff (u : ℝ) (z : ℝ²) (hz : z ∈ D) :
      DifferentiableAt ℝ (fun x ↦ B.Θ u x t) z :=
    (tube_slice_contDiffAt ht u isOpen_ball (hsub hz) H.tubeSmooth.1).differentiableAt (by simp)
  have hS (z : ℝ²) (hz : z ∈ D) :
      Differentiable ℝ (fun u ↦ B.Θ u z t) := by
    let A (u : ℝ) : (ℝ × ℝ²) × ℝ := ((u,z),t)
    have hA : ContDiff ℝ ∞ A := (contDiff_id.prodMk contDiff_const).prodMk contDiff_const
    have hh := H.tubeSmooth.1.comp hA.contDiffOn
      (show MapsTo A univ ((univ ×ˢ W) ×ˢ Icc 0 B.T) from fun u _ ↦ ⟨⟨mem_univ _,hsub hz⟩,ht⟩)
    exact (contDiffOn_univ.mp hh).differentiable (by simp)
  have hjet (z : ℝ²) (hz : z ∈ D) (u : ℝ) (e : ℝ²) (he : ‖e‖ ≤ 1) :
      ‖deriv (fun v ↦ fderiv ℝ (fun x ↦ B.Θ v x t) z e) u‖ ≤ δ := by
    have hJ (i k : ℕ) (h : i + k ≤ 3) (hi : i ≠ 0) : ‖tubeJet B.T B.Θ i k 0 u z t‖ ≤ δ := by
      have hh := H.coreJets i k 0 h (by decide) u z hz
      exact (le_max_right _ _).trans (by simpa only [hi,ite_false,Nat.zero_le,ite_true] using hh)
    exact (tube_normal_energyJet hT isOpen_ball ht u (hsub hz) H.tubeSmooth.1 he
      (hJ 1 0 (by decide) (by decide)) (hJ 2 0 (by decide) (by decide))
      (hJ 1 1 (by decide) (by decide))).deriv_le
  have hlip (z : ℝ²) (hz : z ∈ D) (e : ℝ²) (he : ‖e‖ ≤ 1) (u v : ℝ) :
      ‖fderiv ℝ (fun x ↦ B.Θ u x t) z e - fderiv ℝ (fun x ↦ B.Θ v x t) z e‖ ≤ δ * ‖u - v‖ := by
    apply Convex.norm_image_sub_le_of_norm_deriv_le (s := (univ : Set ℝ))
      (hs := convex_univ) (xs := mem_univ v) (ys := mem_univ u)
    · intro a _
      have h := gram_hasDeriv_jet_s hT isOpen_ball (hsub hz) H.tubeSmooth.1 ht a 1 (fun _ ↦ e)
      simp only [gramJetValue_one] at h
      exact h.differentiableAt
    · intro a _
      exact hjet z hz a e he
  let F (u : ℝ) := B.Θ u y t - B.Θ u 0 t
  have hdiffF : DifferentiableAt ℝ F s := (hS y (mem_closedBall_zero_iff.mpr hy) s).sub
    (hS 0 (mem_closedBall_self hR.le) s)
  have hF (u v : ℝ) : ‖F u - F v‖ ≤ (δ * ‖y‖) * ‖u - v‖ := by
    let f (z : ℝ²) := B.Θ u z t - B.Θ v z t
    let df (z : ℝ²) := fderiv ℝ (fun x ↦ B.Θ u x t) z - fderiv ℝ (fun x ↦ B.Θ v x t) z
    have hf (z : ℝ²) (hz : z ∈ D) : HasFDerivWithinAt f (df z) D z :=
      ((hdiff u z hz).hasFDerivAt.sub (hdiff v z hz).hasFDerivAt).hasFDerivWithinAt
    have hn (z : ℝ²) (hz : z ∈ D) : ‖df z‖ ≤ δ * ‖u - v‖ := by
      have hδ : 0 ≤ δ := by
        dsimp only [δ]
        positivity [gram_background_K H,H.scales.2.2.2.1]
      apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hδ (norm_nonneg _))
      intro e
      by_cases he : e = 0
      · simp [he]
      have hpos := norm_pos_iff.mpr he
      let e' := ‖e‖⁻¹ • e
      have he' : ‖e'‖ ≤ 1 := by
        rw [show ‖e'‖ = ‖e‖⁻¹ * ‖e‖ by simp [e',norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)],
          inv_mul_cancel₀ hpos.ne']
      have hb : ‖df z e'‖ ≤ δ * ‖u - v‖ := hlip z hz e' he' u v
      have heq : ‖e‖ • e' = e := by dsimp [e']; rw [smul_smul,mul_inv_cancel₀ hpos.ne',one_smul]
      have hN : ‖df z e‖ = ‖e‖ * ‖df z e'‖ := by
        conv_lhs => rw [← heq]
        rw [map_smul,norm_smul,Real.norm_of_nonneg hpos.le]
      rw [hN]
      exact (mul_le_mul_of_nonneg_left hb hpos.le).trans_eq (by ring)
    have hh := (convex_closedBall (0 : ℝ²) R).norm_image_sub_le_of_norm_hasFDerivWithin_le hf hn
      (mem_closedBall_self hR.le) (mem_closedBall_zero_iff.mpr hy)
    rw [sub_zero] at hh
    change ‖B.Θ u y t - B.Θ v y t - (B.Θ u 0 t - B.Θ v 0 t)‖ ≤ _ at hh
    rw [show F u - F v = B.Θ u y t - B.Θ v y t - (B.Θ u 0 t - B.Θ v 0 t) by unfold F; ring]
    exact hh.trans_eq (by ring)
  have hL : LipschitzWith ⟨δ * ‖y‖,by dsimp only [δ]; positivity [gram_background_K H,H.scales.2.2.2.1]⟩ F :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      change dist (F u) (F v) ≤ (δ * ‖y‖) * dist u v
      simpa only [dist_eq_norm] using hF u v
  have hb := norm_deriv_le_of_lipschitz (x₀ := s) hL
  rw [show deriv F s = deriv (fun u ↦ B.Θ u y t) s - deriv (fun u ↦ B.Θ u 0 t) s from
    ((hS y (mem_closedBall_zero_iff.mpr hy) s).hasDerivAt.sub
      (hS 0 (mem_closedBall_self hR.le) s).hasDerivAt).deriv,Real.norm_eq_abs] at hb
  exact hb

end GPFilament.Projections

end
