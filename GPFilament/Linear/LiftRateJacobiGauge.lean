/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftGramJets
import GPFilament.Linear.LiftGramArea
import GPFilament.Linear.LiftBackgroundTubeJets
import GPFilament.Linear.TerminalTubeTimeOps
import GPFilament.Linear.RegionalGeometry
import GPFilament.Linear.LiftTube

/-! # The gauge bound needed for the differentiated residual -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.LiftRate

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem tube_gauge_le {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (hd : B.d ≤ 1) (he₁ : B.ε ≤ 1) (hlog : 1 ≤ |Real.log B.ε|)
    (hsmall : K*B.ε*|Real.log B.ε| ≤ 1) (s : ℝ) {y : ℝ²} (hy : y ∈ ball 0 B.R) :
    |B.θ (B.point t s y) t| ≤ (5+64*K)/B.ε^2 := by
  let S := Icc 0 B.T
  let f (z : ℝ²) := derivWithin (B.Θ s z) S t
  let R' := 8*B.d/B.ε
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have hK := zero_lt_one.trans_le (gram_background_K H)
  have he := H.scales.2.2.2.1
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hT := H.toIsMovingTube.positive.2.1
  have hR := LiftGeometry.radius_pos H.toIsMovingTube
  have hy₀ := (mem_ball_zero_iff.mp hy).le
  have hR' : B.R < R' := by
    have h : R' = 2*B.R := by dsimp only [R']; rw [LiftGeometry.radius_eq]
    linarith only [h,hR]
  have hS := LiftBackground.tube_time_jet_smooth hT isOpen_ball H.tubeSmooth.1
  have hF : ContDiffOn ℝ ∞ f (ball 0 R') := hS.comp
    (((contDiff_const.prodMk contDiff_id).prodMk contDiff_const).contDiffOn)
    (fun z hz ↦ ⟨⟨mem_univ _,hz⟩,ht⟩)
  have hDiff (z : ℝ²) (hz : z ∈ ball 0 B.R) : DifferentiableAt ℝ f z :=
    ((hF z (ball_subset_ball hR'.le hz)).contDiffAt
      (isOpen_ball.mem_nhds (ball_subset_ball hR'.le hz))).differentiableAt (by simp)
  have hN (z : ℝ²) (hz : z ∈ ball 0 B.R) : ‖fderiv ℝ f z‖ ≤ 1+16*K := by
    have hZ := TerminalTube.time_spatial_jet (f := fun p z ↦ B.Θ p.1 z p.2)
      (s := s) hT ht isOpen_ball (LiftBackground.tube_reorder H.tubeSmooth.1)
      (ball_subset_ball hR'.le hz) 1 0
    have hnorm : ‖tubeJet B.T B.Θ 1 0 1 s z t‖ = ‖fderiv ℝ f z‖ := by
      unfold tubeJet
      rw [iteratedDerivWithin_one,hZ,iteratedDeriv_zero,norm_iteratedFDeriv_one]
      rfl
    rw [← hnorm]
    by_cases hcore : ‖z‖ ≤ 2*B.r₁
    · have hJ := H.coreJets 1 0 1 (by decide) (by decide) s z (mem_closedBall_zero_iff.mpr hcore)
      norm_num only [one_ne_zero,ite_false,ite_true,le_refl] at hJ
      exact ((le_max_right _ _).trans (hJ.trans hsmall)).trans (by linarith)
    · have hJ₁ : B.r₁ ≤ ‖z‖ := by linarith only [hcore,H.scales.2.2.2.2.2.1]
      exact (gram_phase_jet H hd (k := 0) (q := 1) (by decide) (by decide) s hJ₁
        (mem_ball_zero_iff.mp hz).le).trans
          ((div_le_self (by positivity) (H.scales.2.2.2.2.2.1.trans hJ₁)).trans (by linarith))
  have hyB := (convex_ball (0:ℝ²) B.R).norm_image_sub_le_of_norm_fderiv_le hDiff hN
    (mem_ball_self hR) hy
  rw [Real.norm_eq_abs,sub_zero] at hyB
  have haxis : B.dist t (B.point t s 0) = 0 := by
    rw [Regional.dist_point Hs s _,norm_zero]
    rw [Regional.radius,LiftGeometry.radius_eq]
    rw [norm_zero]
    linarith only [hR]
  have hzero : B.c * |f 0| ≤ 1 := by
    have h := H.gauge (B.point t s 0) (by rw [haxis]; linarith only [H.scales.2.2.2.2.2.1])
    rw [(H.material t ht s 0 (mem_ball_self hR)).2] at h
    exact h.trans (Real.rpow_le_one he.le he₁ (by norm_num))
  have hc : B.ε^2 ≤ B.c := by
    unfold FilamentData.c
    exact le_mul_of_one_le_right (sq_nonneg _) hlog
  have hbase := (mul_le_mul_of_nonneg_right hc (abs_nonneg (f 0))).trans hzero
  have hεr := (gram_scaled_radius H hd hy₀).1
  have hEy : B.ε^2*‖y‖ ≤ 4 := by
    have h := mul_le_mul he₁ hεr (mul_nonneg he.le (norm_nonneg y)) zero_le_one
    nlinarith only [h]
  have hA : |f y| ≤ (1+16*K)*‖y‖+|f 0| := by
    have h := (abs_add_le (f y-f 0) (f 0)).trans (add_le_add hyB (le_refl |f 0|))
    rwa [sub_add_cancel] at h
  rw [(H.material t ht s y hy).2]
  change |f y| ≤ _
  apply (le_div_iff₀ (sq_pos_of_pos he)).mpr
  have h₀ := mul_le_mul_of_nonneg_right hA (sq_nonneg B.ε)
  have h₁ := mul_le_mul_of_nonneg_left hEy (show 0 ≤ 1+16*K by positivity)
  nlinarith only [hbase,h₀,h₁]

end GPFilament.LiftRate

end
