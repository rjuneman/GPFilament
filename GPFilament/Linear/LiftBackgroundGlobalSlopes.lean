/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftBackgroundDrift
public import GPFilament.Linear.LiftBackgroundLogModulus
import GLSolvability.Proof.Profile.Estimates
import GPFilament.Linear.PhaseFormJets

/-! # Phase and modulus slope bounds on the full nonvanishing region -/

@[expose] public noncomputable section

open Set Metric Function
open scoped InnerProductSpace ContDiff

namespace GPFilament.LiftBackground

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e" => fun i : Fin 3 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ³)

theorem modulusSlope_log {B : FilamentData} {t : ℝ} {x : ℝ³} (ht : t ∈ Icc 0 B.T)
    (hT : 0 < B.T) (hV : ContDiffOn ℝ ∞ (uncurry B.V) (univ ×ˢ Icc 0 B.T)) (hx : B.V x t ≠ 0)
    (u : ℝ³) :
    modulusSlope (B.V · t) x u = fderiv ℝ (logModulus B · t) x u := by
  have H := log_norm_fderivWithin ((uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)) (x,t)
    ⟨mem_univ _,ht⟩) ((hV (x,t) ⟨mem_univ _,ht⟩).differentiableWithinAt (by simp)) hx (u,0)
  change fderivWithin ℝ (uncurry (logModulus B)) (Set.prod univ (Icc 0 B.T)) (x,t) (u,0) =
    (fderivWithin ℝ (uncurry B.V) (Set.prod univ (Icc 0 B.T)) (x,t) (u,0) / B.V x t).re at H
  rw [space_fderivWithin ht (logModulus_smooth_at ht hV hx),
    space_fderivWithin ht (hV (x,t) ⟨mem_univ _,ht⟩),PhaseForm.real_div] at H
  exact H.symm

private theorem tube_modulus_bound {w : ℝ → ℝ} {K : ℝ} {P : ℕ} {B : FilamentData}
    {μ : ℝ → ℝ² → ℝ → ℂ} {t s C : ℝ} {y : ℝ²}
    (hw : IsVortexProfile w) (h : IsTubeBackground w K P B μ t) (hC : 0 ≤ C)
    (he₁ : B.ε ≤ 1) (hr : B.r₁ ≤ ‖y‖)
    (hT : |modulusSlope (B.V · t) (B.point t s y) (B.tangent t s)| ≤ C * B.ε)
    (hN : ∀ u : ℝ², |modulusSlope (B.V · t) (B.point t s y) (B.normalVector t u s) -
      logDeriv w ‖y‖ * (⟪y,u⟫_ℝ / ‖y‖)| ≤ C * B.ε * ‖u‖)
    (v : ℝ³) :
    |modulusSlope (B.V · t) (B.point t s y) v| ≤ (3*C+2)*‖v‖ := by
  let T := B.tangent t s
  let D := modulusSlopeMap (B.V · t) (B.point t s y)
  let a := ⟪v,T⟫_ℝ
  let u : ℝ² := !₂[⟪v,B.e₁ s t⟫_ℝ,⟪v,B.e₂ s t⟫_ℝ]
  have hr₁ := h.scales.2.1.trans hr
  have hr₀ := zero_lt_one.trans_le hr₁
  obtain ⟨hv,ha,hu⟩ := frame_split (s := s) h.toIsMovingTube h.scales.2.2.2 v
  change v = a • T + B.normalVector t u s at hv
  change |a| ≤ ‖v‖ at ha
  change ‖u‖ ≤ 2*‖v‖ at hu
  rw [← modulusSlopeMap_eq]
  change |D v| ≤ _
  nth_rw 1 [hv]
  rw [map_add,map_smul,smul_eq_mul,show D T = _ from modulusSlopeMap_eq ..,
    show D (B.normalVector t u s) = _ from modulusSlopeMap_eq ..]
  have hLeading : |logDeriv w ‖y‖ * (⟪y,u⟫_ℝ / ‖y‖)| ≤ ‖u‖ := by
    have H : logDeriv w ‖y‖ ≤ 1 := (hw.toGL.logDeriv_lt_inv hr₀).le.trans
      (by rw [one_div]; exact (inv_le_one₀ hr₀).mpr hr₁)
    rw [abs_mul,abs_of_pos (show 0 < logDeriv w ‖y‖ from hw.toGL.logDeriv_pos hr₀),abs_div,abs_of_pos hr₀]
    exact (mul_le_mul H ((div_le_iff₀ hr₀).mpr
      ((abs_real_inner_le_norm _ _).trans_eq (mul_comm _ _))) (by positivity) zero_le_one).trans_eq
      (one_mul _)
  have hN' := (abs_add_le ..).trans (add_le_add (hN u) hLeading)
  rw [sub_add_cancel] at hN'
  calc
    _ ≤ |a| * |modulusSlope (B.V · t) (B.point t s y) T| +
        |modulusSlope (B.V · t) (B.point t s y) (B.normalVector t u s)| := by
      rw [← abs_mul]
      exact abs_add_le _ _
    _ ≤ ‖v‖ * C + (C * (2*‖v‖) + 2*‖v‖) := add_le_add
      (mul_le_mul ha (hT.trans (mul_le_of_le_one_right hC he₁)) (abs_nonneg _) (norm_nonneg _))
      (hN'.trans (add_le_add (mul_le_mul (mul_le_of_le_one_right hC he₁) hu (norm_nonneg _) hC) hu))
    _ = _ := by ring

theorem global_slopes {w : ℝ → ℝ} (hw : IsVortexProfile w) {K d : ℝ} (hK : 0 ≤ K) (hd : 0 < d) (P : ℕ) :
    ∃ C ≥ 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ},
      B.d = d → IsTubeBackground w K P B μ t → IsOuterBackground K B t →
      IsGaugeBackground K B t → B.ε ≤ 1 → 1 ≤ |Real.log B.ε| →
      ∀ x : ℝ³, B.r₁ ≤ B.dist t x → ∀ u : ℝ³,
        |phaseSlope (B.V · t) x u| ≤ C * ((B.dist t x)⁻¹ + B.ε*|Real.log B.ε|) * ‖u‖ ∧
        |phaseDrift B.c (B.V · t) (B.Y · t) x u| ≤ C * ((B.dist t x)⁻¹ + B.ε*|Real.log B.ε|) * ‖u‖ ∧
        |modulusSlope (B.V · t) x u| ≤ C*‖u‖ := by
  obtain ⟨A,hA,hAB⟩ := tube_slope_bounds hw hK hd P
  let C := 6*A+4+3*K
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro B μ t hBd h hOut hg he₁ hLog x hr u
  have he := h.positive.2.2.1
  have ht := h.scales.2.2.2
  have hr₀ := zero_lt_one.trans_le (h.scales.2.1.trans hr)
  let r := B.dist t x
  let eL := B.ε*|Real.log B.ε|
  have hPos : 0 ≤ eL := by unfold eL; positivity
  have hS : |phaseSlope (B.V · t) x u| ≤ ((2*r⁻¹)+(3*A+K)*eL)*‖u‖ ∧
      |modulusSlope (B.V · t) x u| ≤ (3*A+2)*‖u‖ := by
    by_cases hTube : r < 8 * B.d / B.ε
    · obtain ⟨s,y,hx,hy⟩ := point_of_distance h.toIsMovingTube ht hTube
      have hy₀ : B.r₁ ≤ ‖y‖ := hr.trans_eq hy.symm
      have H := hAB hBd h he₁ hLog s y hy₀ (hy.trans_lt hTube)
      refine ⟨?_,?_⟩
      · rw [hx]
        refine (tube_phase_bound h hLog hA hy₀ H.2.1 (fun z ↦ (H.2.2 z).2) u).trans
          (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        rw [hy]
        dsimp only [eL,r]
        nlinarith only [mul_nonneg hK hPos]
      · rw [hx]
        exact tube_modulus_bound hw h hA he₁ hy₀ H.1 (fun z ↦ (H.2.2 z).1) u
    · have hOut' : 23/4*B.d/B.ε ≤ B.dist t x :=
        (div_le_div_of_nonneg_right (by linarith [h.positive.2.2.2]) he.le).trans (le_of_not_gt hTube)
      have HP := hOut.slope x hOut' u 0 (by decide) 0 (by decide)
      simp only [norm_iteratedFDeriv_zero,iteratedDerivWithin_zero,Nat.zero_add,Real.norm_eq_abs] at HP
      obtain ⟨hnz,H⟩ := hOut.modulus x hOut'
      have HH := H 1 (by decide) 0 (by decide)
      have hR : ‖fderiv ℝ (logModulus B · t) x‖ ≤ B.ε ^ (1+1 : ℝ) := by
        change ‖fderiv ℝ (fun x ↦ Real.log ‖B.V x t‖) x‖ ≤ _
        simpa only [norm_iteratedFDeriv_one,iteratedDerivWithin_zero,Nat.cast_one,ite_true,
          show (15/8:ℕ) = 1 by decide] using HH
      constructor
      · refine HP.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        have hSmall := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right he.le hLog) hK
        unfold eL at *
        nlinarith only [hSmall,inv_nonneg.mpr hr₀.le,mul_nonneg hA hPos]
      · rw [modulusSlope_log ht h.positive.2.1 h.fieldSmooth hnz u,← Real.norm_eq_abs]
        refine ((fderiv ℝ (logModulus B · t) x).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hR.trans ((Real.rpow_le_one he.le he₁ (by norm_num)).trans
            (by linarith only [hA]))) (norm_nonneg _))
  have hD : |phaseDrift B.c (B.V · t) (B.Y · t) x u| ≤
      (4*r⁻¹+(6*A+3*K)*eL)*‖u‖ := by
    rw [phaseDrift]
    have H₁ := mul_le_mul_of_nonneg_left hS.1 (by norm_num : (0:ℝ) ≤ 2)
    rw [← abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),← abs_mul] at H₁
    have H₂ := c_velocity_le hg he x u
    rw [← abs_of_nonneg (by unfold FilamentData.c; positivity : 0 ≤ B.c),← abs_mul] at H₂
    exact ((abs_sub _ _).trans (add_le_add H₁ H₂)).trans_eq (by dsimp only [eL]; ring)
  have hC₁ : 4 ≤ C := by unfold C; linarith only [hA,hK]
  have hC₂ : 6*A+3*K ≤ C := by unfold C; linarith
  have hN : 0 ≤ r⁻¹ := inv_nonneg.mpr hr₀.le
  have hB : 0 ≤ ‖u‖ := norm_nonneg _
  refine ⟨hS.1.trans (mul_le_mul_of_nonneg_right ?_ hB),hD.trans
    (mul_le_mul_of_nonneg_right ?_ hB),hS.2.trans (mul_le_mul_of_nonneg_right
      (by unfold C; linarith only [hA,hK]) hB)⟩
  · rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) hN)
      (mul_le_mul_of_nonneg_right (by linarith only [hC₂,hA,hK]) hPos)
  · rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hC₁ hN) (mul_le_mul_of_nonneg_right hC₂ hPos)

end GPFilament.LiftBackground
