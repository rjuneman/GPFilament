/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftData
import GPFilament.Linear.ProjectionsIdentities
import GPFilament.Linear.ProjectionsGeometry
import GPFilament.Linear.ProjectionsPairing
import GPFilament.Linear.ProjectionsMatrix
import GPFilament.Linear.ProjectionsRegular
import GPFilament.Linear.LiftGram
import GPFilament.Linear.RegionalGeometry
import GPFilament.Linear.RegionalAdmissible

/-! # The bound for the difference between the two translation projections -/

@[expose] public noncomputable section

open Set Metric Function MeasureTheory Matrix
open scoped ContDiff Matrix

namespace GPFilament.Projections

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem norm_sq_skew_mulVec {N : Matrix (Fin 2) (Fin 2) ℝ}
    (hN : ∀ i j, N i j = -N j i) (a : ℝ²) :
    ‖(WithLp.toLp 2 (N *ᵥ a.ofLp) : ℝ²)‖ ^ 2 = (N 0 1) ^ 2 * ‖a‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  rw [show N 0 0 = 0 by linarith [hN 0 0],show N 1 1 = 0 by linarith [hN 1 1],hN 1 0]
  ring

theorem projection_difference_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ C ≥ 0, ∃ ε₀ > 0,
      ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ},
        IsLiftBackground w K P B μ t → B.d = d → B.ε ≤ ε₀ → B.ε ≤ 1 / 4 →
        B.ε ≤ Real.exp (-1) → B.ε ^ (3 / 4 : ℝ) ≤ 1 / 2 →
        ∀ {h : ℝ³ → ℂ}, IsSobolevSmooth h →
          let b := B.symplecticCoeff t h
          ContDiff ℝ ∞ b ∧ Periodic b B.L ∧
          ∀ {β : ℝ → ℝ²}, ContDiff ℝ ∞ β → Periodic β B.L →
            let u : ℝ³ → ℂ := fun x ↦ h x - B.lift t β x
            IsSobolevSmooth u ∧ B.farForm t u = B.farForm t h ∧
            B.coeffSq (fun s ↦ β s - b s) ≤ C * |Real.log B.ε| *
              (B.transverseEnergy t w u + B.farForm t h) := by
  obtain ⟨A,hA,hgram⟩ := lift_gram hw K P
  obtain ⟨δ,hδ,hmeasure⟩ := symplecticMoment_norm_bound hw K P
  refine ⟨min δ 1,lt_min hδ zero_lt_one,?_⟩
  intro d hd
  obtain ⟨e,he,hgram'⟩ := hgram d ⟨hd.1,hd.2.trans (min_le_right _ _)⟩
  obtain ⟨D,hD,f,hf,hmeasure'⟩ := hmeasure d ⟨hd.1,hd.2.trans (min_le_left _ _)⟩
  refine ⟨A ^ 2 * D,by positivity,min e f,lt_min he hf,?_⟩
  intro B μ t H hBd hε hε₄ hεL hmod h hh b
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hg := hgram' H hBd (hε.trans (min_le_left _ _))
  have hA₀ := zero_lt_one.trans_le hA
  have hN (s : ℝ) : (B.liftGram t s).det ≠ 0 :=
    det_ne_zero_of_skew (hg s).1 ((inv_pos.mpr hA₀).trans_le (hg s).2.1.1).ne'
  obtain ⟨hb,hbp⟩ := symplecticCoeff_regular H.toIsMovingTube ht hh hN
  refine ⟨hb,hbp,?_⟩
  intro β hβ hβp u
  have hu := Regional.sobolevSmooth_sub hh (lift_sobolev_slice H.toIsMovingTube ht hβ hβp)
  have hfar := farForm_sub_lift H hβp h
  refine ⟨hu,hfar,?_⟩
  have hp := symplecticMoment_smooth H.toIsMovingTube ht hu
  have hmoment := hmeasure' H hBd (hε.trans (min_le_right _ _)) hε₄ hεL hmod hu hp.continuous
  have hpoint (s : ℝ) : ‖β s - b s‖ ^ 2 ≤ A ^ 2 * ‖B.symplecticMoment t u s‖ ^ 2 := by
    have hsolve : B.liftGram t s *ᵥ (b s).ofLp = (B.symplecticMoment t h s).ofLp := by
      unfold b FilamentData.symplecticCoeff
      rw [WithLp.ofLp_toLp,inverse_solve (hN s)]
    have heq : B.liftGram t s *ᵥ (b s - β s).ofLp = (B.symplecticMoment t u s).ofLp := by
      rw [WithLp.ofLp_sub,Matrix.mulVec_sub,hsolve,symplecticMoment_sub_lift H hh.1 hβp]
    have hn := norm_sq_skew_mulVec (hg s).1 (b s - β s)
    rw [heq,WithLp.toLp_ofLp] at hn
    have hN' := pow_le_pow_left₀ (inv_nonneg.mpr hA₀.le) (hg s).2.1.1 2
    have hmul := mul_le_mul_of_nonneg_right hN' (sq_nonneg ‖b s - β s‖)
    rw [← hn] at hmul
    have hmul' := mul_le_mul_of_nonneg_left hmul (sq_nonneg A)
    rw [show A ^ 2 * (A⁻¹ ^ 2 * ‖b s - β s‖ ^ 2) = ‖b s - β s‖ ^ 2 by
      rw [← mul_assoc,← mul_pow,mul_inv_cancel₀ hA₀.ne',one_pow,one_mul]] at hmul'
    simpa only [norm_sub_rev] using hmul'
  have hcoef : B.coeffSq (fun s ↦ β s - b s) ≤ A ^ 2 * B.coeffSq (B.symplecticMoment t u) := by
    unfold FilamentData.coeffSq
    rw [mul_left_comm (A ^ 2),← intervalIntegral.integral_const_mul (A ^ 2)]
    have hi₀ : IntervalIntegrable (fun s ↦ ‖β s - b s‖ ^ 2) volume 0 B.L :=
      (((hβ.continuous.sub hb.continuous).norm.pow 2).intervalIntegrable 0 B.L)
    have hi₁ : IntervalIntegrable (fun s ↦ A ^ 2 * ‖B.symplecticMoment t u s‖ ^ 2) volume 0 B.L :=
      ((hp.continuous.norm.pow 2 |>.const_mul (A ^ 2)).intervalIntegrable 0 B.L)
    exact mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_on H.scales.1.le hi₀ hi₁ (fun s _ ↦ hpoint s))
      (inv_nonneg.mpr H.scales.2.2.2.1.le)
  rw [← hfar]
  calc
    _ ≤ A ^ 2 * B.coeffSq (B.symplecticMoment t u) := hcoef
    _ ≤ A ^ 2 * (D * |Real.log B.ε| * (B.transverseEnergy t w u + B.farForm t u)) :=
      mul_le_mul_of_nonneg_left hmoment (sq_nonneg A)
    _ = _ := by ring

end GPFilament.Projections

end
