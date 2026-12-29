/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftData
import GPFilament.Linear.ProjectionsCoeffRate
import GPFilament.Linear.ProjectionsDifference
import GPFilament.Linear.ProjectionsMatrix
import all GPFilament.Linear.ProjectionsRegular
import GPFilament.Linear.Lift
import GPFilament.Analysis.Sobolev

/-! # Recovering the coefficient and its derivative from the symplectic Gram matrix -/

@[expose] public noncomputable section

open Set MeasureTheory Real
open scoped ContDiff Interval Matrix

namespace GPFilament.SymplecticDeriv

open Projections

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem skew_inverse_norm_le {N : Matrix (Fin 2) (Fin 2) ℝ} {D : ℝ} (hD : 0 < D)
    (hN : ∀ i j, N i j = -N j i) (hpos : D⁻¹ ≤ N 0 1) (a : ℝ²) :
    ‖a‖ ^ 2 ≤ D ^ 2 * ‖(WithLp.toLp 2 (N *ᵥ a.ofLp) : ℝ²)‖ ^ 2 := by
  rw [norm_sq_skew_mulVec hN]
  have h := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (inv_nonneg.mpr hD.le) hpos 2) (sq_nonneg ‖a‖)
  have he : D ^ 2 * (D⁻¹ ^ 2 * ‖a‖ ^ 2) = ‖a‖ ^ 2 := by
    rw [← mul_assoc,← mul_pow,mul_inv_cancel₀ hD.ne',one_pow,one_mul]
  exact he.ge.trans (mul_le_mul_of_nonneg_left h (sq_nonneg _))

set_option maxHeartbeats 650000 in
theorem coefficient_bounds {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {D : ℝ} (hD : 1 ≤ D)
    (hg : ∀ s, (∀ i j, B.liftGram t s i j = -B.liftGram t s j i) ∧
      D⁻¹ ≤ B.liftGram t s 0 1 ∧ ∀ i j, |deriv (fun u ↦ B.liftGram t u i j) s| ≤ D)
    {h : ℝ³ → ℂ} (hh : IsSobolevSmooth h) :
    let b := B.symplecticCoeff t h
    let p := B.symplecticMoment t h
    B.coeffSq b ≤ D ^ 2 * B.coeffSq p ∧
      B.coeffSq (fun s ↦ B.ε • deriv b s) ≤
        2 * D ^ 2 * B.coeffSq (fun s ↦ B.ε • deriv p s) +
          (16 * D ^ 4 * B.ε ^ 2) * B.coeffSq b := by
  intro b p
  let N := B.liftGram t
  let dN (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦ deriv (fun u ↦ N u i j) s
  have he := H.scales.2.2.2.1
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hD₀ := zero_lt_one.trans_le hD
  have hN (s : ℝ) : (N s).det ≠ 0 :=
    det_ne_zero_of_skew (hg s).1 ((inv_pos.mpr hD₀).trans_le (hg s).2.1).ne'
  have hb := (symplecticCoeff_regular H.toIsMovingTube ht hh hN).1
  have hp := symplecticMoment_smooth H.toIsMovingTube ht hh
  have hgS := (symplectic_pairing H.toIsMovingTube
    (constant_slab H.toIsMovingTube.positive.2.1 hh)).2.1
  have cut {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F (univ ×ˢ Icc 0 B.T)) :
      ContDiff ℝ ∞ (fun s ↦ F (s,t)) :=
    contDiffOn_univ.mp (hF.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun s _ ↦ ⟨mem_univ s,ht⟩))
  have hA (i j : Fin 2) : ContDiff ℝ ∞ (fun s ↦ N s i j) := cut (hgS i j)
  have hsolve (s : ℝ) : N s *ᵥ (b s).ofLp = (p s).ofLp := by
    unfold b FilamentData.symplecticCoeff
    rw [WithLp.ofLp_toLp,inverse_solve (hN s)]
  have hpoint (s : ℝ) : ‖b s‖ ^ 2 ≤ D ^ 2 * ‖p s‖ ^ 2 := by
    have H₀ := skew_inverse_norm_le hD₀ (hg s).1 (hg s).2.1 (b s)
    change ‖b s‖ ^ 2 ≤ D ^ 2 * ‖(WithLp.toLp 2 (N s *ᵥ (b s).ofLp) : ℝ²)‖ ^ 2 at H₀
    rwa [hsolve s,WithLp.toLp_ofLp] at H₀
  have hsub (x y : ℝ²) : ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans (by nlinarith only [sq_nonneg (‖x‖ - ‖y‖)])
  have hder (s : ℝ) :
      ‖B.ε • deriv b s‖ ^ 2 ≤ 2 * D ^ 2 * ‖B.ε • deriv p s‖ ^ 2 +
        (16 * D ^ 4 * B.ε ^ 2) * ‖b s‖ ^ 2 := by
    let v : ℝ² := WithLp.toLp 2 (dN s *ᵥ (b s).ofLp)
    have hdiff := coefficient_deriv_solve s
      (fun i j ↦ (hA i j).differentiable (by simp) s) (hb.differentiable (by simp) s)
      hsolve (hN s)
    have hd (i : Fin 2) : deriv (fun u ↦ (p u).ofLp i) s = deriv p s i :=
      ((EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
        (hp.differentiable (by simp) s).hasDerivAt).deriv
    simp_rw [hd] at hdiff
    have hEq : N s *ᵥ (deriv b s).ofLp = (deriv p s - v).ofLp := by
      rw [hdiff,inverse_solve (hN s)]
      rfl
    have hbd := skew_inverse_norm_le hD₀ (hg s).1 (hg s).2.1 (deriv b s)
    rw [hEq,WithLp.toLp_ofLp] at hbd
    have hvr : ‖v‖ ^ 2 ≤ 8 * D ^ 2 * ‖b s‖ ^ 2 :=
      matrix_apply_norm_sq hD₀.le (hg s).2.2 (b s)
    rw [norm_smul,norm_smul,Real.norm_of_nonneg he.le,mul_pow,mul_pow]
    calc
      _ ≤ B.ε ^ 2 * (D ^ 2 * ‖deriv p s - v‖ ^ 2) := mul_le_mul_of_nonneg_left hbd (sq_nonneg _)
      _ ≤ B.ε ^ 2 * (D ^ 2 * (2 * ‖deriv p s‖ ^ 2 + 2 * ‖v‖ ^ 2)) := by gcongr; exact hsub _ _
      _ ≤ B.ε ^ 2 * (D ^ 2 * (2 * ‖deriv p s‖ ^ 2 + 2 * (8 * D ^ 2 * ‖b s‖ ^ 2))) := by gcongr
      _ = _ := by ring
  have hi {f : ℝ → ℝ²} (hf : ContDiff ℝ ∞ f) :
      IntervalIntegrable (fun s ↦ ‖B.ε • deriv f s‖ ^ 2) volume 0 B.L :=
    ((hf.deriv' (n := ∞)).continuous.const_smul B.ε |>.norm.pow 2).intervalIntegrable _ _
  have hbI : IntervalIntegrable (fun s ↦ ‖b s‖ ^ 2) volume 0 B.L :=
    (hb.continuous.norm.pow 2).intervalIntegrable 0 B.L
  constructor
  · have hI : IntervalIntegrable (fun s ↦ ‖p s‖ ^ 2) volume 0 B.L :=
      (hp.continuous.norm.pow 2).intervalIntegrable _ _
    have h := intervalIntegral.integral_mono_on H.scales.1.le hbI (hI.const_mul (D ^ 2))
      (fun s _ ↦ hpoint s)
    rw [intervalIntegral.integral_const_mul] at h
    exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr he.le)).trans_eq (by unfold FilamentData.coeffSq; ring)
  · let f (s : ℝ) := ‖B.ε • deriv p s‖ ^ 2
    let x := 2 * D ^ 2
    let y := 16 * D ^ 4 * B.ε ^ 2
    have hI : IntervalIntegrable f volume 0 B.L := hi hp
    have h := intervalIntegral.integral_mono_on H.scales.1.le (hi hb)
      ((hI.const_mul x).add (hbI.const_mul y)) (fun s _ ↦ hder s)
    rw [intervalIntegral.integral_add (hI.const_mul x) (hbI.const_mul y),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at h
    exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr he.le)).trans_eq
      (by unfold FilamentData.coeffSq; dsimp only [x,y,f]; ring)

end GPFilament.SymplecticDeriv

end
