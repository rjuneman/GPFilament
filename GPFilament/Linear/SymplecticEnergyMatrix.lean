/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.SymplecticEnergyEquation
import GPFilament.Linear.LiftGram
import GPFilament.Linear.ProjectionsMatrix
public import GPFilament.Curve.Coefficients
import GPFilament.Phase.ParametricIntegral

/-! # The adjoint coefficient of the symplectic Gram matrix -/

@[expose] public noncomputable section

open Set Function MeasureTheory
open scoped ContDiff InnerProductSpace Interval Matrix

namespace GPFilament.SymplecticEnergy

open NormalKernel Projections
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem rot_inner (a b : ℝ²) : ⟪rotR a,rotR b⟫_ℝ = ⟪a,b⟫_ℝ := by
  simp only [rotR_apply,PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  ring

theorem norm_rot (a : ℝ²) : ‖rotR a‖ = ‖a‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simpa only [real_inner_self_eq_norm_sq] using rot_inner a a

theorem gram_mulVec {N : Matrix (Fin 2) (Fin 2) ℝ}
    (hN : ∀ i j, N i j = -N j i) (a : ℝ²) :
    (WithLp.toLp 2 (N *ᵥ a.ofLp) : ℝ²) = -(N 0 1) • rotR a := by
  rw [rotR_apply]
  have h₀ : N 0 0 = 0 := by linarith [hN 0 0]
  have h₁ : N 1 1 = 0 := by linarith [hN 1 1]
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,h₀,h₁,hN 1 0]

theorem symplecticCoeff_scalar {B : FilamentData} {t s : ℝ} {h : ℝ³ → ℂ}
    (hN : ∀ i j, B.liftGram t s i j = -B.liftGram t s j i)
    (hg : B.liftGram t s 0 1 ≠ 0) :
    B.symplecticCoeff t h s = (B.liftGram t s 0 1)⁻¹ • rotR (B.symplecticMoment t h s) := by
  have he := gram_mulVec hN (B.symplecticCoeff t h s)
  have he' : (WithLp.toLp 2 ((B.liftGram t s) *ᵥ (B.symplecticCoeff t h s).ofLp) : ℝ²) =
      B.symplecticMoment t h s := by
    unfold FilamentData.symplecticCoeff
    rw [WithLp.ofLp_toLp,inverse_solve (det_ne_zero_of_skew hN hg),WithLp.toLp_ofLp]
  rw [he'] at he
  rw [he, map_smul, rotR_sq]
  simp only [neg_smul,smul_neg,neg_neg,smul_smul,inv_mul_cancel₀ hg,one_smul]

theorem coeffSq_mono {B : FilamentData} (hε : 0 ≤ B.ε) (hL : 0 ≤ B.L)
    {f : ℝ → ℝ²} {g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ s, ‖f s‖^2 ≤ g s) :
    B.coeffSq f ≤ B.ε⁻¹ * ∫ s in (0:ℝ)..B.L, g s :=
  mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hL
    (hf.norm.pow 2 |>.intervalIntegrable _ _) (hg.intervalIntegrable _ _) (fun s _ ↦ h s))
    (inv_nonneg.mpr hε)

theorem adjoint_coeff_bounds {B : FilamentData} (hε : 0 < B.ε) (hL : 0 ≤ B.L)
    {D : ℝ} (hD : 1 ≤ D) {g : ℝ → ℝ} {b : ℝ → ℝ²}
    (hg : ContDiff ℝ ∞ g) (hb : ContDiff ℝ ∞ b)
    (hgl : ∀ s, D⁻¹ ≤ g s) (hgd : ∀ s, |deriv g s| ≤ D) :
    let a (s : ℝ) := (-(g s)⁻¹) • rotR (b s)
    ContDiff ℝ ∞ a ∧ B.coeffSq a ≤ D^2 * B.coeffSq b ∧
      B.coeffSq (fun s ↦ B.ε • deriv a s) ≤
        2*D^2*B.coeffSq (fun s ↦ B.ε • deriv b s) + 2*D^6*B.ε^2*B.coeffSq b := by
  intro a
  have hDp : 0 < D := zero_lt_one.trans_le hD
  have hgp (s : ℝ) : 0 < g s := (inv_pos.mpr hDp).trans_le (hgl s)
  have hinv (s : ℝ) : (g s)⁻¹ ≤ D := by
    simpa only [inv_inv] using (inv_le_inv₀ (hgp s) (inv_pos.mpr hDp)).mpr (hgl s)
  have hr : ContDiff ℝ ∞ (fun s ↦ -(g s)⁻¹) := (hg.inv (fun s ↦ (hgp s).ne')).neg
  have ha : ContDiff ℝ ∞ a := hr.smul (rotR.contDiff.comp hb)
  have hder (s : ℝ) :
      deriv a s = (deriv g s / (g s)^2) • rotR (b s) + (-(g s)⁻¹) • rotR (deriv b s) := by
    have hr' := (((hg.differentiable (by simp) s).hasDerivAt.inv (hgp s).ne').neg)
    have hbr := rotR.hasFDerivAt.comp_hasDerivAt s (hb.differentiable (by simp) s).hasDerivAt
    have he := (hr'.smul hbr).deriv
    change deriv (fun s ↦ (-(g s)⁻¹) • rotR (b s)) s = _ at he
    simpa only [neg_div,neg_neg,add_comm,comp_apply,Pi.neg_apply,Pi.inv_apply] using he
  have hpoint (s : ℝ) : ‖a s‖^2 ≤ D^2*‖b s‖^2 := by
    change ‖(-(g s)⁻¹) • rotR (b s)‖^2 ≤ _
    rw [norm_smul,norm_neg,Real.norm_of_nonneg (inv_nonneg.mpr (hgp s).le),norm_rot,mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (inv_nonneg.mpr (hgp s).le) (hinv s) 2) (sq_nonneg _)
  have hpoint'  (s : ℝ) : ‖B.ε • deriv a s‖^2 ≤
      2*D^2*‖B.ε • deriv b s‖^2 + 2*D^6*B.ε^2*‖b s‖^2 := by
    have hc : |deriv g s / (g s)^2| ≤ D^3 := by
      rw [abs_div,abs_of_nonneg (sq_nonneg (g s)),div_eq_mul_inv,← inv_pow,pow_succ D 2]
      exact mul_le_mul (hgd s) (pow_le_pow_left₀ (inv_nonneg.mpr (hgp s).le) (hinv s) 2)
        (pow_nonneg (inv_nonneg.mpr (hgp s).le) _) hDp.le |>.trans_eq (mul_comm _ _)
    rw [hder,smul_add]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
    have h₁ : ‖B.ε • (deriv g s / (g s)^2) • rotR (b s)‖ ≤ B.ε*(D^3*‖b s‖) := by
      rw [norm_smul,norm_smul,norm_rot,Real.norm_of_nonneg hε.le,Real.norm_eq_abs]
      gcongr
    have h₂ : ‖B.ε • (-(g s)⁻¹) • rotR (deriv b s)‖ ≤ D*‖B.ε • deriv b s‖ := by
      rw [norm_smul,norm_smul,norm_smul,norm_neg,norm_rot,Real.norm_of_nonneg (inv_nonneg.mpr (hgp s).le)]
      rw [mul_left_comm D]
      gcongr
      exact hinv s
    refine (pow_le_pow_left₀ (by positivity) (add_le_add h₁ h₂) 2).trans ?_
    nlinarith only [sq_nonneg (B.ε*(D^3*‖b s‖) - D*‖B.ε • deriv b s‖)]
  have hBd : Continuous (fun s ↦ B.ε • deriv b s) := by
    change Continuous (B.ε • deriv b)
    exact (hb.deriv' (n := ∞)).continuous.const_smul B.ε
  have hAd : Continuous (fun s ↦ B.ε • deriv a s) := by
    change Continuous (B.ε • deriv a)
    exact (ha.deriv' (n := ∞)).continuous.const_smul B.ε
  refine ⟨ha,?_,?_⟩
  · have H := coeffSq_mono hε.le hL ha.continuous ((hb.continuous.norm.pow 2).const_mul _) hpoint
    rw [intervalIntegral.integral_const_mul] at H
    exact H.trans_eq (by simp only [FilamentData.coeffSq,Pi.pow_apply]; ring)
  · have H := coeffSq_mono hε.le hL hAd
      (((hBd.norm.pow 2).const_mul _).add ((hb.continuous.norm.pow 2).const_mul _)) hpoint'
    have hI : IntervalIntegrable (fun s ↦ ‖B.ε • deriv b s‖^2) volume 0 B.L :=
      (hBd.norm.pow 2).intervalIntegrable _ _
    have hI' : IntervalIntegrable (fun s ↦ ‖b s‖^2) volume 0 B.L :=
      (hb.continuous.norm.pow 2).intervalIntegrable _ _
    simp only [Pi.add_apply,Pi.pow_apply] at H
    rw [intervalIntegral.integral_add (hI.const_mul _) (hI'.const_mul _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at H
    exact H.trans_eq (by simp only [FilamentData.coeffSq]; ring)

end GPFilament.SymplecticEnergy

end
