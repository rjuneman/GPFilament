/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftData
import GPFilament.Linear.ProjectionsRegular
import GPFilament.Linear.ProjectionsMatrix
import GPFilament.Linear.ProjectionsSmooth
import GPFilament.Linear.ProjectionsAuxiliary
import GPFilament.Linear.LiftEnergyTangentBounds
import GPFilament.Linear.RegionalLongitudinal
import GPFilament.Linear.RegionalTubeEnergy
import GPFilament.Linear.RegionalGeometry

/-! # The derivative bound for the auxiliary coefficient -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Real Function Matrix
open scoped ContDiff Matrix

namespace GPFilament.Projections

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem matrix_apply_norm_sq {M : Matrix (Fin 2) (Fin 2) ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hM : ∀ i j, |M i j| ≤ D) (x : ℝ²) :
    ‖(WithLp.toLp 2 (M *ᵥ x.ofLp) : ℝ²)‖ ^ 2 ≤ 8 * D ^ 2 * ‖x‖ ^ 2 := by
  have hh (i : Fin 2) : |(M *ᵥ x.ofLp) i| ≤ 2 * D * ‖x‖ := by
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul]
    exact (add_le_add
      (mul_le_mul (hM i 0) (EuclideanSpace.abs_apply_le_norm x 0) (abs_nonneg _) hD)
      (mul_le_mul (hM i 1) (EuclideanSpace.abs_apply_le_norm x 1) (abs_nonneg _) hD)).trans_eq (by ring)
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  have h₀ := pow_le_pow_left₀ (abs_nonneg _) (hh 0) 2
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) (hh 1) 2
  rw [sq_abs] at h₀ h₁
  exact (add_le_add h₀ h₁).trans_eq (by ring)

theorem coefficient_deriv_solve {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {β : ℝ → ℝ²} {m : ℝ → Fin 2 → ℝ} (s : ℝ)
    (hA : ∀ i j, DifferentiableAt ℝ (fun u ↦ A u i j) s)
    (hβ : DifferentiableAt ℝ β s)
    (h : ∀ u, A u *ᵥ (β u).ofLp = m u) (hD : (A s).det ≠ 0) :
    (deriv β s).ofLp = (A s)⁻¹ *ᵥ (fun i ↦ deriv (fun u ↦ m u i) s -
      (((fun i j ↦ deriv (fun u ↦ A u i j) s) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (β s).ofLp) i) := by
  let dA : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦ deriv (fun u ↦ A u i j) s
  let v := (deriv β s).ofLp
  have hd (j : Fin 2) : HasDerivAt (fun u ↦ β u j) (v j) s :=
    (EuclideanSpace.proj j : ℝ² →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s hβ.hasDerivAt
  have hdm (i : Fin 2) : deriv (fun u ↦ m u i) s = (A s *ᵥ v) i + (dA *ᵥ (β s).ofLp) i := by
    have hh : deriv (fun u ↦ A u i 0 * β u 0 + A u i 1 * β u 1) s =
        deriv (fun u ↦ A u i 0) s * β s 0 + A s i 0 * v 0 +
          (deriv (fun u ↦ A u i 1) s * β s 1 + A s i 1 * v 1) :=
      (((hA i 0).hasDerivAt.mul (hd 0)).add ((hA i 1).hasDerivAt.mul (hd 1))).deriv
    have he : (fun u ↦ m u i) = fun u ↦ A u i 0 * β u 0 + A u i 1 * β u 1 := by
      funext u
      rw [← h u]
      simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    rw [he,hh]
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,dA]
    ring
  have hv : (fun i ↦ deriv (fun u ↦ m u i) s - (dA *ᵥ (β s).ofLp) i) = A s *ᵥ v := by
    funext i
    exact (congrArg (fun q : ℝ ↦ q - (dA *ᵥ (β s).ofLp) i) (hdm i)).trans
      (add_sub_cancel_right _ _)
  change v = (A s)⁻¹ *ᵥ (fun i ↦ deriv (fun u ↦ m u i) s - (dA *ᵥ (β s).ofLp) i)
  rw [hv,Matrix.mulVec_mulVec,(A s).nonsing_inv_mul (isUnit_iff_ne_zero.mpr hD),Matrix.one_mulVec]

theorem coreCoeff_rate_from_measurements {w K P B μ t} (hw : IsVortexProfile w)
    (H : IsLiftBackground w K P B μ t) (hmod : B.ε ^ (3 / 4 : ℝ) ≤ 1 / 2)
    {χ : ℝ → ℝ} (hc : Continuous χ) (hp : ∀ r, 0 ≤ χ r) {h : ℝ³ → ℂ}
    (hh : ContDiff ℝ ∞ h) {D A : ℝ} (hD : 0 ≤ D) (hA : 0 ≤ A)
    (hInv : ∀ s, (B.coreGram t w χ s).det ≠ 0 ∧ ∀ i j,
      |(B.coreGram t w χ s)⁻¹ i j| ≤ D ∧ |deriv (fun u ↦ B.coreGram t w χ u i j) s| ≤ D)
    (hRate : ∀ i, B.ε⁻¹ * (∫ s in (0 : ℝ)..B.L, (B.ε *
        deriv (fun u ↦ B.coreMoment t w χ h i u) s) ^ 2) ≤
          A * (B.longForm t h + B.ε ^ 2 * B.transverseEnergy t w h)) :
    let β := B.coreCoeff t w χ h
    B.coeffSq (fun s ↦ B.ε • deriv β s) ≤ (32 * D ^ 2 * A + 128 * D ^ 4) *
      (B.longForm t h + B.ε ^ 2 * (B.coeffSq β + B.transverseEnergy t w h)) := by
  intro β
  let N := B.coreGram t w χ
  let m (s : ℝ) (i : Fin 2) := B.coreMoment t w χ h i s
  let dm (s : ℝ) : ℝ² := WithLp.toLp 2 (fun i ↦ deriv (fun u ↦ m u i) s)
  have ht := H.scales.2.2.2.2.2.2.2.2
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have hε := H.scales.2.2.2.1
  have hLL := H.scales.1.le
  have hβ := (coreCoeff_regular hw H hmod hc hp hh (fun s ↦ (hInv s).1)).1
  have hN (i j : Fin 2) : ContDiff ℝ ∞ (fun s ↦ N s i j) :=
    coreMoment_smooth Hs hw hmod hc hp
      (GPFilament.LiftSize.lift_contDiff_slice H.toIsMovingTube ht contDiff_const (fun _ ↦ rfl)) i
  have hm (i : Fin 2) : ContDiff ℝ ∞ (fun s ↦ m s i) := coreMoment_smooth Hs hw hmod hc hp hh i
  have hmc (i : Fin 2) : Continuous (fun s ↦ deriv (fun u ↦ m u i) s) :=
    ((hm i).of_le (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).deriv'.continuous
  have hsolve (s : ℝ) : N s *ᵥ (β s).ofLp = m s := by
    unfold β FilamentData.coreCoeff N m
    rw [WithLp.ofLp_toLp,inverse_solve (hInv s).1]
  have hpoint (s : ℝ) : ‖B.ε • deriv β s‖ ^ 2 ≤
      16 * D ^ 2 * ((B.ε * deriv (fun u ↦ m u 0) s) ^ 2 + (B.ε * deriv (fun u ↦ m u 1) s) ^ 2) +
        128 * D ^ 4 * (B.ε ^ 2 * ‖β s‖ ^ 2) := by
    let dN : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦ deriv (fun u ↦ N u i j) s
    let d := (WithLp.toLp 2 (dN *ᵥ (β s).ofLp) : ℝ²)
    have hder := coefficient_deriv_solve s
      (fun i j ↦ (hN i j).differentiable (by simp) s) (hβ.differentiable (by simp) s) hsolve (hInv s).1
    have heq : deriv β s = WithLp.toLp 2 ((N s)⁻¹ *ᵥ (dm s - d).ofLp) := by
      rw [WithLp.ofLp_sub]
      exact congrArg (WithLp.toLp 2) hder
    have hinv := matrix_apply_norm_sq hD (fun i j ↦ ((hInv s).2 i j).1) (dm s - d)
    have hd := matrix_apply_norm_sq hD (fun i j ↦ ((hInv s).2 i j).2) (β s)
    have hsub : ‖dm s - d‖ ^ 2 ≤ 2 * (‖dm s‖ ^ 2 + ‖d‖ ^ 2) :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
        (by nlinarith only [sq_nonneg (‖dm s‖ - ‖d‖)])
    rw [norm_smul,Real.norm_of_nonneg hε.le,mul_pow,heq]
    have hdm : B.ε ^ 2 * ‖dm s‖ ^ 2 =
        (B.ε * deriv (fun u ↦ m u 0) s) ^ 2 + (B.ε * deriv (fun u ↦ m u 1) s) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
      simp only [dm]
      ring
    rw [← hdm]
    change _ ≤ _
    have h := mul_le_mul_of_nonneg_left (hinv.trans
      (mul_le_mul_of_nonneg_left (hsub.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hd) two_pos.le))
        (by positivity))) (sq_nonneg B.ε)
    exact h.trans_eq (by ring)
  have hI (i : Fin 2) : IntervalIntegrable (fun s ↦ (B.ε * deriv (fun u ↦ m u i) s) ^ 2) volume 0 B.L :=
    (((hmc i).const_mul B.ε).pow 2).intervalIntegrable _ _
  have hIβ : IntervalIntegrable (fun s ↦ B.ε ^ 2 * ‖β s‖ ^ 2) volume 0 B.L :=
    ((hβ.continuous.norm.pow 2).const_mul _).intervalIntegrable _ _
  have hIder : IntervalIntegrable (fun s ↦ ‖B.ε • deriv β s‖ ^ 2) volume 0 B.L :=
    (((hβ.of_le (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).deriv'.continuous.const_smul B.ε).norm.pow 2).intervalIntegrable _ _
  have htime : (∫ s in (0 : ℝ)..B.L, ‖B.ε • deriv β s‖ ^ 2) ≤
      ∫ s in (0 : ℝ)..B.L,
        16 * D ^ 2 * ((B.ε * deriv (fun u ↦ m u 0) s) ^ 2 + (B.ε * deriv (fun u ↦ m u 1) s) ^ 2) +
          128 * D ^ 4 * (B.ε ^ 2 * ‖β s‖ ^ 2) :=
    intervalIntegral.integral_mono_on hLL hIder
      ((((hI 0).add (hI 1)).const_mul (16 * D ^ 2)).add (hIβ.const_mul (128 * D ^ 4)))
      (fun s _ ↦ hpoint s)
  have hsum₁ := intervalIntegral.integral_add (((hI 0).add (hI 1)).const_mul (16 * D ^ 2))
    (hIβ.const_mul (128 * D ^ 4))
  have hsum₂ := intervalIntegral.integral_add (hI 0) (hI 1)
  rw [hsum₁,intervalIntegral.integral_const_mul,hsum₂,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at htime
  unfold FilamentData.coeffSq
  have hB := mul_le_mul_of_nonneg_left htime (inv_nonneg.mpr hε.le)
  have h₀ := mul_le_mul_of_nonneg_left (hRate 0) (show 0 ≤ 16 * D ^ 2 by positivity)
  have h₁ := mul_le_mul_of_nonneg_left (hRate 1) (show 0 ≤ 16 * D ^ 2 by positivity)
  have hL := Regional.longForm_nonneg Hs h
  have hE := Regional.transverseEnergy_nonneg Hs h
  have hM : 0 ≤ B.ε⁻¹ * (∫ s in (0 : ℝ)..B.L, ‖β s‖ ^ 2) := coeffSq_nonneg hε.le hLL β
  refine hB.trans ?_
  nlinarith only [h₀,h₁,
    mul_nonneg (show 0 ≤ 32 * D ^ 2 * A * B.ε ^ 2 by positivity) hM,
    mul_nonneg (show 0 ≤ 128 * D ^ 4 by positivity) hL,
    mul_nonneg (show 0 ≤ 128 * D ^ 4 * B.ε ^ 2 by positivity) hE]

end GPFilament.Projections

end
