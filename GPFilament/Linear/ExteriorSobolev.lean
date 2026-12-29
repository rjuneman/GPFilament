/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Geometry.Chart
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The whole-space Sobolev inequality with square-integrable data -/

@[expose] public noncomputable section

open MeasureTheory Set Function Filter Metric
open scoped ContDiff Topology ENNReal NNReal

namespace GPFilament

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- A closed framed curve whose curvature and connection are controlled on the scale of its tube. -/
structure IsControlledTube (K L ρ lam : ℝ) (c e₁ e₂ : ℝ → ℝ³) : Prop where
  period : 0 < L
  framed : IsFramedCurve lam c e₁ e₂
  periodic : Periodic c L ∧ Periodic e₁ L ∧ Periodic e₂ L
  radius : IsTubeRadius L c ρ
  curvature (s : ℝ) : ρ * ‖normalCurvature lam c e₁ e₂ s‖ ≤ 1 / 2
  connection (s : ℝ) : ρ * |frameConnection e₁ e₂ s| ≤ K * lam

namespace Exterior

private theorem lintegral_norm_pow {E : Type*} [NormedAddCommGroup E]
    {u : ℝ³ → E} (hu : AEStronglyMeasurable u volume) {n : ℕ} (hn : n ≠ 0) :
    (∫⁻ x, ENNReal.ofReal (‖u x‖^n)) = eLpNorm u n volume ^ n := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by exact_mod_cast hn) (ENNReal.natCast_ne_top n) hu,
    ← ENNReal.rpow_mul_natCast]
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  simp only [ENNReal.toReal_natCast, one_div, inv_mul_cancel₀ hnr, ENNReal.rpow_one]
  congr 1
  funext x
  rw [ENNReal.rpow_natCast, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

private theorem compact_sobolev :
    ∃ C ≥ 0, ∀ {F : ℝ³ → ℝ}, ContDiff ℝ 1 F → HasCompactSupport F →
      (∫⁻ x, ENNReal.ofReal (F x ^ 6)) ≤
        ENNReal.ofReal (C * (∫ x, ‖fderiv ℝ F x‖ ^ 2)^3) := by
  let C := SNormLESNormFDerivOfEqConst ℝ (volume : Measure ℝ³) 2
  refine ⟨(C:ℝ)^6, by positivity, fun {F} hF hs ↦ ?_⟩
  have hd : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by simp)
  have hc : HasCompactSupport (fderiv ℝ F) := hs.fderiv (𝕜 := ℝ)
  have hh : HasCompactSupport (fun x ↦ ‖fderiv ℝ F x‖ ^ 2) :=
    hc.comp_left (g := fun w : ℝ³ →L[ℝ] ℝ ↦ ‖w‖ ^ 2) (by simp)
  have hc' : Continuous (fun x ↦ ‖fderiv ℝ F x‖ ^ 2) := hd.norm.pow 2
  have hi := hc'.integrable_of_hasCompactSupport (μ := volume) hh
  have h := eLpNorm_le_eLpNorm_fderiv_of_eq (volume : Measure ℝ³) hF hs
    (p := 2) (p' := 6) (by norm_num) (by simp) (by simp; norm_num)
  have H := pow_le_pow_left h 6
  have he : (eLpNorm (fderiv ℝ F) 2 volume)^6 = ((eLpNorm (fderiv ℝ F) 2 volume)^2)^3 := by
    rw [← pow_mul]
  change eLpNorm F 6 volume ^ 6 ≤ ((C:ℝ≥0∞) * eLpNorm (fderiv ℝ F) 2 volume) ^ 6 at H
  have h₂ := lintegral_norm_pow hd.aestronglyMeasurable (n := 2) (by decide)
  have h₆ := lintegral_norm_pow hF.continuous.aestronglyMeasurable (n := 6) (by decide)
  change _ = eLpNorm (fderiv ℝ F) 2 volume ^ 2 at h₂
  change _ = eLpNorm F 6 volume ^ 6 at h₆
  rw [mul_pow,he,← h₂,← h₆] at H
  have heven (x : ℝ³) : ‖F x‖^6 = F x^6 := by
    rw [Real.norm_eq_abs, ← abs_pow, abs_of_nonneg (by positivity)]
  simp_rw [heven] at H
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ ↦ sq_nonneg _),
    ← ENNReal.ofReal_pow (integral_nonneg fun _ ↦ sq_nonneg _), ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_pow (NNReal.coe_nonneg C), ← ENNReal.ofReal_mul (by positivity)] at H
  exact H

private def cutoffBump : ContDiffBump (0 : ℝ³) :=
  ⟨1,2,by norm_num,by norm_num⟩

private def cutoffScale (n : ℕ) : ℝ³ →L[ℝ] ℝ³ :=
  ((n:ℝ)+1)⁻¹ • ContinuousLinearMap.id ℝ ℝ³

private def cutoff (n : ℕ) : ℝ³ → ℝ := (cutoffBump : ℝ³ → ℝ) ∘ cutoffScale n

private theorem cutoff_smooth (n : ℕ) : ContDiff ℝ ∞ (cutoff n) :=
  cutoffBump.contDiff.comp (cutoffScale n).contDiff

private theorem cutoff_compact (n : ℕ) : HasCompactSupport (cutoff n) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ³) (2*((n:ℝ)+1)))
  intro x hx
  rw [mem_closedBall_zero_iff]
  apply le_of_not_gt
  intro hn
  apply hx
  apply cutoffBump.zero_of_le_dist
  rw [dist_zero_right]
  change 2 ≤ ‖((n : ℝ)+1)⁻¹ • x‖
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact (le_inv_mul_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr (by linarith)

private theorem cutoff_one {n : ℕ} {x : ℝ³} (hx : ‖x‖ < (n:ℝ)+1) : cutoff n x = 1 := by
  apply cutoffBump.one_of_mem_closedBall
  rw [mem_closedBall_zero_iff]
  change ‖((n : ℝ)+1)⁻¹ • x‖ ≤ 1
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact (inv_mul_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr (by simpa using hx.le)

private theorem cutoff_deriv_bound : ∃ A ≥ 0, ∀ (n : ℕ) (x : ℝ³), ‖fderiv ℝ (cutoff n) x‖ ≤ A := by
  have hb : HasCompactSupport (cutoffBump : ℝ³ → ℝ) := cutoffBump.hasCompactSupport
  obtain ⟨A,hA⟩ := hb.fderiv (𝕜 := ℝ) |>.exists_bound_of_continuous
    (cutoffBump.contDiff.continuous_fderiv (by simp : (∞:ℕ∞ω) ≠ 0))
  refine ⟨max A 0,le_max_right _ _,fun n x ↦ ?_⟩
  have hs : ‖cutoffScale n‖ ≤ 1 := by
    have hn : (1:ℝ) ≤ (n:ℝ)+1 := by exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    rw [cutoffScale,norm_smul,Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right (by positivity) (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := ℝ³))).trans
      ((inv_le_one₀ (by positivity)).mpr hn)
  have hd : Differentiable ℝ (cutoffBump : ℝ³ → ℝ) := cutoffBump.contDiff.differentiable (by simp : (∞:ℕ∞ω) ≠ 0)
  rw [cutoff,fderiv_comp _ (hd _) (cutoffScale n).differentiableAt,ContinuousLinearMap.fderiv]
  exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hs)).trans
    ((hA _).trans (le_max_left _ _))

end Exterior

open Exterior in
/-- The Sobolev inequality on Euclidean three-space for continuously differentiable data. -/
theorem sobolev_six : ∃ C : ℝ, ∀ {F : ℝ³ → ℝ}, ContDiff ℝ 1 F → Integrable (fun x ↦ F x ^ 2) →
    Integrable (fun x ↦ ‖fderiv ℝ F x‖ ^ 2) →
    Integrable (fun x ↦ F x ^ 6) ∧ ∫ x, F x ^ 6 ≤ C * (∫ x, ‖fderiv ℝ F x‖ ^ 2) ^ 3 := by
  obtain ⟨C,hC,hSob⟩ := compact_sobolev
  obtain ⟨A,hA,hAB⟩ := cutoff_deriv_bound
  refine ⟨C, fun {F} hF hFi hGi ↦ ?_⟩
  let G (n : ℕ) (x : ℝ³) := cutoff n x * F x
  let E (n : ℕ) (x : ℝ³) := ‖fderiv ℝ (G n) x‖ ^ 2
  let P (n : ℕ) (x : ℝ³) := ENNReal.ofReal (G n x ^ 6)
  let W (x : ℝ³) := 2 * ‖fderiv ℝ F x‖^2 + 2*A^2*(F x)^2
  have hG (n : ℕ) : ContDiff ℝ 1 (G n) := ((cutoff_smooth n).of_le (by simp)).mul hF
  have hcompact (n : ℕ) : HasCompactSupport (G n) := (cutoff_compact n).mul_right
  have hEq (x : ℝ³) : ∀ᶠ n in atTop, G n =ᶠ[𝓝 x] F := by
    obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
    filter_upwards [eventually_ge_atTop n] with j hj
    have hj' : (n:ℝ) ≤ j := by exact_mod_cast hj
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
      (show ‖x‖ < (j:ℝ)+1 by linarith)] with y hy
    simp [G,cutoff_one hy]
  have hE (n : ℕ) (x : ℝ³) : E n x ≤ W x := by
    have hn : ‖cutoff n x‖ ≤ 1 := by
      exact abs_le.mpr ⟨(by norm_num : (-1:ℝ) ≤ 0).trans cutoffBump.nonneg,cutoffBump.le_one⟩
    have hd := (((cutoff_smooth n).differentiable (by simp) x).hasFDerivAt.mul
      ((hF.differentiable (by norm_num) x).hasFDerivAt)).fderiv
    have H : ‖fderiv ℝ (G n) x‖ ≤ ‖fderiv ℝ F x‖ + A*‖F x‖ := by
      rw [show fderiv ℝ (G n) x = _ from hd]
      refine (norm_add_le _ _).trans ?_
      apply add_le_add
      · rw [norm_smul]
        exact mul_le_of_le_one_left (norm_nonneg _) hn
      · rw [norm_smul]
        exact (mul_le_mul_of_nonneg_left (hAB n x) (norm_nonneg _)).trans_eq (mul_comm _ _)
    have h := pow_le_pow_left₀ (norm_nonneg _) H 2
    exact h.trans (by
      dsimp [W]
      have hsq : ‖F x‖^2 = (F x)^2 := by rw [Real.norm_eq_abs, sq_abs]
      rw [← hsq]
      have HH : (‖fderiv ℝ F x‖ + A*‖F x‖)^2 ≤
          2*‖fderiv ℝ F x‖^2 + 2*A^2*‖F x‖^2 := by
        linear_combination sq_nonneg (‖fderiv ℝ F x‖ - A*‖F x‖)
      exact HH)
  have hWi : Integrable W := (hGi.const_mul 2).add (hFi.const_mul _)
  have hT : Tendsto (fun n ↦ ∫ x, E n x) atTop (𝓝 (∫ x, ‖fderiv ℝ F x‖^2)) := by
    apply tendsto_integral_filter_of_dominated_convergence W
    · exact .of_forall fun n ↦ ((hG n).continuous_fderiv (by simp)).norm.pow 2 |>.aestronglyMeasurable
    · exact .of_forall fun n ↦ .of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hE n x
    · exact hWi
    · exact .of_forall fun x ↦ tendsto_const_nhds.congr' <| (hEq x).mono fun n hn ↦
        (congrArg (fun A : ℝ³ →L[ℝ] ℝ ↦ ‖A‖^2) hn.fderiv_eq).symm
  have hlim (x : ℝ³) : Tendsto (fun n ↦ P n x) atTop (𝓝 (ENNReal.ofReal (F x^6))) := by
    exact tendsto_const_nhds.congr' ((hEq x).mono fun n hn ↦ congrArg (fun y : ℝ ↦ ENNReal.ofReal (y^6))
      hn.eq_of_nhds.symm)
  have hfatom := lintegral_liminf_le' (μ := volume) (f := P) (u := atTop)
    (fun n ↦ (ENNReal.continuous_ofReal.comp ((hG n).continuous.pow 6)).aemeasurable)
  have he (x : ℝ³) := (hlim x).liminf_eq
  simp_rw [he] at hfatom
  have hCmp := liminf_le_liminf (f := atTop) (Filter.Eventually.of_forall fun n ↦ hSob (hG n) (hcompact n))
  have htbound : Tendsto (fun n ↦ ENNReal.ofReal (C * (∫ x, E n x)^3)) atTop
      (𝓝 (ENNReal.ofReal (C * (∫ x, ‖fderiv ℝ F x‖^2)^3))) :=
    (ENNReal.continuous_ofReal.continuousAt).tendsto.comp ((hT.pow 3).const_mul C)
  have H := (hfatom.trans hCmp).trans_eq htbound.liminf_eq
  have hi : Integrable (fun x ↦ F x^6) := ⟨(hF.continuous.pow 6).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall fun x ↦ by positivity)).mpr
      (H.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x ↦ by positivity)] at H
  have hnon : 0 ≤ ∫ x, ‖fderiv ℝ F x‖^2 := integral_nonneg (fun _ ↦ sq_nonneg _)
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp H⟩

end GPFilament
