/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.Normed.Operator.NormedSpace

@[expose] public noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff

namespace GPFilament.ProjectionIntegral

variable {H E Y : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace Y]
  {μ : Measure Y}

omit [CompleteSpace E] in
private theorem integral_hasDerivWithin_dominated {S : Set H} (hS : Convex ℝ S)
    {F : H → Y → E} {D : H → Y → H →L[ℝ] E} {g : Y → ℝ}
    (hg : Integrable g μ) {x : H} (hx : x ∈ S)
    (hF : ∀ u ∈ S, Integrable (F u) μ) (hD : Integrable (D x) μ)
    (h : ∀ᵐ a ∂μ, ∀ u ∈ S, HasFDerivWithinAt (F · a) (D u a) S u ∧ ‖D u a‖ ≤ g a) :
    HasFDerivWithinAt (fun u ↦ ∫ a, F u a ∂μ) (∫ a, D x a ∂μ) S x := by
  let R (u : H) (a : Y) := ‖u-x‖⁻¹ • (F u a - F x a - D x a (u-x))
  have he : (fun u ↦ ∫ a, R u a ∂μ) =ᶠ[𝓝[S] x]
      (fun u ↦ ‖u-x‖⁻¹ • ((∫ a, F u a ∂μ) - (∫ a, F x a ∂μ) - (∫ a, D x a ∂μ) (u-x))) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    dsimp only [R]
    rw [integral_smul,ContinuousLinearMap.integral_apply hD]
    have hdiff : Integrable (fun a ↦ F u a - F x a) μ := (hF u hu).sub (hF x hx)
    rw [integral_sub hdiff (hD.apply_continuousLinearMap (u-x)),integral_sub (hF u hu) (hF x hx)]
  have hz : Tendsto (fun u ↦ ∫ a, R u a ∂μ) (𝓝[S] x) (𝓝 0) := by
    rw [← show (∫ _ : Y, (0:E) ∂μ) = 0 by simp]
    apply tendsto_integral_filter_of_dominated_convergence (fun a ↦ 2*g a)
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact ((((hF u hu).aestronglyMeasurable.sub (hF x hx).aestronglyMeasurable).sub
        (hD.aestronglyMeasurable.apply_continuousLinearMap _))).const_smul _
    · filter_upwards [self_mem_nhdsWithin] with u hu
      filter_upwards [h] with a ha
      have ha₀ : 0 ≤ g a := (norm_nonneg _).trans (ha x hx).2
      have hL := hS.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun v hv ↦ (ha v hv).1) (fun v hv ↦ (ha v hv).2) hx hu
      have hR : ‖F u a - F x a - D x a (u-x)‖ ≤ 2*g a*‖u-x‖ := by
        refine (norm_sub_le _ _).trans ?_
        have hD' := (D x a).le_opNorm (u-x)
        have hD'' := hD'.trans (mul_le_mul_of_nonneg_right (ha x hx).2 (norm_nonneg _))
        linarith only [hL,hD'']
      rw [show R u a = _ from rfl,norm_smul,Real.norm_of_nonneg (by positivity),← div_eq_inv_mul]
      exact div_le_of_le_mul₀ (norm_nonneg _) (by positivity) hR
    · exact hg.const_mul _
    · filter_upwards [h] with a ha
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hd := (hasFDerivWithinAt_iff_tendsto.mp (ha x hx).1)
      simpa only [R,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))] using hd
  rw [hasFDerivWithinAt_iff_tendsto]
  have H := (tendsto_zero_iff_norm_tendsto_zero.mp (hz.congr' he))
  simpa only [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))] using H

omit [CompleteSpace E] in
set_option maxHeartbeats 800000 in
set_option linter.style.haveILetI false in
/-- On a convex set, integrable domination permits differentiation of every
Taylor coefficient, including at the relative boundary. -/
theorem contDiffOn_integral_dominated {S : Set H} (hS : Convex ℝ S) (hu : UniqueDiffOn ℝ S)
    {N : ℕ} {F : H → Y → E} {g : Y → ℝ} (hg : Integrable g μ)
    (hF : ∀ᵐ a ∂μ, ContDiffOn ℝ N (F · a) S ∧ ∀ n ≤ N, ∀ x ∈ S,
      ‖iteratedFDerivWithin ℝ n (F · a) S x‖ ≤ g a)
    (hm : ∀ n ≤ N, ∀ x ∈ S,
      AEStronglyMeasurable (fun a ↦ iteratedFDerivWithin ℝ n (F · a) S x) μ) :
    ContDiffOn ℝ N (fun x ↦ ∫ a, F x a ∂μ) S ∧
      ∀ n ≤ N, ∀ x ∈ S,
        iteratedFDerivWithin ℝ n (fun x ↦ ∫ a, F x a ∂μ) S x =
          ∫ a, iteratedFDerivWithin ℝ n (F · a) S x ∂μ := by
  let P (x : H) (a : Y) (n : ℕ) := iteratedFDerivWithin ℝ n (F · a) S x
  have intP (n : ℕ) (hn : n ≤ N) (x : H) (hx : x ∈ S) : Integrable (fun a ↦ P x a n) μ :=
    hg.mono' (hm n hn x hx) (hF.mono fun a ha ↦ ha.2 n hn x hx)
  let Q (x : H) (n : ℕ) := ∫ a, P x a n ∂μ
  have hQ : HasFTaylorSeriesUpToOn N (fun x ↦ ∫ a, F x a ∂μ) Q S := by
    constructor
    · intro x hx
      change (∫ a, P x a 0 ∂μ) 0 = _
      rw [ContinuousMultilinearMap.integral_apply (intP 0 (Nat.zero_le _) x hx)]
      apply integral_congr_ae
      exact Eventually.of_forall fun _ ↦ iteratedFDerivWithin_zero_apply _
    · intro n hn x hx
      have hn' : n + 1 ≤ N := by exact_mod_cast ENat.add_one_natCast_le_withTop_of_lt hn
      letI : NormedAddCommGroup (H →L[ℝ] (H [×n]→L[ℝ] E)) := inferInstance
      let Curry := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin n.succ ↦ H) E
      change HasFDerivWithinAt (fun u ↦ ∫ a, P u a n ∂μ) (Curry (∫ a, P x a n.succ ∂μ)) S x
      have hc : (∫ a, Curry (P x a n.succ) ∂μ) = Curry (∫ a, P x a n.succ ∂μ) :=
        ContinuousLinearEquiv.integral_comp_comm (μ := μ) (𝕜 := ℝ)
          (E := H [×n.succ]→L[ℝ] E) (F := H →L[ℝ] (H [×n]→L[ℝ] E))
          Curry.toContinuousLinearEquiv (fun a ↦ P x a n.succ)
      rw [← hc]
      have hI : Integrable (fun a ↦ Curry (P x a n.succ)) μ := by
        refine ⟨Curry.continuous.comp_aestronglyMeasurable (hm n.succ hn' x hx),?_⟩
        exact (hasFiniteIntegral_congr' (Eventually.of_forall fun a ↦ Curry.norm_map (P x a n.succ))).2
          (intP n.succ hn' x hx).2
      apply integral_hasDerivWithin_dominated (D := fun u a ↦ Curry (P u a n.succ)) hS hg hx (intP n (Nat.le_of_succ_le hn')) hI
      filter_upwards [hF] with a ha u hu'
      exact ⟨(ha.1.ftaylorSeriesWithin hu).fderivWithin n hn u hu',
        (Curry.norm_map _).trans_le (ha.2 _ hn' u hu')⟩
    · intro n hn x hx
      have hn' : n ≤ N := by exact_mod_cast hn
      apply tendsto_integral_filter_of_dominated_convergence g
      · filter_upwards [self_mem_nhdsWithin] with u hu' using hm n hn' u hu'
      · filter_upwards [self_mem_nhdsWithin] with u hu'
        exact hF.mono fun a ha ↦ ha.2 n hn' u hu'
      · exact hg
      · filter_upwards [hF] with a ha
        have H : ContDiffOn ℝ N (F · a) S := ha.1
        exact (H.ftaylorSeriesWithin hu).cont n hn x hx
  exact ⟨hQ.contDiffOn,fun n hn x hx ↦
    (hQ.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hn) hu hx).symm⟩

end GPFilament.ProjectionIntegral
