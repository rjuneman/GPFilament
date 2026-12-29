/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.PathUniquenessFourier
public import GPFilament.Curve.CurveMapField

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament.PathUniqueness

open CurveMap LinearInverse

variable {L T : ℝ} [Fact (0 < L)]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [Fact (0 < L)] in
/-- Extend the slice at time `t` constantly across the slab. -/
def freeze (x : pathSpace L T E) (t : ℝ) : pathSpace L T E :=
  cutPath (fun s _ ↦ (x : ℝ → ℝ → E) s t)
    ((pathSpace.smooth_space x t).smooth.contDiffOn.comp (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contDiffOn
      (mapsTo_univ _ _))
    (fun _ _ ↦ pathSpace.periodic x t)

omit [Fact (0 < L)] in
theorem freeze_apply (x : pathSpace L T E) (t : ℝ) {τ : ℝ} (hτ : τ ∈ Icc 0 T) (s : ℝ) :
    (freeze x t : ℝ → ℝ → E) s τ = (x : ℝ → ℝ → E) s t := by
  change (if τ ∈ Icc 0 T then (x : ℝ → ℝ → E) s t else 0) = _
  exact ite_eq_left hτ

omit [Fact (0 < L)] in
theorem circleAt_freeze (x : pathSpace L T E) (t : ℝ) {τ : ℝ} (hτ : τ ∈ Icc 0 T) :
    circleAt (freeze x t) τ = circleAt x t := by
  apply ContinuousMap.ext
  intro s
  induction s using QuotientAddGroup.induction_on with
  | H s => rw [circleAt_apply,circleAt_apply,freeze_apply x t hτ]

omit [Fact (0 < L)] in
theorem freeze_mixed (x : pathSpace L T E) (t : ℝ) (j q : ℕ) {τ : ℝ} (hτ : τ ∈ Icc 0 T) :
    (mixedDeriv T j q (freeze x t : ℝ → ℝ → E) · τ) =
      if j = 0 then iteratedDeriv q ((x : ℝ → ℝ → E) · t) else 0 := by
  funext s
  have H (u : ℝ) (hu : u ∈ Icc 0 T) :
      iteratedDeriv q ((freeze x t : ℝ → ℝ → E) · u) s =
        iteratedDeriv q ((x : ℝ → ℝ → E) · t) s :=
    congr_fun (congrArg (iteratedDeriv q) (funext (freeze_apply x t hu))) s
  unfold mixedDeriv
  rw [iteratedDerivWithin_congr H hτ]
  cases j <;> simp [iteratedDerivWithin_const]

theorem freeze_bound (hT : 0 < T) (x : pathSpace L T E) {t : ℝ} (ht : t ∈ Icc 0 T) (m : ℕ) :
    pathSeminorm Fact.out hT m (freeze x t) ≤
      (pathIndices m).card * pathSeminorm Fact.out hT m x := by
  rw [pathSeminorm_apply]
  apply pathNorm_le_of_mixed_bound hT
  intro j q h τ hτ
  rw [freeze_mixed x t j q hτ]
  by_cases hj : j = 0
  · have H := circleL2_mixedDeriv_le_pathNorm (Fact.out : 0 < L) hT
        (j := 0) (q := q) (m := m) (by omega) x ht
    simpa [hj,mixedDeriv,← pathSeminorm_apply Fact.out hT] using H
  · simp [hj,circleL2]

omit [Fact (0 < L)] in
def freezeGraph (x : graphSpace L T) (t : ℝ) : graphSpace L T :=
  ⟨freeze x.1 t,fun s s' τ ↦ by
    by_cases hτ : τ ∈ Icc 0 T
    · change (freeze x.1 t : ℝ → ℝ → StateValue) s τ 2 =
        (freeze x.1 t : ℝ → ℝ → StateValue) s' τ 2
      rw [freeze_apply x.1 t hτ,freeze_apply x.1 t hτ]
      exact x.2 s s' t
    · change (freeze x.1 t : ℝ → ℝ → StateValue) s τ 2 =
        (freeze x.1 t : ℝ → ℝ → StateValue) s' τ 2
      rw [pathSpace.zero_outside _ hτ,pathSpace.zero_outside _ hτ]⟩

theorem frozen_direction_bound (hT : 0 < T) :
    ∃ C ≥ 0, ∀ (w : graphSpace L T) (t : ℝ),
      pathSeminorm Fact.out hT 4 (directionPath hT (freezeGraph w t)) ≤
        C * seqNorm 12 (graphCoeff w t) := by
  have hL : 0 < L := Fact.out
  obtain ⟨D,hD,hDb⟩ := directionPath_bound hL hT 4
  let A := Real.sqrt L * (max 1 L⁻¹)^12
  refine ⟨D*((pathIndices 12).card*A),by positivity,?_⟩
  intro w t
  refine (hDb _).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hD
  rw [mul_assoc]
  change pathSeminorm hL hT 12 (freeze w.1 t) ≤ _
  rw [pathSeminorm_apply]
  apply pathNorm_le_of_mixed_bound hT
  intro j q h τ hτ
  rw [freeze_mixed w.1 t j q hτ]
  by_cases hj : j = 0
  · rw [ite_eq_left hj]
    have Hb := state_deriv_L2_le (pathSpace.smooth_space w.1 t) q
    rw [graphCoeff_eq] at Hb
    have hr := graphCoeff_rapid w t
    have hq : q ≤ 12 := by omega
    refine Hb.trans (mul_le_mul ?_ ((hr.square 12).norm_mono (by exact_mod_cast hq))
      (seqNorm_nonneg _ _) (by positivity))
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    exact (pow_le_pow_left₀ (inv_nonneg.mpr hL.le) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) hq)
  · rw [ite_eq_right hj]
    simp only [circleL2,Pi.zero_apply,norm_zero,zero_pow (by decide : 2 ≠ 0),
      intervalIntegral.integral_zero,Real.sqrt_zero]
    exact mul_nonneg (by positivity) (seqNorm_nonneg _ _)

theorem slice_circleNorm_two_le (hT : 0 < T) (x : pathSpace L T E)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    circleNorm L 2 ((x : ℝ → ℝ → E) · t) ≤ 3 * pathSeminorm Fact.out hT 2 x := by
  let B := pathSeminorm (Fact.out : 0 < L) hT 2 x
  have hB : 0 ≤ B := apply_nonneg _ _
  have H (q : ℕ) (hq : q ∈ Finset.range 3) :
      circleL2 L (iteratedDeriv q ((x : ℝ → ℝ → E) · t)) ^ 2 ≤ B^2 := by
    have h := circleL2_mixedDeriv_le_pathNorm (Fact.out : 0 < L) hT
      (m := 2) (j := 0) (q := q) (by have := Finset.mem_range.mp hq; omega) x ht
    apply pow_le_pow_left₀ (circleL2_nonneg _ _) _ 2
    simpa [mixedDeriv,B,pathSeminorm_apply] using h
  have Hs := Finset.sum_le_sum H
  rw [← circleNorm_sq (Fact.out : 0 < L).le] at Hs
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_ofNat] at Hs
  apply nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (by norm_num) hB)
  nlinarith only [Hs,sq_nonneg B]

end GPFilament.PathUniqueness
