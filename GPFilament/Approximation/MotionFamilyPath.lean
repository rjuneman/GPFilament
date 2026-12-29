/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.MotionLinear
public import GPFilament.Curve.CurveMap
public import GPFilament.Curve.Inverse
public import GPFilament.Phase.Quantitative

/-! # Graph paths and time-weighted bounds for the curve increment -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.MotionFamily

open CurveMap PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
abbrev Value := ℝ² × ℝ

variable {L T μ : ℝ}

/-- Restrict a smooth periodic path to the physical time interval. -/
def ofPath (f : ℝ → ℝ → Value) (hs : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Icc 0 T))
    (hf : ∀ t ∈ Icc 0 T, Periodic (f · t) L ∧ ∀ s, (f s t).2 = (f 0 t).2) : graphSpace L T := by
  let F (s t : ℝ) : StateValue := if t ∈ Icc 0 T then split.symm (f s t) else 0
  have hp : ∀ t, Periodic (F · t) L := by
    intro t s
    by_cases ht : t ∈ Icc 0 T
    · simp only [F, ht, ite_true, (hf t ht).1 s]
    · simp only [F, ht, ite_false]
  refine ⟨⟨F, ⟨(split.symm.contDiff.comp_contDiffOn hs).congr ?_, hp, ?_⟩⟩, ?_⟩
  · intro p hp
    exact ite_eq_left hp.2
  · intro t ht s
    exact ite_eq_right ht
  · intro s s' t
    by_cases ht : t ∈ Icc 0 T
    · change (F s t) 2 = (F s' t) 2
      simp only [F, ht, ite_true]
      exact ((hf t ht).2 s).trans ((hf t ht).2 s').symm
    · change (F s t) 2 = (F s' t) 2
      simp only [F, ht, ite_false]

theorem ofPath_apply {f : ℝ → ℝ → Value}
    {hs : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Icc 0 T)}
    {hf : ∀ t ∈ Icc 0 T, Periodic (f · t) L ∧ ∀ s, (f s t).2 = (f 0 t).2}
    (s : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (ofPath f hs hf : ℝ → ℝ → StateValue) s t = split.symm (f s t) := by
  exact ite_eq_left ht

def Bounds (μ : ℝ) (n : ℕ) (z : graphSpace L T) (B : ℝ) : Prop :=
  ∀ j a, j + a ≤ n → ∀ s, ∀ t ∈ Icc 0 T,
    ‖mixedDeriv T j a (z : ℝ → ℝ → StateValue) s t‖ ≤ B * μ ^ j

def SolutionBounds (hT : 0 < T) (μ : ℝ) (n : ℕ) (z : graphSpace L T) (B : ℝ) : Prop :=
  Bounds μ n z B ∧ Bounds μ n (graphRate hT z) B

theorem Bounds.nonneg {n : ℕ} {z : graphSpace L T} {B : ℝ} (hT : 0 < T) (h : Bounds μ n z B) : 0 ≤ B := by
  have H := h 0 0 (Nat.zero_le n) 0 0 ⟨le_rfl, hT.le⟩
  rw [pow_zero,mul_one] at H
  exact (norm_nonneg _).trans H

theorem Bounds.mono {n : ℕ} {z : graphSpace L T} {B A : ℝ}
    (h : Bounds μ n z B) (hμ : 0 ≤ μ) (hBA : B ≤ A) : Bounds μ n z A :=
  fun j a hja s t ht ↦ (h j a hja s t ht).trans (mul_le_mul_of_nonneg_right hBA (pow_nonneg hμ j))

variable [Fact (0 < L)]

theorem Bounds.circle {n : ℕ} {z : graphSpace L T} {B : ℝ} (hT : 0 < T) (hμ : 0 ≤ μ)
    (h : Bounds μ n z B) {j a : ℕ} (hja : j+a ≤ n) {t : ℝ} (ht : t ∈ Icc 0 T) :
    circleNorm L a (mixedDeriv T j 0 (z : ℝ → ℝ → StateValue) · t) ≤
      (√(n+1 : ℝ)*√L*B)*μ^j := by
  have hL : 0 < L := Fact.out
  have hB := h.nonneg hT
  let C := B*μ^j
  have hC : 0 ≤ C := mul_nonneg hB (pow_nonneg hμ j)
  have H : circleNorm L a (mixedDeriv T j 0 (z : ℝ → ℝ → StateValue) · t) ≤ √(a+1 : ℝ)*(√L*C) := by
    rw [mul_comm √L C]
    refine circleNorm_le_of_L2_bound hL.le (mul_nonneg hC (Real.sqrt_nonneg _)) (fun d hd ↦ ?_)
    have he : iteratedDeriv d (mixedDeriv T j 0 (z : ℝ → ℝ → StateValue) · t) =
        (mixedDeriv T j d (z : ℝ → ℝ → StateValue) · t) := by
      funext s
      rw [mixedDeriv_commute hT j d z.1 s t]
      simp only [mixedDeriv,iteratedDeriv_zero]
    rw [he]
    let w : pathSpace L T StateValue := ⟨_,mixedDeriv_path hT j d z.1⟩
    exact circleL2_le_const hL.le (pathSpace.smooth_space w t).smooth.continuous
      hC (fun s _ ↦ h j d (by omega) s t ht)
  apply H.trans
  rw [show (√(n+1 : ℝ)*√L*B)*μ^j = √(n+1 : ℝ)*(√L*C) by dsimp only [C]; ring]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by norm_cast; omega))
    (mul_nonneg (Real.sqrt_nonneg _) hC)

theorem Bounds.graph {n : ℕ} {z : graphSpace L T} {B : ℝ} (hT : 0 < T) (h : Bounds 1 (40+20*n) z B) :
    graphSeminorm Fact.out hT n z ≤ ((pathIndices (40+20*n)).card*√L)*B := by
  have hL : 0 < L := Fact.out
  change pathNorm L T (40+20*n) (z : ℝ → ℝ → StateValue) ≤ _
  rw [mul_assoc,mul_comm √L B]
  apply pathNorm_le_of_mixed_bound hT
  intro j a hja t ht
  let w : pathSpace L T StateValue := ⟨_,mixedDeriv_path hT j a z.1⟩
  exact circleL2_le_const hL.le (pathSpace.smooth_space w t).smooth.continuous
    (h.nonneg hT) (fun s _ ↦ by simpa only [one_pow,mul_one] using h j a (by omega) s t ht)

omit [Fact (0 < L)] in
theorem graphRate_mixed (hT : 0 < T) (z : graphSpace L T) (j a : ℕ) :
    mixedDeriv T j a (graphRate hT z : ℝ → ℝ → StateValue) =
      mixedDeriv T (j+1) a (z : ℝ → ℝ → StateValue) :=
  mixedDeriv_derivTime hT j a z.1

set_option maxHeartbeats 1000000 in
theorem circle_bounds_solution (hT : 0 < T) :
    ∃ C ≥ 0, ∀ {μ : ℝ} {n : ℕ} {z : graphSpace L T} {B : ℝ}, 1 ≤ μ →
      (∀ t ∈ Icc 0 T, circleNorm L (n+1) ((z : ℝ → ℝ → StateValue) · t) ≤ B ∧
        ∀ j a, j+a ≤ n+1 →
          circleNorm L a (mixedDeriv T (j+1) 0 (z : ℝ → ℝ → StateValue) · t) ≤ B*μ^j) →
      SolutionBounds hT μ n z (C*B) := by
  have hL : 0 < L := Fact.out
  obtain ⟨C₀,hSup⟩ := norm_le_circleNorm hL
  let C := max C₀ 0
  have hC : 0 ≤ C := le_max_right _ _
  refine ⟨C,hC,?_⟩
  intro μ n z B hμ h
  have hB : 0 ≤ B := (circleNorm_nonneg _ _ _).trans (h 0 ⟨le_rfl,hT.le⟩).1
  have hb (j a : ℕ) (s t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖mixedDeriv T j a (z : ℝ → ℝ → StateValue) s t‖ ≤ C *
        circleNorm L (a+1) (mixedDeriv T j 0 (z : ℝ → ℝ → StateValue) · t) := by
    let w : pathSpace L T StateValue := ⟨_,mixedDeriv_path hT j 0 z.1⟩
    have he : iteratedDeriv a ((w : ℝ → ℝ → StateValue) · t) =
        (mixedDeriv T j a (z : ℝ → ℝ → StateValue) · t) := by
      funext s
      exact (mixedDeriv_commute hT j a z.1 s t).symm
    have hw := (pathSpace.smooth_space w t).iteratedDeriv a
    rw [← congrFun he s]
    change ‖iteratedDeriv a ((w : ℝ → ℝ → StateValue) · t) s‖ ≤ C *
      circleNorm L (a+1) ((w : ℝ → ℝ → StateValue) · t)
    refine (hSup hw s).trans ((mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (circleNorm_nonneg _ _ _)).trans ?_)
    exact mul_le_mul_of_nonneg_left
      (circleNorm_one_iteratedDeriv_le (f := fun s : ℝ ↦ (w : ℝ → ℝ → StateValue) s t) hL.le a) hC
  constructor
  · intro j a hja s t ht
    cases j with
    | zero =>
      rw [pow_zero,mul_one]
      refine (hb 0 a s t ht).trans (mul_le_mul_of_nonneg_left ?_ hC)
      rw [mixedDeriv_zero_zero]
      exact (circleNorm_mono hL.le (by omega)).trans (h t ht).1
    | succ j =>
      refine (hb (j+1) a s t ht).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ((h t ht).2 j (a+1) (by omega) |>.trans ?_) hC
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hμ (by omega)) hB
  · intro j a hja s t ht
    rw [graphRate_mixed]
    exact (hb (j+1) a s t ht).trans
      ((mul_le_mul_of_nonneg_left ((h t ht).2 j (a+1) (by omega)) hC).trans_eq (by ring))

end GPFilament.MotionFamily

end
