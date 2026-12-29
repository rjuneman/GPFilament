/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.SobolevEmbedding
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-! # Smooth Sobolev classes on space and on slabs -/

@[expose] public section

open MeasureTheory Set Filter Function
open scoped ContDiff Topology

noncomputable section

namespace GPFilament

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => ℝ³ × ℝ
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Set.Icc (0 : ℝ) T)

/-- The norm of `H^m(ℝ³)` for smooth functions. -/
def hNorm (m : ℕ) (f : ℝ³ → ℂ) : ℝ :=
  √(∑ k ∈ Finset.range (m + 1), ∫ x, ‖iteratedFDeriv ℝ k f x‖ ^ 2)

/-- The class `H^∞(ℝ³)`: smooth functions with all derivatives in `L²`. -/
def IsSobolevSmooth (f : ℝ³ → ℂ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ k, Integrable fun x ↦ ‖iteratedFDeriv ℝ k f x‖ ^ 2

/-- The derivative of order `k` in space and time on the closed slab. -/
def slabJet (T : ℝ) (k : ℕ) (F : ℝ³ → ℝ → ℂ) (x : ℝ³) (t : ℝ) : P [×k]→L[ℝ] ℂ :=
  iteratedFDerivWithin ℝ k (uncurry F) (slab T) (x, t)

/-- A uniform upper bound for the squared spatial integral of the slab jet. -/
def SlabBound (T : ℝ) (k : ℕ) (A : ℝ) (F : ℝ³ → ℝ → ℂ) : Prop :=
  ∀ t ∈ Icc 0 T, Integrable (fun x ↦ ‖slabJet T k F x t‖ ^ 2) ∧ ∫ x, ‖slabJet T k F x t‖ ^ 2 ≤ A

/-- Smooth functions on the slab with all jets square integrable uniformly in time. -/
def IsSlabSobolev (T : ℝ) (F : ℝ³ → ℝ → ℂ) : Prop :=
  ContDiffOn ℝ ∞ (uncurry F) (slab T) ∧ ∀ k, ∃ A, SlabBound T k A F

/-- Smooth functions on the slab with all jets bounded. -/
def IsSlabBounded (T : ℝ) (a : ℝ³ → ℝ → ℂ) : Prop :=
  ContDiffOn ℝ ∞ (uncurry a) (slab T) ∧ ∀ k, ∃ A, ∀ x, ∀ t ∈ Icc 0 T, ‖slabJet T k a x t‖ ≤ A

namespace Sobolev

theorem hNorm_nonneg (m : ℕ) (f : ℝ³ → ℂ) : 0 ≤ hNorm m f := Real.sqrt_nonneg _

theorem jet_integral_le_hNorm_sq {k m : ℕ} (h : k ≤ m) (f : ℝ³ → ℂ) :
    (∫ x, ‖iteratedFDeriv ℝ k f x‖ ^ 2) ≤ hNorm m f ^ 2 := by
  rw [hNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)]
  exact Finset.single_le_sum (f := fun j ↦ ∫ x, ‖iteratedFDeriv ℝ j f x‖ ^ 2)
    (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_range.mpr (by omega))

theorem hNorm_le_of_jets {m : ℕ} {f : ℝ³ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ k ≤ m, (∫ x, ‖iteratedFDeriv ℝ k f x‖ ^ 2) ≤ B ^ 2) :
    hNorm m f ≤ (m + 1) * B := by
  unfold hNorm
  have hn : (1 : ℝ) ≤ m + 1 := by exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have he : (∑ k ∈ Finset.range (m+1), ∫ x, ‖iteratedFDeriv ℝ k f x‖^2) ≤
      ((m+1 : ℝ)*B)^2 := by
    refine (Finset.sum_le_sum fun k hk ↦ h k (by simpa using Finset.mem_range.mp hk)).trans ?_
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  exact (Real.sqrt_le_sqrt he).trans_eq (Real.sqrt_sq (by positivity))

theorem slab_uniqueDiff {T : ℝ} (hT : 0 < T) : UniqueDiffOn ℝ (slab T) :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)

theorem slice_continuous {T : ℝ} {F : ℝ³ → ℝ → ℂ} (hT : 0 < T)
    (hF : ContDiffOn ℝ ∞ (uncurry F) (slab T)) (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Continuous (fun x ↦ slabJet T k F x t) := by
  exact (hF.continuousOn_iteratedFDerivWithin (by simp) (slab_uniqueDiff hT)).comp_continuous
    (continuous_id.prodMk continuous_const) (fun _ ↦ ⟨mem_univ _, ht⟩)

/-- An integral comparison for squares with a pointwise norm bound. -/
theorem square_integral_comparison {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {f : X → E} {g : X → ℝ} (hf : AEStronglyMeasurable f μ)
    (hg : Integrable g μ) (h : ∀ x, ‖f x‖ ^ 2 ≤ g x) :
    Integrable (fun x ↦ ‖f x‖ ^ 2) μ ∧ (∫ x, ‖f x‖ ^ 2 ∂μ) ≤ ∫ x, g x ∂μ := by
  have hi' : Integrable (fun x ↦ ‖f x‖ ^ 2) μ :=
    hg.mono' (hf.norm.pow 2) (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact h x)
  exact ⟨hi', integral_mono hi' hg h⟩

end Sobolev
end GPFilament

end
