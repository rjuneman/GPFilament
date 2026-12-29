/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.Calculus

/-! # Norm operations used in the Schrödinger iteration -/

@[expose] public section

open MeasureTheory Set Function
open scoped ContDiff ComplexConjugate

noncomputable section

namespace GPFilament.Schrodinger

open Sobolev SobolevEmbedding

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem hNorm_add {f g : ℝ³ → ℂ} (hf : IsSobolevSmooth f) (hg : IsSobolevSmooth g) (m : ℕ) :
    hNorm m (f+g) ≤ hNorm m f + hNorm m g := by
  let s := Finset.range (m+1)
  let a (j : ℕ) (x : ℝ³) := ‖iteratedFDeriv ℝ j f x‖
  let b (j : ℕ) (x : ℝ³) := ‖iteratedFDeriv ℝ j g x‖
  let A (j : ℕ) := √(∫ x, a j x^2)
  let B (j : ℕ) := √(∫ x, b j x^2)
  have haq (j : ℕ) : A j^2 = ∫ x, a j x^2 := Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hbq (j : ℕ) : B j^2 = ∫ x, b j x^2 := Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hfE : ∑ j ∈ s, A j^2 = hNorm m f ^ 2 := by
    simp only [haq, hNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)]
    rfl
  have hgE : ∑ j ∈ s, B j^2 = hNorm m g ^ 2 := by
    simp only [hbq, hNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)]
    rfl
  have henergy (j : ℕ) :
      (∫ x, ‖iteratedFDeriv ℝ j (f+g) x‖^2) ≤ A j^2 + B j^2 + 2*(A j*B j) := by
    have ha : Continuous (a j) := (hf.1.continuous_iteratedFDeriv (by simp)).norm
    have hb : Continuous (b j) := (hg.1.continuous_iteratedFDeriv (by simp)).norm
    have hi := integrable_mul_of_sq ha.aestronglyMeasurable hb.aestronglyMeasurable (hf.2 j) (hg.2 j)
    have hI : Integrable (fun x ↦ a j x^2 + b j x^2 + 2*(a j x*b j x)) :=
      ((hf.2 j).add (hg.2 j)).add (hi.const_mul 2)
    have hpoint (x : ℝ³) : ‖iteratedFDeriv ℝ j (f+g) x‖^2 ≤
        a j x^2 + b j x^2 + 2*(a j x*b j x) := by
      rw [iteratedFDeriv_add (hf.1.of_le (by simp)) (hg.1.of_le (by simp))]
      change ‖iteratedFDeriv ℝ j f x + iteratedFDeriv ℝ j g x‖^2 ≤ _
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans_eq (by dsimp [a,b]; ring)
    refine (square_integral_comparison ((hf.1.add hg.1).continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
      hI hpoint).2.trans ?_
    have hcs := integral_mul_le_sqrt ha.aestronglyMeasurable hb.aestronglyMeasurable (hf.2 j) (hg.2 j)
    have he (x : ℝ³) : |a j x*b j x| = a j x*b j x := abs_of_nonneg (by dsimp [a,b]; positivity)
    simp_rw [he] at hcs
    have hi₀ : Integrable (fun x ↦ a j x^2+b j x^2) := (hf.2 j).add (hg.2 j)
    have hia : Integrable (fun x ↦ a j x^2) := hf.2 j
    have hib : Integrable (fun x ↦ b j x^2) := hg.2 j
    rw [integral_add hi₀ (hi.const_mul 2), integral_const_mul, integral_add hia hib, haq,hbq]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hcs (show 0 ≤ (2:ℝ) by norm_num))
  have hcross : ∑ j ∈ s, A j*B j ≤ hNorm m f * hNorm m g := by
    apply (sq_le_sq₀ (Finset.sum_nonneg (fun _ _ ↦ by dsimp [A,B]; positivity))
      (mul_nonneg (hNorm_nonneg _ _) (hNorm_nonneg _ _))).mp
    rw [mul_pow,← hfE,← hgE]
    exact Finset.sum_mul_sq_le_sq_mul_sq s A B
  have hh : (∑ j ∈ s, ∫ x, ‖iteratedFDeriv ℝ j (f+g) x‖^2) ≤ (hNorm m f + hNorm m g)^2 := by
    refine (Finset.sum_le_sum (fun j _ ↦ henergy j)).trans ?_
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,hfE,hgE]
    nlinarith only [hcross]
  exact (Real.sqrt_le_sqrt hh).trans_eq (Real.sqrt_sq (add_nonneg (hNorm_nonneg _ _) (hNorm_nonneg _ _)))

theorem hNorm_neg (m : ℕ) (f : ℝ³ → ℂ) : hNorm m (-f) = hNorm m f := by
  simp [hNorm, iteratedFDeriv_neg]

theorem hNorm_conj (m : ℕ) (f : ℝ³ → ℂ) : hNorm m (fun x ↦ conj (f x)) = hNorm m f := by
  change hNorm m (Complex.conjLIE ∘ f) = _
  unfold hNorm
  simp_rw [Complex.conjLIE.norm_iteratedFDeriv_comp_left f]

end GPFilament.Schrodinger

end
