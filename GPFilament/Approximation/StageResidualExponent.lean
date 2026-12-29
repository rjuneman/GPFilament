/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.Quantitative

/-! # Exponential jets with an unrestricted phase value -/

@[expose] public noncomputable section

open Set Function Metric
open scoped ContDiff

namespace GPFilament.StageResidual

open PhaseKernel

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The value of the imaginary part of the exponent does not affect the jet bound. -/
theorem exponent_jet (N : ℕ) {B : ℝ} (_hB : 0 ≤ B) :
    ∃ C ≥ 0, ∀ {S : Set E} {f : E → ℂ} {D : ℝ},
      1 ≤ D → UniqueDiffOn ℝ S → ContDiffOn ℝ ∞ f S →
      (∀ x ∈ S, |(f x).re| ≤ B) →
      (∀ k, 1 ≤ k → k ≤ N → ∀ x ∈ S, ‖iteratedFDerivWithin ℝ k f S x‖ ≤ D) →
      JetBound N S (Complex.exp ∘ f) (C * D^N) := by
  obtain ⟨A,hA,hModel⟩ :=
    compact_model_bound (E := ℂ) isOpen_univ (isCompact_closedBall (0:ℂ) B) (subset_univ _)
      Complex.contDiff_exp.contDiffOn N
  refine ⟨(N.factorial:ℝ)*A,by positivity,?_⟩
  intro S f D hD hS hf hRe hDeriv
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  refine ⟨by positivity, hf.cexp,?_⟩
  intro k hk x hx
  let a := Complex.I * ((f x).im : ℂ)
  let g (y : E) := f y - a
  have hg : ContDiffOn ℝ ∞ g S := hf.sub contDiffOn_const
  have he : f x - a = ((f x).re : ℂ) := by
    apply Complex.ext <;> simp [a,Complex.mul_re,Complex.mul_im]
  have hgx : g x ∈ closedBall (0:ℂ) B := by
    change f x - a ∈ _
    rw [he,mem_closedBall_zero_iff,Complex.norm_real,Real.norm_eq_abs]
    exact hRe x hx
  have ha : ‖Complex.exp a‖ = 1 := by simp [a,Complex.norm_exp,Complex.mul_re]
  have hfg : Complex.exp ∘ f = Complex.exp a • (Complex.exp ∘ g) := by
    funext y
    change Complex.exp (f y) = Complex.exp a * Complex.exp (f y - a)
    rw [← Complex.exp_add, show a + (f y - a) = f y by abel]
  have hgexp : ContDiffWithinAt ℝ k (Complex.exp ∘ g) S x :=
    (hg.cexp x hx).of_le (by simp)
  rw [hfg,iteratedFDerivWithin_const_smul_apply (a := Complex.exp a) hgexp hS hx]
  simp only [norm_smul,ha,one_mul]
  have h := norm_iteratedFDerivWithin_comp_le (g := Complex.exp) Complex.contDiff_exp.contDiffOn hg
    (by simp : (k : ℕ∞ω) ≤ ∞) uniqueDiffOn_univ hS (mapsTo_univ _ _) hx (C := A) (D := D)
    (fun j hj ↦ hModel j (hj.trans hk) (g x) hgx)
    (fun j hj hjk ↦ by
      unfold g
      rw [iteratedFDerivWithin_sub_const_apply hj hS hx]
      exact (hDeriv j hj (hjk.trans hk) x hx).trans (by
        simpa only [pow_one] using pow_le_pow_right₀ hD hj))
  exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hk) hA)
    (pow_le_pow_right₀ hD hk) (pow_nonneg hD₀ _) (by positivity))

end GPFilament.StageResidual
