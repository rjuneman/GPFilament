/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Module

open Set

noncomputable section

namespace GPFilament.Prelim

local notation "∞ₛ" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- Weights for the smooth extension of a function across an end point of its interval. -/
public structure IsExtensionWeight (a : ℕ → ℝ) : Prop where
  summable : ∀ k : ℕ, Summable fun j => |a j| * (2 ^ j) ^ k
  tsum_eq_one : ∀ k : ℕ, ∑' j, a j * (-2 ^ j) ^ k = 1

/-- The extension of `f` from `[s₁, s₂]` to the line with the weights `a` and the cutoff `χ`. -/
@[expose] public def timeExtend {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (a : ℕ → ℝ) (χ : ℝ → ℝ)
    (s₁ s₂ : ℝ) (f : ℝ → F) (t : ℝ) : F :=
  if t < s₁ then ∑' j, (a j * χ (2 ^ j * (s₁ - t))) • f (s₁ + 2 ^ j * (s₁ - t))
  else if t ≤ s₂ then f t
  else ∑' j, (a j * χ (2 ^ j * (t - s₂))) • f (s₂ - 2 ^ j * (t - s₂))

/-- A cutoff that is one near zero and vanishes from `η` on. -/
public structure IsEndCutoff (η : ℝ) (χ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ₛ χ
  eq_one : ∀ x ≤ η / 2, χ x = 1
  eq_zero : ∀ x, η ≤ x → χ x = 0

public theorem timeExtend_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a : ℕ → ℝ} {χ : ℝ → ℝ}
    {s₁ s₂ η : ℝ} (hη : 0 < η) (hχ : IsEndCutoff η χ) (f : ℝ → F) :
    (∀ t ∈ Icc s₁ s₂, timeExtend a χ s₁ s₂ f t = f t) ∧
      ∀ t, t ≤ s₁ - η ∨ (s₁ ≤ s₂ ∧ s₂ + η ≤ t) → timeExtend a χ s₁ s₂ f t = 0 := by
  constructor
  · intro t ht
    rw [timeExtend, ite_eq_right (not_lt.mpr ht.1), ite_eq_left ht.2]
  · intro t ht
    have hpow (j : ℕ) : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
    rcases ht with ht | ⟨hs,ht⟩
    · have hp (j : ℕ) : η ≤ 2^j*(s₁-t) :=
        (show η ≤ s₁-t by linarith).trans (le_mul_of_one_le_left (by linarith) (hpow j))
      simp only [timeExtend, ite_eq_left (show t < s₁ by linarith), hχ.eq_zero _ (hp _), mul_zero, zero_smul, tsum_zero]
    · have hp (j : ℕ) : η ≤ 2^j*(t-s₂) :=
        (show η ≤ t-s₂ by linarith).trans (le_mul_of_one_le_left (by linarith) (hpow j))
      simp only [timeExtend, ite_eq_right (show ¬t < s₁ by linarith), ite_eq_right (show ¬t ≤ s₂ by linarith),
        hχ.eq_zero _ (hp _), mul_zero, zero_smul, tsum_zero]

end GPFilament.Prelim
