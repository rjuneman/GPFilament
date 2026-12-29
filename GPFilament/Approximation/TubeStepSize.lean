/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.TubeStepCoordinates

/-! # Common polynomial bounds for the sizes in one tube step -/

@[expose] public noncomputable section

open scoped Real

namespace GPFilament.TubeStep

def PolynomialBound (f : ℝ → ℝ) : Prop :=
  ∃ (C : ℝ) (p : ℕ), 0 ≤ C ∧ ∀ g ≥ 1, 0 ≤ f g ∧ f g ≤ C*g^p

namespace PolynomialBound

theorem const {C : ℝ} (hC : 0 ≤ C) : PolynomialBound (fun _ ↦ C) :=
  ⟨C,0,hC,fun _ _ ↦ ⟨hC,by simp⟩⟩

theorem id : PolynomialBound (fun g ↦ g) :=
  ⟨1,1,zero_le_one,fun g hg ↦ ⟨zero_le_one.trans hg,by simp⟩⟩

theorem add {f g : ℝ → ℝ} (hf : PolynomialBound f) (hg : PolynomialBound g) :
    PolynomialBound (fun x ↦ f x + g x) := by
  obtain ⟨C,p,hC,HF⟩ := hf
  obtain ⟨D,q,hD,HG⟩ := hg
  refine ⟨C+D,max p q,add_nonneg hC hD,fun x hx ↦ ?_⟩
  have H := HF x hx
  have I := HG x hx
  rw [add_mul]
  exact ⟨add_nonneg H.1 I.1,add_le_add
    (H.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (le_max_left _ _)) hC))
    (I.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (le_max_right _ _)) hD))⟩

theorem mul {f g : ℝ → ℝ} (hf : PolynomialBound f) (hg : PolynomialBound g) :
    PolynomialBound (fun x ↦ f x * g x) := by
  obtain ⟨C,p,hC,HF⟩ := hf
  obtain ⟨D,q,hD,HG⟩ := hg
  refine ⟨C*D,p+q,mul_nonneg hC hD,fun x hx ↦ ?_⟩
  have H := HF x hx
  have I := HG x hx
  refine ⟨mul_nonneg H.1 I.1,(mul_le_mul H.2 I.2 I.1 (H.1.trans H.2)).trans_eq ?_⟩
  rw [pow_add]
  ring

theorem pow {f : ℝ → ℝ} (hf : PolynomialBound f) (n : ℕ) :
    PolynomialBound (fun x ↦ f x^n) := by
  obtain ⟨C,p,hC,HF⟩ := hf
  refine ⟨C^n,p*n,pow_nonneg hC _,fun x hx ↦ ?_⟩
  have H := HF x hx
  exact ⟨pow_nonneg H.1 _,(pow_le_pow_left₀ H.1 H.2 n).trans_eq (by rw [mul_pow,pow_mul])⟩

theorem nonneg {f : ℝ → ℝ} (hf : PolynomialBound f) {x : ℝ} (hx : 1 ≤ x) : 0 ≤ f x := by
  obtain ⟨_,_,_,H⟩ := hf
  exact (H x hx).1

end PolynomialBound

end GPFilament.TubeStep
