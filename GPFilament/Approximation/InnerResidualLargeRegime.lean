/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerFieldGlobalSymbols

/-! # Converting the coarse field bound when the inflated stage scale is large -/

@[expose] public noncomputable section

open Set Metric Function

namespace GPFilament.InnerField

open WaveResidual SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem large_regime_field_bound {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {w : ℝ → ℝ} {K : Set P} {n : ℕ} {ε R H A : ℝ} {f : P → ℝ² → ℂ}
    (hε : 0 < ε) (hε' : ε ≤ 1) (hR : 0 < R) (hεR : ε*R ≤ 1) (hH : 1 ≤ ε*H)
    (hA : 0 ≤ A) (hf : IsFieldSymbol w n A 0 0 K R f) :
    IsFieldSymbol w n (4*A*ε^2*H^4) (-2) 0 K R f := by
  have hH₀ : 0 ≤ H := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos hε.le h.le]
  have hH' : 1 ≤ H := hH.trans (mul_le_of_le_one_left hH₀ hε')
  have hR' : R ≤ H := (mul_le_mul_iff_right₀ hε).mp (hεR.trans hH)
  have he : 1 ≤ ε^2*H^2 := by rw [← mul_pow]; exact one_le_pow₀ hH
  have hBound : A ≤ 4*A*ε^2*H^4 := by
    calc
      _ ≤ A*(ε^2*H^2) := le_mul_of_one_le_right hA he
      _ ≤ (4*H^2)*(A*(ε^2*H^2)) := le_mul_of_one_le_left (by positivity)
        (by nlinarith [one_le_pow₀ hH' (n := 2)])
      _ = _ := by ring
  refine ⟨hf.core.mono le_rfl hBound,?_,hf.amplitude.mono le_rfl hBound⟩
  have H' := hf.phase.weaken (p' := -2) hA hR.le
    (fun y hy ↦ mem_ball_zero_iff.mpr hy.2)
  refine H'.mono le_rfl ?_
  rw [show max (0 - -2) 0 = (2:ℝ) by norm_num,Real.rpow_two]
  calc
    _ ≤ A*(2*H)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) 2) hA
    _ ≤ (A*(2*H)^2)*(ε^2*H^2) := le_mul_of_one_le_right (by positivity) he
    _ = _ := by ring

end GPFilament.InnerField
