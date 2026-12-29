/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.SymplecticEnergyTime
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Scalar estimates used in the coefficient energy bound -/

@[expose] public noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace GPFilament.SymplecticEnergy

open Moving
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem integral_inner_le_sqrt {f g : ℝ³ → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    |∫ x, ⟪f x,g x⟫_ℝ| ≤ √(∫ x, ‖f x‖^2) * √(∫ x, ‖g x‖^2) := by
  calc
    _ ≤ ∫ x, ‖f x‖*‖g x‖ := by
      have hi := hf.norm.integrable_mul hg.norm (q := (2 : ENNReal))
      change ‖∫ x, ⟪f x,g x⟫_ℝ‖ ≤ _
      refine norm_integral_le_of_norm_le (f := fun x ↦ ⟪f x,g x⟫_ℝ) hi ?_
      exact Filter.Eventually.of_forall (fun x ↦ by
        simpa only [Real.norm_eq_abs] using abs_real_inner_le_norm (f x) (g x))
    _ ≤ _ := by
      have H := integral_mul_norm_le_Lp_mul_Lq (p := 2) (q := 2)
        (by norm_num [Real.holderConjugate_iff]) (by simpa using hf) (by simpa using hg)
      simpa only [Real.sqrt_eq_rpow,Real.rpow_two] using H

theorem mul_sqrt_le_add {r U X : ℝ} (hU : 0 ≤ U) (hR : r^2 ≤ X) (hUX : U ≤ X) :
    r * √U ≤ X := by
  nlinarith only [sq_nonneg (r-√U),Real.sq_sqrt hU,hR,hUX]

theorem static_mixed_scalar {ε c ℓ A A' U X K : ℝ} (_hε : 0 ≤ ε) (_hℓ : 0 ≤ ℓ)
    (hεc : ε^2 ≤ c) (hsmall : ε^2*ℓ^3 ≤ 1) (hK : 1 ≤ K)
    (hA : 0 ≤ A) (hA' : 0 ≤ A') (hU : 0 ≤ U) (hUX : U ≤ X)
    (hca : c*A ≤ K*X) (hd : A' ≤ K*ℓ*X) :
    ε*(√A+ℓ*√A')*√U ≤ 2*K*X := by
  have hK0 : 0 ≤ K := by linarith
  have hX : 0 ≤ X := hU.trans hUX
  have hx : X ≤ K*X := le_mul_of_one_le_left hX hK
  have h₁ : (ε*√A)^2 ≤ K*X := by
    rw [mul_pow,Real.sq_sqrt hA]
    exact (mul_le_mul_of_nonneg_right hεc hA).trans hca
  have h₂ : (ε*ℓ*√A')^2 ≤ K*X := by
    rw [mul_pow,mul_pow,Real.sq_sqrt hA']
    calc
      _ ≤ ε^2*ℓ^2*(K*ℓ*X) := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = (ε^2*ℓ^3)*(K*X) := by ring
      _ ≤ _ := mul_le_of_le_one_left (mul_nonneg hK0 hX) hsmall
  have e₁ := mul_sqrt_le_add hU h₁ (hUX.trans hx)
  have e₂ := mul_sqrt_le_add hU h₂ (hUX.trans hx)
  linarith only [e₁,e₂,show ε*(√A+ℓ*√A')*√U = (ε*√A)*√U+(ε*ℓ*√A')*√U by ring]

theorem static_diag_scalar {ε c A D : ℝ} (hε : ε^2 ≤ c) (hA : 0 ≤ A) (hD : 0 ≤ D) :
    c*A + ε*√A*√D ≤ 2*c*A + D := by
  have h₁ : (ε*√A)^2 ≤ c*A := by
    rw [mul_pow,Real.sq_sqrt hA]
    exact mul_le_mul_of_nonneg_right hε hA
  have hc : 0 ≤ c := (sq_nonneg ε).trans hε
  nlinarith only [sq_nonneg (ε*√A-√D),Real.sq_sqrt hD,h₁,mul_nonneg hc hA,hD]

theorem long_scalar {ℓ A S X K : ℝ} (hℓ : 1 ≤ ℓ) (hK : 1 ≤ K)
    (hA : 0 ≤ A) (hS : 0 ≤ S) (hSX : S ≤ X) (hAX : A ≤ K*ℓ^2*X) :
    √A*√S ≤ K*ℓ*X := by
  have hX : 0 ≤ X := hS.trans hSX
  have hK0 : 0 ≤ K := by linarith
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hSq : (√A*√S)^2 ≤ (K*ℓ*X)^2 := by
    rw [mul_pow,Real.sq_sqrt hA,Real.sq_sqrt hS]
    calc
      _ ≤ (K*ℓ^2*X)*X := mul_le_mul hAX hSX hS (by positivity)
      _ = K*(ℓ*X)^2 := by ring
      _ ≤ K^2*(ℓ*X)^2 := mul_le_mul_of_nonneg_right
        (by rw [pow_two]; exact le_mul_of_one_le_right hK0 hK) (sq_nonneg _)
      _ = _ := by ring
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hSq

end GPFilament.SymplecticEnergy

end
