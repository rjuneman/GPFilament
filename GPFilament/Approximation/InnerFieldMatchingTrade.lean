/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerFieldExteriorSymbol

/-! # The stage-scale estimate on the support of a matching error -/

@[expose] public noncomputable section

open Set Metric Function

namespace GPFilament.InnerField

open WaveResidual SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {P F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem matching_trade {n : ℕ} {S : Set P} {D : Set ℝ²} {ε R G A p : ℝ} {f : P → ℝ² → F}
    (hD : IsOpen D) (hε : 0 < ε) (hR : 0 < R) (hG : 1 ≤ G)
    (hAnn : 1 ≤ G*ε*R) (hA : 0 ≤ A) (hf : IsSymbol n (ε*A) (p-1) S D f)
    (hf₀ : ∀ v ∈ S, ∀ y ∈ D, ‖y‖ < 7/16*R → f v y = 0) :
    IsSymbol n (4*A*ε^2*G) p S D f := by
  let U := D ∩ {y : ℝ² | ‖y‖ < 7/16*R}
  let V := D ∩ {y : ℝ² | R/4 < ‖y‖}
  have hU : IsOpen U := hD.inter (isOpen_lt continuous_norm continuous_const)
  have hV : IsOpen V := hD.inter (isOpen_lt continuous_const continuous_norm)
  have hCov : D ⊆ U ∪ V := by
    intro y hy
    by_cases h : ‖y‖ < 7/16*R
    · exact Or.inl ⟨hy,h⟩
    · exact Or.inr ⟨hy,show R/4 < ‖y‖ from by linarith [le_of_not_gt h]⟩
  have H := (Envelope.ofSymbol hf).restrict hV (fun _ hz ↦ hz.1)
  have HV : IsSymbol n (4*A*ε^2*G) p S V f := Envelope.toSymbol (H.mono (by
    intro y hy
    have H₁ : 1 ≤ (4*ε*G)*scale y := calc
      _ ≤ G*ε*R := hAnn
      _ ≤ (G*ε)*(4*scale y) :=
        mul_le_mul_of_nonneg_left (by unfold scale; linarith [show R/4 < ‖y‖ from hy.2]) (by positivity)
      _ = _ := by ring
    have h₁ : (scale y)⁻¹ ≤ 4*ε*G := (inv_le_iff_one_le_mul₀ (scale_pos y)).mpr H₁
    rw [Real.rpow_sub (scale_pos y),Real.rpow_one,div_eq_mul_inv]
    calc
      _ = ε*A*(scale y)⁻¹*scale y^p := by ring
      _ ≤ (ε*A*(4*ε*G))*scale y^p :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (by positivity)) (by positivity [scale_pos y])
      _ = _ := by ring))
  have HU : IsSymbol n (4*A*ε^2*G) p S U f := by
    have H := (Envelope.const (Q := P) (m := n) (S := S) (D := U) (0:F)).congr (g := f)
      (fun z hz ↦ (hf₀ z.1 hz.1 z.2 hz.2.1 hz.2.2).symm)
    exact Envelope.toSymbol (H.mono (by intro y hy; rw [norm_zero]; positivity [scale_pos y]))
  exact restrict_normal (union_normal HU HV hU hV) hD hCov

theorem matching_trade_plain {n : ℕ} {S : Set P} {D : Set ℝ²} {ε R G A p : ℝ} {f : P → ℝ² → F}
    (hD : IsOpen D) (hε : 0 < ε) (hR : 0 < R) (hG : 1 ≤ G)
    (hAnn : 1 ≤ G*ε*R) (hA : 0 ≤ A) (hf : IsSymbol n A (p-1) S D f)
    (hf₀ : ∀ v ∈ S, ∀ y ∈ D, ‖y‖ < 7/16*R → f v y = 0) :
    IsSymbol n (4*A*ε*G) p S D f := by
  have H : IsSymbol n (ε*(A/ε)) (p-1) S D f := by
    rwa [mul_comm ε,div_mul_cancel₀ _ hε.ne']
  refine (matching_trade hD hε hR hG hAnn (div_nonneg hA hε.le) H hf₀).mono le_rfl ?_
  apply le_of_eq
  field_simp [hε.ne']

theorem lower_symbol_order {n : ℕ} {S : Set P} {D : Set ℝ²} {A p q : ℝ} {f : P → ℝ² → F}
    (hA : 0 ≤ A) (hp : q ≤ p) {ε : ℝ} (hε : 0 < ε)
    (hD : ∀ y ∈ D, ε * scale y ≤ 2)
    (hf : IsSymbol n A p S D f) :
    IsSymbol n (A*(2/ε)^(p-q)) q S D f := by
  refine Envelope.toSymbol ((Envelope.ofSymbol hf).mono ?_)
  intro y hy
  have H : scale y ≤ 2/ε := (le_div_iff₀ hε).mpr (by rw [mul_comm (scale y) ε]; exact hD y hy)
  have he : p = (p-q)+q := by ring
  nth_rw 1 [he]
  rw [Real.rpow_add (scale_pos y),← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (scale_pos y).le H (sub_nonneg.mpr hp)) hA)
    (Real.rpow_nonneg (scale_pos y).le q)

end GPFilament.InnerField
