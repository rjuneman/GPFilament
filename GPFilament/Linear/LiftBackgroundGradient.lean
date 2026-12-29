/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftBackgroundDirections

/-! # A pointwise estimate for a derivative from its two chart derivatives -/

@[expose] public noncomputable section

open Set Metric Function
open scoped InnerProductSpace

namespace GPFilament.LiftBackground

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem ambient_gradient_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : ℝ → ℝ} {K : ℝ} {P : ℕ} {B : FilamentData}
    {μ : ℝ → ℝ² → ℝ → ℂ} {t s : ℝ} {y : ℝ²}
    (h : IsTubeBackground w K P B μ t) (hy : ‖y‖ < 8 * B.d / B.ε)
    {f : ℝ³ → E} (hf : DifferentiableAt ℝ f (B.point t s y))
    {A D : ℝ} (hA : ‖deriv (fun u ↦ f (B.point t u y)) s‖ ≤ A)
    (hD : ‖fderiv ℝ (fun z ↦ f (B.point t s z)) y‖ ≤ D) :
    ‖fderiv ℝ f (B.point t s y)‖ ≤ 2*K*B.ε*A + (2+2*K^3)*D := by
  let T := B.tangent t s
  let H := tangentScale B t s y
  let conn := frameConnection (B.e₁ · t) (B.e₂ · t) s
  let r := ‖y‖
  let N := B.normalVector t
  let dx := fderiv ℝ f (B.point t s y)
  let dy := fderiv ℝ (fun z ↦ f (B.point t s z)) y
  have ht := h.scales.2.2.2
  have he := h.positive.2.2.1
  have hd := h.positive.2.2.2
  have hK := h.positive.1.le.trans h.scales.1
  obtain ⟨hH,hHmax⟩ := tangentScale_bounds (s := s) h hy.le
  have hC := connection_le h s
  have hA₀ := (norm_nonneg _).trans hA
  have hD₀ := (norm_nonneg _).trans hD
  have hCur : 2*K*B.ε * (|conn| *r) ≤ 2*K^3 := by
    have hr : B.ε*r ≤ 8*B.d := by
      rw [mul_comm]
      exact (le_div_iff₀ he).mp hy.le
    calc
      _ = 2*K * (|conn| *(B.ε*r)) := by ring
      _ ≤ 2*K * (K^2/(8*B.d)*(8*B.d)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hC hr (by positivity) (by positivity)) (by positivity)
      _ = _ := by field_simp
  have hT : ‖dx T‖ ≤ 2*K*B.ε*A + (2*K^3)*D := by
    have H₁ : ‖dy (Exterior.quarterTurn y)‖ ≤ D*r := by
      refine (dy.le_opNorm _).trans ?_
      rw [show ‖Exterior.quarterTurn y‖ = r from Exterior.norm_quarterTurn y]
      exact mul_le_mul_of_nonneg_right hD (norm_nonneg _)
    let S := deriv (fun u ↦ f (B.point t u y)) s
    have H₂ : ‖S - conn • dy (Exterior.quarterTurn y)‖ ≤ A+|conn| * (D*r) := by
      refine (norm_sub_le _ _).trans (add_le_add hA ?_)
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left H₁ (abs_nonneg _)
    change ‖dx T‖ ≤ _
    rw [show dx T = H⁻¹ • (S - conn • dy (Exterior.quarterTurn y)) from
      deriv_tangent h.toIsMovingTube ht hH hf,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hH.le)]
    refine (mul_le_mul hHmax H₂ (norm_nonneg _) (by positivity)).trans ?_
    calc
      _ = 2*K*B.ε*A + (2*K*B.ε*(|conn| * r))*D := by ring
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right hCur hD₀) _
  refine dx.opNorm_le_bound (by positivity) fun u ↦ ?_
  let a := ⟪u,T⟫_ℝ
  let z : ℝ² := !₂[⟪u,B.e₁ s t⟫_ℝ,⟪u,B.e₂ s t⟫_ℝ]
  obtain ⟨hu,ha,hz⟩ := frame_split (s := s) h.toIsMovingTube ht u
  change u = a • T + N z s at hu
  change |a| ≤ ‖u‖ at ha
  change ‖z‖ ≤ 2*‖u‖ at hz
  have hN : dx (N z s) = dy z := deriv_normal h.toIsMovingTube ht hf z
  nth_rw 1 [hu]
  rw [map_add,map_smul,hN]
  have hEq : ‖a • dx T‖ + ‖dy z‖ ≤
      ‖u‖ * (2*K*B.ε*A+(2*K^3)*D) + D*(2*‖u‖) := by
    rw [norm_smul,Real.norm_eq_abs]
    exact add_le_add (mul_le_mul ha hT (norm_nonneg _) (norm_nonneg _))
      ((dy.le_opNorm _).trans (mul_le_mul hD hz (norm_nonneg _) hD₀))
  exact ((norm_add_le ..).trans hEq).trans_eq (by ring)

end GPFilament.LiftBackground
