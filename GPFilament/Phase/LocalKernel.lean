/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.Kernel
public import GPFilament.Curve.FieldKernel

/-! # Exact algebraic subtraction for the spatial phase kernel -/

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace GPFilament.PhaseKernel

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The coefficient of the quadratic remainder in the inverse-cube law as a function
of the squared distance. It is smooth where both radii are positive. -/
def inverseCubeRemainder (r d : ℝ) : ℝ :=
  (3*r^3 + 6*r^2*d + 4*r*d^2 + 2*d^3) / (2*r^3*d^5*(r+d)^2)

theorem inv_cube_subtraction {r d : ℝ} (hr : 0 < r) (hd : 0 < d) :
    (r^3)⁻¹ = (d^3)⁻¹ - (3/2) * (r^2-d^2) * (d^5)⁻¹ +
      (r^2-d^2)^2 * inverseCubeRemainder r d := by
  unfold inverseCubeRemainder
  field_simp [hr.ne', hd.ne', (add_pos hr hd).ne']
  ring

/-- The order-four error in the expansion of the squared distance. Here `T,Q`
are the first and second spatial derivatives and `W` is the cubic Taylor coefficient. -/
def squaredDistanceError (h : ℝ) (Z T Q W : ℝ³) : ℝ :=
  (h^4/4) * ‖Q‖^2 + 2*h^3 * ⟪Z-h • T-(h^2/2) • Q,W⟫_ℝ + h^6 * ‖W‖^2

theorem squaredDistance_expansion (h : ℝ) (Z T Q W : ℝ³)
    (ht : ⟪Z,T⟫_ℝ = 0) (hTQ : ⟪T,Q⟫_ℝ = 0) :
    ‖Z-h • T-(h^2/2) • Q+h^3 • W‖^2 =
      ‖Z‖^2+h^2*‖T‖^2-h^2*⟪Z,Q⟫_ℝ+squaredDistanceError h Z T Q W := by
  rw [norm_add_sq_real, norm_sub_sq_real (Z-h • T),norm_sub_sq_real Z]
  simp only [squaredDistanceError, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inner_sub_left,
    real_inner_smul_left, real_inner_smul_right,ht,hTQ]
  ring

/-- The order-three part of the cross-product numerator. -/
def crossError (h : ℝ) (R T Q U W : ℝ³) : ℝ³ :=
  h^3 • Field.cross T W + h^4 • Field.cross Q W + h^2 • Field.cross U R

theorem cross_expansion (h : ℝ) (Z T Q U W : ℝ³) :
    let R := Z-h • T-(h^2/2) • Q+h^3 • W
    Field.cross (T+h • Q+h^2 • U) R =
      Field.cross T Z + h • Field.cross Q Z + (h^2/2) • Field.cross T Q + crossError h R T Q U W := by
  intro R
  rw [crossError]
  have hh : Field.cross (T+h • Q+h^2 • U) R =
      Field.cross T R + h • Field.cross Q R + h^2 • Field.cross U R := by
    rw [map_add Field.cross,map_add Field.cross,map_smul Field.cross,map_smul Field.cross]
    rfl
  rw [hh]
  have hQT := Field.cross_flip Q T
  have hex (v : ℝ³) : Field.cross v R = Field.cross v Z - h • Field.cross v T -
      (h^2/2) • Field.cross v Q + h^3 • Field.cross v W := by
    change Field.cross v (Z-h • T-(h^2/2) • Q+h^3 • W) = _
    rw [map_add,map_sub,map_sub,map_smul,map_smul,map_smul]
  rw [hex T, hex Q, Field.cross_self T, Field.cross_self Q, hQT]
  module

/-- Splits the kernel into the moving pole, the two curvature terms, an odd term
and products whose factors exhibit a bounded remainder. -/
theorem spatial_kernel_subtraction
    (h : ℝ) (Z T Q U W : ℝ³) {d : ℝ} (hd : 0 < d)
    (ht : ⟪Z,T⟫_ℝ = 0) (hTQ : ⟪T,Q⟫_ℝ = 0) (hd₂ : d^2 = ‖Z‖^2+h^2*‖T‖^2)
    (hR : 0 < ‖Z-h • T-(h^2/2) • Q+h^3 • W‖) :
    let R := Z-h • T-(h^2/2) • Q+h^3 • W
    let r := ‖R‖
    let A := Field.cross T Z
    let B := h • Field.cross Q Z + (h^2/2) • Field.cross T Q
    let C := (3/2) * h^2 * ⟪Z,Q⟫_ℝ * (d^5)⁻¹
    let D := squaredDistanceError h Z T Q W
    let Δ := r^2-d^2
    let J := Δ^2 * inverseCubeRemainder r d - (3/2) * D * (d^5)⁻¹
    (r^3)⁻¹ • Field.cross (T+h • Q+h^2 • U) R =
      (d^3)⁻¹ • (A+B) + C • A +
        ((r^3)⁻¹ • crossError h R T Q U W + (C+J) • B + J • A) := by
  intro R r A B C D Δ J
  have h₁ : Δ = -h^2*⟪Z,Q⟫_ℝ + D := by
    change ‖R‖^2-d^2 = _
    rw [squaredDistance_expansion h Z T Q W ht hTQ,hd₂]
    dsimp only [D]
    ring
  have h₂ : (r^3)⁻¹ = (d^3)⁻¹+C+J := by
    rw [inv_cube_subtraction hR hd]
    change (d^3)⁻¹ - (3/2) * Δ * (d^5)⁻¹ + Δ^2 * inverseCubeRemainder r d = _
    dsimp only [C,J]
    rw [h₁]
    ring
  have h₃ : Field.cross (T+h • Q+h^2 • U) R = A+B+crossError h R T Q U W := by
    rw [cross_expansion]
    dsimp only [A,B]
    abel
  rw [h₃,h₂]
  module

theorem inverseCubeRemainder_scale {e r d : ℝ} (he : 0 < e) (hr : 0 < r) (hd : 0 < d) :
    inverseCubeRemainder (e*r) (e*d) = (e^7)⁻¹ * inverseCubeRemainder r d := by
  unfold inverseCubeRemainder
  rw [← mul_add]
  field_simp [he.ne',hr.ne',hd.ne',(add_pos hr hd).ne']

/-- After division by the joint scale, the bounded remainder is a smooth expression
in the normalized pole and curvature coefficients. -/
def normalizedRemainder (e r d c Δ D : ℝ) (A B E : ℝ³) : ℝ³ :=
  let C := (3/2) * c * (d^5)⁻¹
  let J := Δ^2 * inverseCubeRemainder r d - (3/2) * D * (d^5)⁻¹
  (r^3)⁻¹ • E + (C+e*J) • B + J • A

theorem normalized_kernel_subtraction
    {e r d c Δ D : ℝ} (he : 0 < e) (hr : 0 < r) (hd : 0 < d) (A B E : ℝ³)
    (hΔ : (e*r)^2-(e*d)^2 = e^3*Δ) (hD : Δ = -c+e*D) :
    ((e*r)^3)⁻¹ • (e • A + e^2 • B + e^3 • E) =
      ((e*d)^3)⁻¹ • (e • A + e^2 • B) +
      ((3/2) * e^3 * c * ((e*d)^5)⁻¹) • (e • A) +
      normalizedRemainder e r d c Δ D A B E := by
  have H := inv_cube_subtraction (mul_pos he hr) (mul_pos he hd)
  rw [hΔ,inverseCubeRemainder_scale he hr hd] at H
  have J : ((e*r)^3)⁻¹ = ((e*d)^3)⁻¹ + ((3/2)*e^3*c*((e*d)^5)⁻¹) +
      e⁻¹ * (Δ^2*inverseCubeRemainder r d - (3/2)*D*(d^5)⁻¹) := by
    rw [H]
    rw [hD]
    field_simp [he.ne', hd.ne']
    ring
  unfold normalizedRemainder
  rw [smul_add,smul_smul,show ((e*r)^3)⁻¹ * e^3 = (r^3)⁻¹ by
    field_simp [he.ne',hr.ne']]
  rw [J]
  match_scalars
  all_goals field_simp [he.ne',hr.ne',hd.ne']
  ring

def normalizedOffset (e h : ℝ) (Z T Q W : ℝ³) : ℝ³ :=
  Z - h • T - (e*h^2/2) • Q + (e^2*h^3) • W

def normalizedModel (h : ℝ) (Z T : ℝ³) : ℝ := √(‖Z‖^2+h^2*‖T‖^2)

def normalizedLocalRemainder (e h : ℝ) (Z T Q U W : ℝ³) : ℝ³ :=
  let R := normalizedOffset e h Z T Q W
  let c := h^2 * ⟪Z,Q⟫_ℝ
  let D := (h^4/4) * ‖Q‖^2 +
    2*h^3*⟪Z - h • T - (e*h^2/2) • Q,W⟫_ℝ + (e^2*h^6) * ‖W‖^2
  let A := Field.cross T Z
  let B := h • Field.cross Q Z + (h^2/2) • Field.cross T Q
  let E := h^3 • Field.cross T W + (e*h^4) • Field.cross Q W + h^2 • Field.cross U R
  normalizedRemainder e ‖R‖ (normalizedModel h Z T) c (-c+e*D) D A B E

theorem normalized_local_kernel
    {e h : ℝ} (he : 0 < e) (Z T Q U W : ℝ³)
    (ht : ⟪Z,T⟫_ℝ = 0) (hTQ : ⟪T,Q⟫_ℝ = 0)
    (hd : 0 < normalizedModel h Z T)
    (hr : 0 < ‖normalizedOffset e h Z T Q W‖) :
    let R := e • Z-(e*h) • T-((e*h)^2/2) • Q+(e*h)^3 • W
    let d := e * normalizedModel h Z T
    let A := Field.cross T (e • Z)
    let B := (e*h) • Field.cross Q (e • Z) + ((e*h)^2/2) • Field.cross T Q
    (‖R‖^3)⁻¹ • Field.cross (T+(e*h) • Q+(e*h)^2 • U) R =
      (d^3)⁻¹ • (A+B) + ((3/2)*(e*h)^2 * ⟪e • Z,Q⟫_ℝ * (d^5)⁻¹) • A +
        normalizedLocalRemainder e h Z T Q U W := by
  intro R d A B
  let R₀ := normalizedOffset e h Z T Q W
  let c := h^2 * ⟪Z,Q⟫_ℝ
  let D := (h^4/4) * ‖Q‖^2 +
    2*h^3*⟪Z - h • T - (e*h^2/2) • Q,W⟫_ℝ + (e^2*h^6) * ‖W‖^2
  let A₀ := Field.cross T Z
  let B₀ := h • Field.cross Q Z + (h^2/2) • Field.cross T Q
  let E := h^3 • Field.cross T W + (e*h^4) • Field.cross Q W + h^2 • Field.cross U R₀
  have hR : R = e • R₀ := by
    change e • Z-(e*h) • T-((e*h)^2/2) • Q+(e*h)^3 • W =
      e • (Z - h • T - (e*h^2/2) • Q + (e^2*h^3) • W)
    module
  have hnorm : ‖R‖ = e * ‖R₀‖ := by rw [hR,norm_smul,Real.norm_of_nonneg he.le]
  have hA : A = e • A₀ := map_smul (Field.cross T) e Z
  have hB : B = e^2 • B₀ := by
    change (e*h) • Field.cross Q (e • Z) + ((e*h)^2/2) • Field.cross T Q = _
    rw [map_smul]
    dsimp only [B₀]
    module
  have hE : crossError (e*h) R T Q U W = e^3 • E := by
    unfold crossError
    rw [hR,map_smul]
    dsimp only [E]
    module
  have hnum : Field.cross (T+(e*h) • Q+(e*h)^2 • U) R = e • A₀+e^2 • B₀+e^3 • E := by
    calc
      _ = A+B+crossError (e*h) R T Q U W := by
        have hh := cross_expansion (e*h) (e • Z) T Q U W
        dsimp only at hh
        rw [hh]
        dsimp only [A,B]
        abel
      _ = _ := by rw [hA,hB,hE]
  have hd₂ : d^2 = ‖e • Z‖^2+(e*h)^2*‖T‖^2 := by
    change (e*normalizedModel h Z T)^2 = _
    rw [mul_pow,normalizedModel,Real.sq_sqrt (by positivity),norm_smul,Real.norm_of_nonneg he.le]
    ring
  have heD : squaredDistanceError (e*h) (e • Z) T Q W = e^4 * D := by
    unfold squaredDistanceError
    rw [show e • Z-(e*h) • T-((e*h)^2/2) • Q = e • (Z-h • T-(e*h^2/2) • Q) by module,
      real_inner_smul_left]
    dsimp only [D]
    ring
  have hDelta : (e*‖R₀‖)^2-d^2 = e^3*(-c+e*D) := by
    rw [← hnorm,hd₂]
    change ‖e • Z-(e*h) • T-((e*h)^2/2) • Q+(e*h)^3 • W‖^2 - _ = _
    rw [squaredDistance_expansion _ _ _ _ _ (by rw [real_inner_smul_left,ht,mul_zero])
      hTQ,heD,real_inner_smul_left]
    dsimp only [c]
    ring
  rw [hnum,hnorm,hA,hB,real_inner_smul_left]
  have hh : (3/2)*(e*h)^2*(e*⟪Z,Q⟫_ℝ)*(d^5)⁻¹ = (3/2)*e^3*c*(d^5)⁻¹ := by
    dsimp only [c]
    ring
  rw [hh]
  exact normalized_kernel_subtraction he hr hd A₀ B₀ E hDelta rfl

end GPFilament.PhaseKernel

end
