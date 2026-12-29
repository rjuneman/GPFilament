/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.NormalTaylor
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Quadratic Taylor polynomials of the normal kernel coefficients -/

@[expose] public section

open Set Filter Function
open scoped Topology ContDiff InnerProductSpace Interval Matrix

set_option autoImplicit false

noncomputable section

namespace GPFilament.NormalKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {L lam a : ℝ} {Γ e₁ e₂ : ℝ → ℝ³}

private theorem offsetInner {f g : ℝ → ℝ³} {x dx ddx y dy ddy : ℝ³}
    (hf : OffsetJet f x dx ddx) (hg : OffsetJet g y dy ddy) :
    OffsetJet (fun h => ⟪f h, g h⟫_ℝ) ⟪x, y⟫_ℝ (⟪dx, y⟫_ℝ + ⟪x, dy⟫_ℝ)
      (⟪ddx, y⟫_ℝ + 2 * ⟪dx, dy⟫_ℝ + ⟪x, ddy⟫_ℝ) := hf.bilinear hg (innerSL ℝ)

theorem framedData_inversePower_jet (F : IsFramedLoop L lam a Γ e₁ e₂) (s : ℝ) (j : ℕ) :
    let k := normalCurvature lam Γ e₁ e₂ s
    OffsetJet (fun h => inversePower (framedData lam a s Γ e₁ e₂ h) j) 1 0
      ((j : ℝ) * lam^2 * ‖k‖^2 / 12) := by
  let k := normalCurvature lam Γ e₁ e₂ s
  let dk := deriv (parallelCurvature lam a s Γ e₁ e₂) 0
  let T := framedTangent lam Γ s
  let E := columns (e₁ s) (e₂ s)
  let d := framedData lam a s Γ e₁ e₂
  let Q (h : ℝ) := (d h).chord
  have ho (v : ℝ²) : ⟪E v, T⟫_ℝ = 0 := (F.framed.normal_coeffs s v).1
  have ho' (v : ℝ²) : ⟪T, E v⟫_ℝ = 0 := (real_inner_comm (E v) T).trans (ho v)
  have hn : ‖E k‖ = ‖k‖ := F.framed.normal_norm s k
  have hT : ‖T‖ = 1 := F.framed.norm_tangent s
  have hq : OffsetJet Q T ((lam / 2) • E k)
      ((lam / 3) • E dk - (lam^2 * ‖k‖^2 / 3) • T) := framedData_chord_jet F s
  have hN : OffsetJet (fun h => ‖Q h‖^2) 1 0 (-(lam^2 * ‖k‖^2 / 6)) := by
    have hd := offsetInner hq hq
    simp only [real_inner_self_eq_norm_sq, hT, one_pow,
      inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      ho, ho', mul_zero, add_zero, zero_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hn] at hd
    convert hd using 1
    ring
  let p : ℝ := -(j : ℝ) / 2
  have hc : ContDiffAt ℝ 2 (fun t : ℝ => t ^ p) 1 := Real.contDiffAt_rpow_const_of_ne one_ne_zero
  have he (h : ℝ) : (‖Q h‖^2 : ℝ) ^ p = inversePower (d h) j := by
    rw [inversePower]
    change (‖Q h‖^2 : ℝ)^p = (‖Q h‖^j)⁻¹
    rw [← Real.rpow_natCast_mul (norm_nonneg _) 2, ← Real.rpow_natCast (‖Q h‖) j,
      ← Real.rpow_neg (norm_nonneg _) (j : ℝ)]
    congr 1
    dsimp [p]
    ring
  have hb : deriv (fun t : ℝ => t ^ p) 1 = p := by
    simpa only [Real.one_rpow, mul_one] using (Real.hasDerivAt_rpow_const (x := 1) (p := p) (Or.inl one_ne_zero)).deriv
  have hj := hN.comp_stationary hc
  rw [Real.one_rpow, hb, smul_eq_mul] at hj
  simp_rw [he] at hj
  change OffsetJet (fun h => inversePower (d h) j) 1 0 ((j : ℝ) * lam ^ 2 * ‖k‖ ^ 2 / 12)
  convert hj using 1
  dsimp [p]
  ring

private def projectCross (p : ℝ³ →L[ℝ] ℝ²) : ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ² :=
  ((ContinuousLinearMap.compL ℝ ℝ³ ℝ³ ℝ²) p).comp Field.cross

private theorem projectCross_apply (p : ℝ³ →L[ℝ] ℝ²) (u v : ℝ³) :
    projectCross p u v = p (Field.cross u v) := rfl

private theorem normal_inner (F : IsFramedCurve lam Γ e₁ e₂) (s : ℝ) (u v : ℝ²) :
    ⟪columns (e₁ s) (e₂ s) u, columns (e₁ s) (e₂ s) v⟫_ℝ = ⟪u, v⟫_ℝ := by
  rw [columns_apply (e₁ s) (e₂ s) v, inner_add_right, real_inner_smul_right, real_inner_smul_right, columns_apply,
    (F.normal_coeffs s u).2.1, (F.normal_coeffs s u).2.2, innerPlane]
  ring

section Projected

variable (F : IsFramedLoop L lam a Γ e₁ e₂) (s : ℝ)

local notation "D" => framedData lam a s Γ e₁ e₂
local notation "T" => framedTangent lam Γ s
local notation "E" => columns (e₁ s) (e₂ s)
local notation "k" => normalCurvature lam Γ e₁ e₂ s
local notation "dk" => deriv (parallelCurvature lam a s Γ e₁ e₂) 0
local notation "P" => readComponents (e₁ s) (e₂ s)

include F in
private theorem projectCross_tangent_normal (u : ℝ²) : projectCross P T (E u) = rotR u := by
  rw [projectCross_apply, cross_tangent_columns F.framed, readComponents_columns F.framed]

include F in
private theorem projectCross_normal_tangent (u : ℝ²) : projectCross P (E u) T = -rotR u := by
  rw [projectCross_apply, Field.cross_flip (E u) T, map_neg, cross_tangent_columns F.framed,
    readComponents_columns F.framed]

include F in
private theorem projectCross_normal_normal (u v : ℝ²) : projectCross P (E u) (E v) = 0 := by
  rw [projectCross_apply, cross_columns F.framed, map_smul, readComponents_tangent F.framed, smul_zero]

private theorem projectCross_tangent_tangent : projectCross P T T = 0 := by
  rw [projectCross_apply, Field.cross_self, map_zero]

private theorem projectCross_smul_left (r : ℝ) (u v : ℝ³) :
    projectCross P (r • u) v = r • projectCross P u v := by rw [map_smul]; rfl

private theorem projectCross_sub_left (u v w : ℝ³) :
    projectCross P (u - v) w = projectCross P u w - projectCross P v w := by rw [map_sub]; rfl

private theorem clm_smul_apply (r : ℝ) (A : ℝ³ →L[ℝ] ℝ²) (u : ℝ³) : (r • A) u = r • A u := rfl

private theorem clm_sub_apply (A B : ℝ³ →L[ℝ] ℝ²) (u : ℝ³) : (A - B) u = A u - B u := rfl

include F in
private theorem shiftedNormalCross_jet (v : ℝ²) :
    OffsetJet (fun h => projectCross P (D h).tangentShift (parallelFrame e₁ e₂ a s h v))
      (rotR v) 0 ((lam^2 * ⟪k, v⟫_ℝ) • rotR k - (lam^2 * ‖k‖^2) • rotR v) := by
  have hd := (framedData_tangent_jet F s).bilinear (framedData_frame_jet F s v) (projectCross P)
  simp only [clm_sub_apply, clm_smul_apply, map_sub, map_smul,
    projectCross_tangent_normal F, projectCross_normal_tangent F, projectCross_normal_normal F,
    projectCross_tangent_tangent s, smul_zero, zero_add, zero_sub, smul_smul, smul_neg] at hd
  convert hd using 1
  module

include F in
private theorem baseNormalCross_jet (v : ℝ²) :
    OffsetJet (fun h => projectCross P (D h).tangentShift (E v))
      (rotR v) 0 (-(lam^2 * ‖k‖^2) • rotR v) := by
  simpa only [projectCross_sub_left, projectCross_smul_left, map_zero, add_zero,
    projectCross_tangent_normal F, projectCross_normal_normal F, smul_zero, zero_add,
    sub_zero, zero_sub, neg_smul] using (framedData_tangent_jet F s).bilinear
      (OffsetJet.const (E v)) (projectCross P)

include F in
private theorem crossChord_jet : OffsetJet (fun h => crossChord (D h)) 0
    (-(lam / 2) • rotR k) (-(2 * lam / 3) • rotR dk) := by
  have hd := (framedData_tangent_jet F s).bilinear (framedData_chord_jet F s) (projectCross P)
  change OffsetJet (fun h => crossChord (D h)) _ _ _ at hd
  simp only [clm_sub_apply, clm_smul_apply, map_sub, map_smul,
    projectCross_tangent_normal F, projectCross_normal_tangent F, projectCross_normal_normal F,
    projectCross_tangent_tangent s, smul_zero, sub_zero, smul_neg] at hd
  convert hd using 1 <;> module

include F in
private theorem innerChord_shiftedFrame_jet (v : ℝ²) :
    ∃ c : ℝ, OffsetJet (fun h => ⟪(D h).chord, (D h).frameShift v⟫_ℝ)
      0 (-(lam / 2) * ⟪k, v⟫_ℝ) c := by
  have hd := offsetInner (framedData_chord_jet F s) (framedData_frame_jet F s v)
  have ho : ⟪T, E v⟫_ℝ = 0 := (real_inner_comm (E v) T).trans (F.framed.normal_coeffs s v).1
  have ht : ‖T‖ = 1 := F.framed.norm_tangent s
  simp only [real_inner_smul_left, real_inner_smul_right, ho, normal_inner F.framed,
    real_inner_self_eq_norm_sq, ht, one_pow, mul_one] at hd
  rw [show lam / 2 * ⟪k, v⟫_ℝ + -(lam * ⟪k, v⟫_ℝ) = -(lam / 2) * ⟪k, v⟫_ℝ by ring] at hd
  exact ⟨_, hd⟩

include F in
private theorem innerChord_baseFrame_jet (v : ℝ²) :
    ∃ c : ℝ, OffsetJet (fun h => ⟪(D h).chord, E v⟫_ℝ) 0 ((lam / 2) * ⟪k, v⟫_ℝ) c := by
  have hd := offsetInner (framedData_chord_jet F s) (OffsetJet.const (E v))
  have ho : ⟪T, E v⟫_ℝ = 0 := (real_inner_comm (E v) T).trans (F.framed.normal_coeffs s v).1
  simp only [real_inner_smul_left, ho, normal_inner F.framed, inner_zero_right, add_zero, mul_zero] at hd
  exact ⟨_, hd⟩

include F in
private theorem radialPart_jet {g : ℝ → ℝ} {d₁ d₂ : ℝ} (hg : OffsetJet g 0 d₁ d₂) :
    OffsetJet (fun h => (3 * g h * inversePower (D h) 5) • crossChord (D h)) 0 0
      ((-3 * d₁ * lam) • rotR k) := by
  have hd := (((OffsetJet.const (3 : ℝ)).mul hg).mul (framedData_inversePower_jet F s 5)).smul
    (crossChord_jet F s)
  simp only [zero_mul, mul_zero, zero_add, add_zero, mul_one, zero_smul, smul_zero, smul_smul] at hd
  convert hd using 1
  module

include F in
/-- The shifted-normal coefficient has quadratic coefficient `Jkkᵀ/4 + 3|k|²J/8` in the arclength offset. -/
theorem framedData_coeffB_jet (v : ℝ²) : OffsetJet (fun h => coeffB (D h) v) (-rotR v) 0
    ((lam^2 * ⟪k, v⟫_ℝ / 2) • rotR k + (3 / 4 * lam^2 * ‖k‖^2) • rotR v) := by
  obtain ⟨c, hc⟩ := innerChord_shiftedFrame_jet F s v
  have hP := (framedData_inversePower_jet F s 3).smul (shiftedNormalCross_jet F s v)
  have hneg := hP.map ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ²)
  have hb := hneg.add (radialPart_jet F s hc)
  have hz (u : ℝ²) : ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ²) u = -u := neg_one_smul ℝ u
  simp only [hz, zero_smul, smul_zero, one_smul, add_zero, neg_zero] at hb
  convert hb using 1
  · funext h
    simp only [coeffB, framedData, projectCross_apply, neg_smul]
  · module

include F in
/-- The base-normal coefficient has quadratic coefficient `3Jkkᵀ/4 - 3|k|²J/8` in the arclength offset. -/
theorem framedData_coeffC_jet (v : ℝ²) : OffsetJet (fun h => coeffC (D h) v) (rotR v) 0
    ((3 / 2 * lam^2 * ⟪k, v⟫_ℝ) • rotR k - (3 / 4 * lam^2 * ‖k‖^2) • rotR v) := by
  obtain ⟨c, hc⟩ := innerChord_baseFrame_jet F s v
  have hP := (framedData_inversePower_jet F s 3).smul (baseNormalCross_jet F s v)
  have hneg := (radialPart_jet F s hc).map ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ²)
  have hb := hP.add hneg
  have hz (u : ℝ²) : ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ²) u = -u := neg_one_smul ℝ u
  simp only [hz, sub_eq_add_neg, zero_smul, smul_zero, one_smul, add_zero, neg_zero] at hb ⊢
  convert hb using 1
  · funext h
    simp only [coeffC, framedData, projectCross_apply, sub_eq_add_neg]
  · module

include F in
private theorem innerChord_shiftedTangent_jet :
    ∃ c : ℝ, OffsetJet (fun h => ⟪(D h).chord, (D h).tangentShift⟫_ℝ) 1 0 c := by
  have hd := offsetInner (framedData_chord_jet F s) (framedData_tangent_jet F s)
  have ho : ⟪E k, T⟫_ℝ = 0 := (F.framed.normal_coeffs s k).1
  have ho' : ⟪T, E k⟫_ℝ = 0 := (real_inner_comm (E k) T).trans ho
  have hn : ‖T‖ = 1 := F.framed.norm_tangent s
  simp only [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    ho, ho', hn, one_pow, mul_zero, add_zero] at hd
  exact ⟨_, hd⟩

include F in
private theorem innerChord_baseTangent_jet :
    ∃ c : ℝ, OffsetJet (fun h => ⟪(D h).chord, T⟫_ℝ) 1 0 c := by
  have hd := offsetInner (framedData_chord_jet F s) (OffsetJet.const T)
  have ho : ⟪E k, T⟫_ℝ = 0 := (F.framed.normal_coeffs s k).1
  have hn : ‖T‖ = 1 := F.framed.norm_tangent s
  simp only [real_inner_smul_left, real_inner_self_eq_norm_sq, ho, hn, one_pow,
    mul_zero, inner_zero_right, add_zero] at hd
  exact ⟨_, hd⟩

include F in
private theorem radialTangent_jet {g : ℝ → ℝ} {d₂ : ℝ} (hg : OffsetJet g 1 0 d₂) :
    OffsetJet (fun h => (3 * g h * inversePower (D h) 5) • crossChord (D h)) 0
      (-(3 * lam / 2) • rotR k) (-(2 * lam) • rotR dk) := by
  have hd := (((OffsetJet.const (3 : ℝ)).mul hg).mul (framedData_inversePower_jet F s 5)).smul
    (crossChord_jet F s)
  simp only [zero_mul, mul_zero, zero_add, add_zero, mul_one, zero_smul, smul_zero, smul_smul] at hd
  convert hd using 1 <;> module

include F in
private theorem projectedTangentCross_jet : OffsetJet (fun h => projectCross P (D h).tangentShift T) 0
    (-lam • rotR k) (-lam • rotR dk) := by
  have hd := (framedData_tangent_jet F s).bilinear (OffsetJet.const T) (projectCross P)
  simp only [clm_sub_apply, clm_smul_apply, map_sub, map_smul,
    projectCross_normal_tangent F, projectCross_tangent_tangent s, map_zero,
    smul_zero, add_zero, sub_zero, smul_neg] at hd
  simpa only [neg_smul] using hd

include F in
/-- The tangential coefficient on the base value of the lift. -/
theorem framedData_coeffE_jet : OffsetJet (fun h => coeffE (D h)) 0
    ((lam / 2) • rotR k) (lam • rotR dk) := by
  obtain ⟨c, hc⟩ := innerChord_baseTangent_jet F s
  have hP := (framedData_inversePower_jet F s 3).smul (projectedTangentCross_jet F s)
  have hneg := (radialTangent_jet F s hc).map ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ²)
  have hb := hP.add hneg
  have hz (u : ℝ²) : ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ²) u = -u := neg_one_smul ℝ u
  simp only [hz, smul_zero, one_smul, add_zero, zero_add, neg_zero] at hb
  convert hb using 1
  · funext h
    simp only [coeffE, framedData, projectCross_apply, sub_eq_add_neg]
  · module
  · module

include F in
private theorem shiftedCurvature_jet : ∃ c : ℝ³,
    OffsetJet (fun h => (D h).frameShift (D h).curvatureShift) (E k)
      (E dk - (lam * ‖k‖^2) • T) c := by
  let t (h : ℝ) := (D h).tangentShift
  let x (h : ℝ) := (D h).frameShift (D h).curvatureShift
  have hxt : x = lam⁻¹ • deriv t := by
    funext h
    change x h = lam⁻¹ • deriv t h
    rw [(framedData_tangent_hasDerivAt F.framed a s h).deriv, smul_smul, inv_mul_cancel₀ F.framed.pos.ne', one_smul]
    rfl
  have ht := framedData_tangent_jet F s
  have hx₀ : x 0 = E k := by
    rw [hxt]
    change lam⁻¹ • deriv t 0 = _
    rw [ht.first.deriv, smul_smul, inv_mul_cancel₀ F.framed.pos.ne', one_smul]
  have hx' := ht.second.const_smul lam⁻¹
  change HasDerivAt (lam⁻¹ • deriv t) _ 0 at hx'
  rw [← hxt, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ F.framed.pos.ne', one_smul] at hx'
  have hx₁ : HasDerivAt x (E dk - (lam * ‖k‖^2) • T) 0 := by
    convert hx' using 2
    match_scalars
    field_simp [F.framed.pos.ne']
  have hs : ContDiff ℝ ∞ t := framedData_tangent_smooth F.framed a s
  have hx : ContDiff ℝ ∞ x := by rw [hxt]; exact (hs.deriv' (n := ∞)).const_smul lam⁻¹
  exact ⟨_, OffsetJet.of_first hx₀ hx₁ hx⟩

include F in
private theorem shiftedCurvatureCross_jet : ∃ c : ℝ², OffsetJet
    (fun h => projectCross P ((D h).frameShift (D h).curvatureShift) (D h).chord) (-rotR k) (-rotR dk) c := by
  obtain ⟨_, hk⟩ := shiftedCurvature_jet F s
  have hd := hk.bilinear (framedData_chord_jet F s) (projectCross P)
  simp only [clm_sub_apply, clm_smul_apply, map_sub, map_smul,
    projectCross_normal_tangent F, projectCross_normal_normal F, projectCross_tangent_tangent s,
    smul_zero, sub_zero, add_zero] at hd
  exact ⟨_, hd⟩

include F in
/-- The tangential coefficient on the shifted value of the lift has zero second derivative. -/
theorem framedData_coeffD_jet : OffsetJet (fun h => coeffD (D h)) 0 (-(lam / 2) • rotR k) 0 := by
  obtain ⟨c₁, hc₁⟩ := innerChord_shiftedTangent_jet F s
  obtain ⟨c₂, hc₂⟩ := shiftedCurvatureCross_jet F s
  have hu := ((OffsetJet.const (-lam)).mul OffsetJet.offset).mul (framedData_inversePower_jet F s 3)
  have hd := (hu.smul hc₂).add (radialTangent_jet F s hc₁)
  simp only [zero_mul, mul_zero, zero_add, add_zero, mul_one, zero_smul, smul_neg, neg_zero] at hd
  convert hd using 1
  · funext h
    simp only [coeffD, coeffA, framedData, projectCross_apply, neg_mul]
  · module
  · module

include F in
/-- The four coefficients without an explicit offset factor are smooth on the chord domain. -/
theorem framedData_middleCoeffs_smooth (v : ℝ²) {U : Set ℝ}
    (hQ : ∀ h ∈ U, (D h).chord ≠ 0) :
    ContDiffOn ℝ ∞ (fun h => coeffB (D h) v) U ∧ ContDiffOn ℝ ∞ (fun h => coeffC (D h) v) U ∧
    ContDiffOn ℝ ∞ (fun h => coeffD (D h)) U ∧ ContDiffOn ℝ ∞ (fun h => coeffE (D h)) U := by
  let t (h : ℝ) := (D h).tangentShift
  let q (h : ℝ) := (D h).chord
  let e (h : ℝ) := (D h).frameShift v
  let x (h : ℝ) := (D h).frameShift (D h).curvatureShift
  let z (h : ℝ) := crossChord (D h)
  have hp₃ : ContDiffOn ℝ ∞ (fun h => inversePower (D h) 3) U := framedData_inversePower_smooth F.framed a s 3 hQ
  have hp₅ : ContDiffOn ℝ ∞ (fun h => inversePower (D h) 5) U := framedData_inversePower_smooth F.framed a s 5 hQ
  have ht : ContDiff ℝ ∞ t := framedData_tangent_smooth F.framed a s
  have hq : ContDiff ℝ ∞ q := framedData_chord_smooth F.framed a s
  have he : ContDiff ℝ ∞ e := parallelFrame_smooth F s v
  have hz : ContDiff ℝ ∞ z := framedData_crossChord_smooth F.framed a s
  have hx : ContDiff ℝ ∞ x := by
    have hxt : x = lam⁻¹ • deriv t := by
      funext h
      change x h = lam⁻¹ • deriv t h
      rw [(framedData_tangent_hasDerivAt F.framed a s h).deriv, smul_smul, inv_mul_cancel₀ F.framed.pos.ne', one_smul]
      rfl
    rw [hxt]
    exact (ht.deriv' (n := ∞)).const_smul lam⁻¹
  have hshift := (hq.inner ℝ he).contDiffOn (s := U)
  have hbase := (hq.inner ℝ (contDiff_const (c := E v))).contDiffOn (s := U)
  have hshiftT := (hq.inner ℝ ht).contDiffOn (s := U)
  have hbaseT := (hq.inner ℝ (contDiff_const (c := T))).contDiffOn (s := U)
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ContDiffOn ℝ ∞ (fun h => (-inversePower (D h) 3) • P (Field.cross (t h) (e h)) +
      (3 * ⟪q h, e h⟫_ℝ * inversePower (D h) 5) • z h) U
    fun_prop
  · change ContDiffOn ℝ ∞ (fun h => inversePower (D h) 3 • P (Field.cross (t h) (E v)) -
      (3 * ⟪q h, E v⟫_ℝ * inversePower (D h) 5) • z h) U
    fun_prop
  · change ContDiffOn ℝ ∞ (fun h => (-(lam * h) * inversePower (D h) 3) • P (Field.cross (x h) (q h)) +
      (3 * ⟪q h, t h⟫_ℝ * inversePower (D h) 5) • z h) U
    fun_prop
  · change ContDiffOn ℝ ∞ (fun h => inversePower (D h) 3 • P (Field.cross (t h) T) -
      (3 * ⟪q h, T⟫_ℝ * inversePower (D h) 5) • z h) U
    fun_prop

include F in
theorem framedData_middleCoeffs_taylor (v : ℝ²) (h : ℝ) {U : Set ℝ}
    (hU : IsOpen U) (hh : uIcc 0 h ⊆ U) (hQ : ∀ r ∈ U, (D r).chord ≠ 0) :
    coeffB (D h) v = -rotR v + (lam * h)^2 • ((⟪k, v⟫_ℝ / 4) • rotR k + (3 / 8 * ‖k‖^2) • rotR v) +
        h^3 • thirdRemainder (fun r => coeffB (D r) v) h ∧
    coeffC (D h) v = rotR v + (lam * h)^2 • ((3 / 4 * ⟪k, v⟫_ℝ) • rotR k - (3 / 8 * ‖k‖^2) • rotR v) +
        h^3 • thirdRemainder (fun r => coeffC (D r) v) h ∧
    coeffD (D h) = (-(lam * h) / 2) • rotR k + h^3 • thirdRemainder (fun r => coeffD (D r)) h ∧
    coeffE (D h) = ((lam * h) / 2) • rotR k + (lam * h^2 / 2) • rotR dk +
        h^3 • thirdRemainder (fun r => coeffE (D r)) h := by
  obtain ⟨hb, hc, hd, he⟩ := framedData_middleCoeffs_smooth F s v hQ
  have hB := (framedData_coeffB_jet F s v).taylor hU hb h hh
  have hC := (framedData_coeffC_jet F s v).taylor hU hc h hh
  have hD := (framedData_coeffD_jet F s).taylor hU hd h hh
  have hE := (framedData_coeffE_jet F s).taylor hU he h hh
  exact ⟨hB.trans (by module), hC.trans (by module), hD.trans (by module), hE.trans (by module)⟩

end Projected

end GPFilament.NormalKernel
