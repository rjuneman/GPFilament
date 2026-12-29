/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftBackgroundMaterial
public import GPFilament.Linear.ExteriorPullback

/-! # The tangent and normal derivatives in the background chart -/

@[expose] public noncomputable section

open Set Metric Function ContinuousLinearMap
open scoped ContDiff InnerProductSpace

namespace GPFilament.LiftBackground

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²

theorem fderiv_product_eval {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E × F → G} {p : E × F} (hf : DifferentiableAt ℝ f p) (a : E) (b : F) :
    fderiv ℝ f p (a,b) =
      fderiv ℝ (fun x ↦ f (x,p.2)) p.1 a + fderiv ℝ (fun y ↦ f (p.1,y)) p.2 b := by
  have ha := hf.hasFDerivAt.comp p.1 ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const _ _))
  have hb := hf.hasFDerivAt.comp p.2 ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id p.2))
  change HasFDerivAt (fun x ↦ f (x,p.2)) _ p.1 at ha
  change HasFDerivAt (fun y ↦ f (p.1,y)) _ p.2 at hb
  rw [ha.fderiv,hb.fderiv]
  change _ = fderiv ℝ f p (a,0) + fderiv ℝ f p (0,b)
  rw [← map_add]
  (congr 1; simp)

theorem deriv_normal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℝ} {B : FilamentData} {t s : ℝ} {y : ℝ²}
    (h : IsMovingTube K B) (ht : t ∈ Icc 0 B.T)
    {f : ℝ³ → E} (hf : DifferentiableAt ℝ f (B.point t s y)) (u : ℝ²) :
    fderiv ℝ f (B.point t s y) (B.normalVector t u s) =
      fderiv ℝ (fun z ↦ f (B.point t s z)) y u := by
  have hc := (h.tubes t ht).framed.hasFDerivAt_tubePoint s y
  have hP := hc.comp y ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id y))
  have hd := hf.hasFDerivAt.comp y hP
  change HasFDerivAt (fun z ↦ f (B.point t s z)) _ y at hd
  rw [hd.fderiv]
  change _ = fderiv ℝ f (B.point t s y) (tubeLinear _ _ _ (0,u))
  simp only [tubeLinear_apply,zero_smul,zero_add,FilamentData.normalVector]

def tangentScale (B : FilamentData) (t s : ℝ) (y : ℝ²) : ℝ :=
  (speed B.γ t / B.ε) * tubeFactor (speed B.γ t / B.ε) (B.curve t) (B.e₁ · t) (B.e₂ · t) s y

theorem tangentScale_bounds {w : ℝ → ℝ} {K : ℝ} {P : ℕ} {B : FilamentData}
    {μ : ℝ → ℝ² → ℝ → ℂ} {t s : ℝ} {y : ℝ²}
    (h : IsTubeBackground w K P B μ t) (hy : ‖y‖ ≤ 8 * B.d / B.ε) :
    0 < tangentScale B t s y ∧ (tangentScale B t s y)⁻¹ ≤ 2 * K * B.ε := by
  have H := h.tubes t h.scales.2.2.2
  have hk : 0 < K := h.positive.1.trans_le h.scales.1
  have he := h.positive.2.2.1
  have hh := (Exterior.tubeFactor_bounds H s hy).1
  have hlam := H.framed.pos
  have hp := mul_pos hlam ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hh)
  have hi : (speed B.γ t)⁻¹ ≤ K := by
    have := inv_anti₀ (inv_pos.mpr hk) h.speed_mem.1
    rwa [inv_inv] at this
  refine ⟨hp,?_⟩
  unfold tangentScale
  rw [mul_inv,inv_div]
  have hH := inv_anti₀ (by norm_num : (0:ℝ) < 1/2) hh
  rw [show (1/2:ℝ)⁻¹ = 2 by norm_num] at hH
  rw [div_eq_mul_inv]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hi he.le) hH (inv_nonneg.mpr (by linarith)) (by positivity)).trans_eq
    (by ring)

theorem deriv_tangent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℝ} {B : FilamentData} {t s : ℝ} {y : ℝ²}
    (h : IsMovingTube K B) (ht : t ∈ Icc 0 B.T)
    (hH : 0 < tangentScale B t s y)
    {f : ℝ³ → E} (hf : DifferentiableAt ℝ f (B.point t s y)) :
    fderiv ℝ f (B.point t s y) (B.tangent t s) =
      (tangentScale B t s y)⁻¹ • (deriv (fun u ↦ f (B.point t u y)) s -
        frameConnection (B.e₁ · t) (B.e₂ · t) s •
          fderiv ℝ (fun z ↦ f (B.point t s z)) y (Exterior.quarterTurn y)) := by
  let H := tangentScale B t s y
  let A := frameConnection (B.e₁ · t) (B.e₂ · t) s
  let J := Exterior.quarterTurn y
  have hTube := (h.tubes t ht).framed
  have hQ := hTube.hasFDerivAt_tubePoint s y
  have hC := hf.hasFDerivAt.comp (s,y) hQ
  have hHorizontal : tubeLinear
      (deriv (B.curve t) s + y 0 • deriv (B.e₁ · t) s + y 1 • deriv (B.e₂ · t) s)
      (B.e₁ s t) (B.e₂ s t) (1, -A • J) = H • B.tangent t s := by
    rw [tubeLinear_apply,one_smul,hTube.tubeVelocity]
    change H • B.tangent t s + (-(A * y 1)) • B.e₁ s t + (A * y 0) • B.e₂ s t +
      ((-A • J) 0) • B.e₁ s t + ((-A • J) 1) • B.e₂ s t = _
    simp only [J,Exterior.quarterTurn,PiLp.smul_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
      smul_eq_mul,neg_mul,mul_neg,neg_neg]
    module
  have hEval := fderiv_product_eval hC.differentiableAt (1 : ℝ) (-A • J)
  rw [hC.fderiv] at hEval
  change fderiv ℝ f (B.point t s y) (tubeLinear _ _ _ (1,-A • J)) = _ at hEval
  rw [hHorizontal,map_smul,map_smul,neg_smul,← sub_eq_add_neg] at hEval
  change H • fderiv ℝ f (B.point t s y) (B.tangent t s) =
    deriv (fun u ↦ f (B.point t u y)) s - A •
      fderiv ℝ (fun z ↦ f (B.point t s z)) y J at hEval
  have h := congrArg (H⁻¹ • ·) hEval
  rwa [smul_smul,inv_mul_cancel₀ hH.ne',one_smul] at h

theorem frame_split {B : FilamentData} {K t s : ℝ}
    (h : IsMovingTube K B) (ht : t ∈ Icc 0 B.T) (v : ℝ³) :
    let a := ⟪v,B.tangent t s⟫_ℝ
    let u : ℝ² := !₂[⟪v,B.e₁ s t⟫_ℝ,⟪v,B.e₂ s t⟫_ℝ]
    v = a • B.tangent t s + B.normalVector t u s ∧ |a| ≤ ‖v‖ ∧ ‖u‖ ≤ 2 * ‖v‖ := by
  intro a u
  have H := (h.tubes t ht).framed
  have hA : ‖B.tangent t s‖ = 1 := H.norm_tangent s
  refine ⟨?_,(abs_real_inner_le_norm _ _).trans_eq (by rw [hA,mul_one]),?_⟩
  · simpa only [a,u,FilamentData.normalVector,FilamentData.tangent,
      Matrix.cons_val_zero,Matrix.cons_val_one,add_assoc] using (H.expand s v).symm
  · have hB : ‖B.e₁ s t‖ = 1 := (H.orthonormal s).norm_eq_one 0
    have hC : ‖B.e₂ s t‖ = 1 := (H.orthonormal s).norm_eq_one 1
    have h₀ : |u 0| ≤ ‖v‖ := (abs_real_inner_le_norm _ _).trans_eq (by rw [hB,mul_one])
    have h₁ : |u 1| ≤ ‖v‖ := (abs_real_inner_le_norm _ _).trans_eq (by rw [hC,mul_one])
    have hu : u = u 0 • EuclideanSpace.single 0 1 + u 1 • EuclideanSpace.single 1 1 := by
      ext i
      fin_cases i <;> simp [EuclideanSpace.single]
    calc
      ‖u‖ = ‖u 0 • EuclideanSpace.single 0 1 + u 1 • EuclideanSpace.single 1 1‖ := congrArg norm hu
      _ ≤ ‖u 0 • EuclideanSpace.single 0 1‖ + ‖u 1 • EuclideanSpace.single 1 1‖ := norm_add_le ..
      _ ≤ 2 * ‖v‖ := by simpa [norm_smul,Real.norm_eq_abs,two_mul] using add_le_add h₀ h₁

end GPFilament.LiftBackground
