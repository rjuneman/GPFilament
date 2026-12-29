/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.UpdateVortex
public import GPFilament.Approximation.EllipticRadial

/-! # Extracting a periodic radial coefficient from the radiative residual -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.EllipticBatch

open ProfileUpdate SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Fields" => ProfileUpdate.Field

def samplePoint : ℝ² := EuclideanSpace.single 0 1

theorem norm_samplePoint : ‖samplePoint‖ = 1 := by
  simp [samplePoint,EuclideanSpace.single,PiLp.norm_single]

def sampleLinear (w : ℝ → ℝ) : ℂ →L[ℝ] ℝ :=
  (‖radialProfile w samplePoint‖^2)⁻¹ • innerSL ℝ (radialProfile w samplePoint)

theorem sampleLinear_apply_radial {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    sampleLinear w (radialProfile w samplePoint) = 1 := by
  have hn : samplePoint ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_samplePoint]; norm_num)
  have hw₁ : 0 < w 1 := hw.pos zero_lt_one
  have hw₂ : w 1 < 1 := hw.toGL.lt_one zero_lt_one
  have hD : 0 < 1-w 1^2 := by nlinarith
  have hF : radialProfile w samplePoint ≠ 0 := by
    rw [radialProfile_eq hw,norm_samplePoint]
    exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (hw.toGL.vortex_ne_zero hn))
      (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hD.ne'))
  change (‖radialProfile w samplePoint‖^2)⁻¹ * ⟪radialProfile w samplePoint,radialProfile w samplePoint⟫_ℝ = 1
  rw [real_inner_self_eq_norm_sq,inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hF))]

def sampleField (f : Fields ℂ) : Fields ℂ := fun d v _ ↦ f d v samplePoint

theorem sample_bound {S : Input → Prop} {m : ℕ} {A : Rate} {f : Fields ℂ}
    (h : Estimate S m core A 0 f) : Estimate S m (fun _ ↦ univ) A 0 (sampleField f) := by
  obtain ⟨C,hC,H⟩ := h
  have hPt (d : Input) : samplePoint ∈ core d := mem_ball_zero_iff.mpr (by rw [norm_samplePoint]; norm_num)
  refine ⟨(2:ℝ)^m*C,by positivity,fun d hd ↦ ?_⟩
  rw [mul_assoc]
  refine symbol_of_mixed_bounds d.unique isOpen_univ
    ((smooth_section_right (H d hd).smooth (hPt d)).comp contDiff_fst.contDiffOn
      (fun _ hz ↦ hz.1)) ?_
  intro j k hjk v hv y hy
  cases k with
  | zero =>
    have he : (fun v ↦ iteratedFDeriv ℝ 0 (sampleField f d v) y) =
        (fun v ↦ iteratedFDeriv ℝ 0 (f d v) samplePoint) := by
      funext v
      ext u
      simp only [iteratedFDeriv_zero_apply,sampleField]
    rw [he]
    simpa only [Nat.cast_zero,sub_zero,Real.rpow_zero,mul_one] using
      mixed_bound (j := j) (k := 0) d.unique (core_open d) (H d hd) hjk hv (hPt d)
  | succ k =>
    have hh : (fun v ↦ iteratedFDeriv ℝ (k+1) (sampleField f d v) y) = 0 := by
      funext v
      exact congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _) (f d v samplePoint)) y
    rw [hh,iteratedFDerivWithin_zero,Pi.zero_apply,norm_zero]
    have hB := bound_nonneg (H d hd) hv (hPt d)
    simp only [Real.rpow_zero,mul_one] at hB
    exact mul_nonneg hB (Real.rpow_nonneg (by positivity) _)

def fitted (w : ℝ → ℝ) (Ξ : Fields ℂ) : Fields ℝ :=
  fun d v _ ↦ sampleLinear w (residual w Ξ d v samplePoint)

def scalarRadial (w : ℝ → ℝ) (ℓ : Fields ℝ) : Fields ℂ :=
  fun d v y ↦ (ℓ d v y : ℂ)*radialProfile w y

def radiativeError (w : ℝ → ℝ) (Ξ : Fields ℂ) (c : Fields ℝ) : Fields ℂ :=
  residual w Ξ - scalarRadial w (fun d v y ↦ Real.sqrt 2*d.ε*c d v y)

theorem radiative_fit {w : ℝ → ℝ} {S : Input → Prop} {m : ℕ}
    {Ξ : Fields ℂ} {c : Fields ℝ} (hw : IsVortexProfile w)
    (hc : Estimate S m (fun _ ↦ univ) (gPower 1 amp) 0 c)
    (he : FieldBound w S m (gPower 1 (epsPower 2 amp)) (-1) 0 radius (radiativeError w Ξ c))
    (hconst : ∀ d v y, c d v y = c d v samplePoint) :
    (∃ k : ℕ, Estimate S m (fun _ ↦ univ) (gPower k (epsPower 1 amp)) 0 (fitted w Ξ)) ∧
    PolyField w S m (epsPower 2 amp) (-1) 0 radius (residual w Ξ - scalarRadial w (fitted w Ξ)) := by
  let A := gPower 1 (epsPower 2 amp)
  let A₁ := gPower 1 (epsPower 1 amp)
  have okA (d : Input) (_ : S d) := gPower_nonneg d 1 (epsPower_nonneg d 2 d.nonneg_B)
  have h := (sample_bound he.components.1).linear (fun _ ↦ isOpen_univ) (sampleLinear w)
  let err : Fields ℝ := fun d v _ ↦ sampleLinear w (radiativeError w Ξ c d v samplePoint)
  have herr : Estimate S m (fun _ ↦ univ) A 0 err := h
  have he₁ := herr.mono le_rfl le_rfl okA (fun d hd ↦
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one d.eps_pos.le d.eps_le_one (by decide : 1 ≤ 2)) d.nonneg_B) (pow_nonneg d.G_pos.le 1))
  have hε : Estimate S m (fun _ ↦ univ) (fun d ↦ d.ε) 0 (fun d _ _ ↦ d.ε) := by
    refine Estimate.of_symbol (fun d hd ↦ ⟨contDiffOn_const,?_⟩)
    intro v hv y hy j hj
    cases j with
    | zero => simp [norm_iteratedFDerivWithin_zero,Real.norm_of_nonneg d.eps_pos.le]
    | succ j =>
      rw [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero _),Pi.zero_apply,norm_zero,Real.rpow_zero,mul_one]
      exact d.eps_pos.le
  let L : ℝ →L[ℝ] ℝ := (Real.sqrt 2) • ContinuousLinearMap.id ℝ ℝ
  have hc' := ((Estimate.mul_real (fun _ ↦ isOpen_univ) hε hc).linear (fun _ ↦ isOpen_univ) L).reindex
    (B := A₁) (fun d _ ↦ by dsimp [A₁,gPower,epsPower,amp]; ring) (zero_add _)
  have hFit (d : Input) (v : ℝ × d.P) (y : ℝ²) :
      fitted w Ξ d v y = Real.sqrt 2*d.ε*c d v y + err d v y := by
    unfold fitted err radiativeError
    change sampleLinear w (residual w Ξ d v samplePoint) = _ +
      sampleLinear w (residual w Ξ d v samplePoint -
        (↑(Real.sqrt 2*d.ε*c d v samplePoint):ℂ)*radialProfile w samplePoint)
    rw [map_sub,← Complex.real_smul,map_smul,sampleLinear_apply_radial hw,smul_eq_mul,mul_one,hconst d v y]
    ring
  refine ⟨⟨1,(hc'.add (fun _ ↦ isOpen_univ) (he₁.reindex (B := A₁) (fun _ _ ↦ rfl) rfl)).congr
    (fun d _ z _ ↦ by
      change Real.sqrt 2*(d.ε*c d z.1 z.2) + err d z.1 z.2 = fitted w Ξ d z.1 z.2
      rw [← mul_assoc,hFit])⟩,?_⟩
  obtain ⟨D,hD,hOrd⟩ := radialProfile_order hw m
  have hRad := fixed_order_field (S := S) hw (radialProfile_smooth hw) hD (hOrd (-1)) radius
  have hMul := (hRad.realMul (herr.restrict core_open (fun _ ↦ subset_univ _))
    (herr.restrict (annulus_open radius) (fun _ ↦ subset_univ _))
    (fun d hd ↦ by simpa only [uniform,mul_one] using okA d hd)).reindex
      (B := A) (fun _ _ ↦ mul_one _) rfl rfl
  have hMul' := hMul.mono le_rfl le_rfl (show (-2:ℝ) ≤ 0 by norm_num) okA (fun _ _ ↦ le_rfl)
  have H := he.add (hMul'.neg okA) okA
  refine ⟨1,H.congr (g := residual w Ξ - scalarRadial w (fitted w Ξ)) ?_ ?_⟩
  all_goals
    intro d hd z hz
    change residual w Ξ d z.1 z.2 - scalarRadial w (fun d v y ↦ Real.sqrt 2*d.ε*c d v y) d z.1 z.2 -
      scalarRadial w err d z.1 z.2 = residual w Ξ d z.1 z.2 - scalarRadial w (fitted w Ξ) d z.1 z.2
    simp only [scalarRadial,hFit,Complex.ofReal_add]
    ring

end GPFilament.EllipticBatch
