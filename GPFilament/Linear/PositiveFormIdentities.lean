/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.StaticLift
import GPFilament.Linear.EnergyPartsNorm
import GPFilament.Linear.ProjectionsAuxiliary
import GPFilament.Linear.RegionalAdmissible
import GPFilament.Linear.MovingOperator

/-! # Quadratic identities and the decomposition into a lift and a complement -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped ContDiff InnerProductSpace

namespace GPFilament.PositiveForm

open Regional Moving EnergyParts

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem movingForm_diagonal_add {w K B t} (H : IsStaticBackground w K B t)
    {h u : ℝ³ → ℂ} (hh : IsSobolevSmooth h) (hu : IsSobolevSmooth u) :
    let b := movingForm B.c (B.V · t) (B.Y · t) (B.θ · t)
    b (h+u) (h+u) = b h h + b u u + 2*b h u := by
  intro b
  let f := movingDensity B.c (B.V · t) (B.Y · t) (B.θ · t)
  have hI {h k : ℝ³ → ℂ} (hh : IsSobolevSmooth h) (hk : IsSobolevSmooth k) :
      Integrable (f h k) :=
    (movingForm_eq_operator (c := B.c) H.scales.2.2.1 H.data (time_mem H) hh hk).1
  change (∫ x, f (h+u) (h+u) x) = (∫ x,f h h x) + (∫ x,f u u x) + 2*(∫ x,f h u x)
  have hi : Integrable (fun x ↦ f h h x + f u u x) := (hI hh hh).add (hI hu hu)
  rw [← integral_const_mul,← integral_add (hI hh hh) (hI hu hu),
    ← integral_add hi ((hI hh hu).const_mul 2)]
  apply integral_congr_ae
  exact .of_forall fun x ↦ by
    unfold f movingDensity
    dsimp only
    have hh' := hh.1.differentiable (by simp) x
    have hu' := hu.1.differentiable (by simp) x
    rw [(hh'.hasFDerivAt.add hu'.hasFDerivAt).fderiv]
    simp only [Pi.add_apply,add_apply,inner_add_left,inner_add_right,mul_add,Fin.sum_univ_three]
    simp only [real_inner_comm ((fderiv ℝ u x) _) ((fderiv ℝ h x) _),real_inner_comm (u x) (h x)]
    ring

theorem movingForm_diagonal_pair {w K B t} (H : IsStaticBackground w K B t)
    {h u : ℝ³ → ℂ} (hh : IsSobolevSmooth h) (hu : IsSobolevSmooth u) :
    let b := movingForm B.c (B.V · t) (B.Y · t) (B.θ · t)
    b (h+u) (h+u) + b (h-u) (h-u) = 2*b h h+2*b u u := by
  intro b
  have ha := movingForm_diagonal_add H hh hu
  have hp := movingForm_polar H hh hu
  change b (h+u) (h+u) = b h h + b u u + 2*b h u at ha
  change 4*b h u = b (h+u) (h+u) - b (h-u) (h-u) at hp
  linarith only [ha,hp]

theorem coeffSq_add_le {B : FilamentData} (hε : 0 ≤ B.ε) (hL : 0 ≤ B.L)
    {a b : ℝ → ℝ²} (ha : Continuous a) (hb : Continuous b) :
    B.coeffSq (a+b) ≤ 2*(B.coeffSq a+B.coeffSq b) := by
  unfold FilamentData.coeffSq
  calc
    _ ≤ B.ε⁻¹ * ∫ s in (0:ℝ)..B.L, 2*(‖a s‖^2+‖b s‖^2) := by
      refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hL
        (((ha.add hb).norm.pow 2).intervalIntegrable 0 B.L)
        ((continuous_const.mul ((ha.norm.pow 2).add (hb.norm.pow 2))).intervalIntegrable 0 B.L) ?_) (inv_nonneg.mpr hε)
      exact fun s _ ↦ Regional.norm_add_sq_le (a s) (b s)
    _ = _ := by
      have hi : IntervalIntegrable (fun s ↦ ‖a s‖^2) volume 0 B.L := (ha.norm.pow 2).intervalIntegrable _ _
      have hj : IntervalIntegrable (fun s ↦ ‖b s‖^2) volume 0 B.L := (hb.norm.pow 2).intervalIntegrable _ _
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hi hj]
      ring

theorem static_split {w K B t} (H : IsStaticBackground w K B t)
    {h u l : ℝ³ → ℂ} (hu : IsSobolevSmooth u) (hl : IsSobolevSmooth l)
    (he : h = l+u) :
    let b := movingForm B.c (B.V · t) (B.Y · t) (B.θ · t)
    b h h - B.longForm t h =
      b u u - B.longForm t u + (b l l - B.longForm t l) +
        2*(b l u - B.longPairing t l u) := by
  intro b
  have ha := movingForm_diagonal_add H hl hu
  change b (l+u) (l+u) = b l l + b u u + 2*b l u at ha
  rw [he,ha,FilamentData.longPairing]
  rw [show (fun x ↦ l x+u x) = l+u from rfl]
  ring

end GPFilament.PositiveForm

end
