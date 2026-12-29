/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftData
public import GPFilament.Linear.ExteriorPullback
import GPFilament.Linear.RegionalGeometry
import GPFilament.Linear.LiftEnergyPointwise
import GPFilament.Linear.LiftTube

/-! # The tangential derivative in moving tube coordinates -/

@[expose] public noncomputable section

namespace GPFilament.LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

open Exterior Set Metric

/-- Subtracting the frame rotation from the parameter derivative gives the tangential derivative. -/
theorem tube_tangent_derivative {lam : ℝ} {c e₁ e₂ : ℝ → ℝ³}
    (H : IsFramedCurve lam c e₁ e₂) {f : ℝ³ → ℂ}
    (s : ℝ) (y : ℝ²) (hf : DifferentiableAt ℝ f (tubePoint c e₁ e₂ s y)) :
    (lam * tubeFactor lam c e₁ e₂ s y) •
        fderiv ℝ f (tubePoint c e₁ e₂ s y) (framedTangent lam c s) =
      deriv (fun u ↦ f (tubePoint c e₁ e₂ u y)) s -
        frameConnection e₁ e₂ s • fderiv ℝ (fun z ↦ f (tubePoint c e₁ e₂ s z)) y (quarterTurn y) := by
  let D := fderiv ℝ f (tubePoint c e₁ e₂ s y)
  have hD := hf.hasFDerivAt.comp (s,y) (H.hasFDerivAt_tubePoint s y)
  have hs : HasDerivAt (fun u : ℝ ↦ (u,y)) (1,0) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
  have hx := (hD.comp_hasDerivAt s hs).deriv
  have hy := (hD.comp y (hasFDerivAt_prodMk_right s y)).fderiv
  change deriv (fun u ↦ f (tubePoint c e₁ e₂ u y)) s = _ at hx
  change fderiv ℝ (fun z ↦ f (tubePoint c e₁ e₂ s z)) y = _ at hy
  rw [hx, hy]
  change _ = D (tubeLinear _ _ _ (1,0)) - frameConnection e₁ e₂ s • D (tubeLinear _ _ _ (0,quarterTurn y))
  simp only [tubeLinear_apply, one_smul, zero_smul, zero_add, add_zero, WithLp.ofLp_zero, Pi.zero_apply]
  rw [H.tubeVelocity]
  have hN : (-(frameConnection e₁ e₂ s * y 1)) • e₁ s +
      (frameConnection e₁ e₂ s * y 0) • e₂ s =
      frameConnection e₁ e₂ s • ((quarterTurn y) 0 • e₁ s + (quarterTurn y) 1 • e₂ s) := by
    simp only [quarterTurn, Matrix.cons_val_zero, Matrix.cons_val_one, ← neg_mul]
    module
  rw [add_assoc, hN, map_add, map_smul, map_smul, add_sub_cancel_right]

/-- Outside the core transition the reduced lift is the vortex times the background quotient. -/
theorem reduced_eq_vortex_mul_quotient {w K P B μ t}
    (H : IsLiftBackground w K P B μ t) (h : ℝ³ → ℂ) (s : ℝ) {y : ℝ²}
    (hy : y ∈ ball (0 : ℝ²) B.R) (hr : 2 * B.r₁ ≤ ‖y‖) :
    B.reduced t w h s y = Complex.I * GLSolvability.vortex w y *
      quotient (B.V · t) h (B.point t s y) := by
  let q := Complex.exp (Complex.I * B.Θ s y t)
  have hq : q ≠ 0 := Complex.exp_ne_zero _
  have hyS : y ∈ ball (0 : ℝ²) (8 * B.d / B.ε) := by
    have hR : 0 < B.R := div_pos (mul_pos (by norm_num) H.toIsMovingTube.positive.2.2.2)
      H.toIsMovingTube.positive.2.2.1
    have hh : 8 * B.d / B.ε = 2 * B.R := by unfold FilamentData.R; ring
    rw [hh]
    exact mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hy).trans (by linarith))
  unfold FilamentData.reduced quotient
  rw [Regional.cut_one H.toIsRateBackground.toIsStaticBackground hr]
  dsimp only
  rw [H.field s y hyS]
  simp only [sub_self, Complex.ofReal_zero, Complex.ofReal_one, one_mul, zero_add]
  rw [neg_mul, Complex.exp_neg]
  change GLSolvability.vortex w y / B.v s y t * q⁻¹ * h (B.point t s y) =
    Complex.I * GLSolvability.vortex w y * (h (B.point t s y) / (Complex.I * (q * B.v s y t)))
  by_cases hv : B.v s y t = 0
  · simp [hv]
  · field_simp [hq,hv,Complex.I_ne_zero]

/-- The nonzero factor of the exterior reduced lift consists of the vortex translation and the phase and modulus jets. -/
theorem reduced_lift_outer {w K P B μ t} (hw : IsVortexProfile w)
    (H : IsLiftBackground w K P B μ t) {a : ℝ → ℝ²} (ha : Function.Periodic a B.L)
    (s : ℝ) {y : ℝ²} (hy : y ∈ ball (0 : ℝ²) B.R) (hr : 2 * B.r₁ ≤ ‖y‖) :
    B.reduced t w (B.lift t a) s y = (matchingCutoff (B.R / 4) y : ℂ) *
      ∑ j : Fin 2, (a s j : ℂ) *
        (fderiv ℝ (GLSolvability.vortex w) y (EuclideanSpace.single j 1) +
          GLSolvability.vortex w y *
            (fderiv ℝ (fun z ↦ μ s z t) y (EuclideanSpace.single j 1) +
              Complex.I * (fderiv ℝ (fun z ↦ B.Θ s z t) y (EuclideanSpace.single j 1) : ℝ))) := by
  let W := GLSolvability.vortex w y
  let q := Complex.exp (Complex.I * B.Θ s y t)
  let m := Complex.exp (μ s y t)
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hr₁ := H.scales.2.2.2.2.2.1
  have hyr : B.r₁ ≤ ‖y‖ := by linarith
  have hyS : y ∈ ball (0 : ℝ²) (8 * B.d / B.ε) := by
    rw [LiftGeometry.radius_eq]
    exact mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hy).trans (by
      linarith [LiftGeometry.radius_pos H.toIsMovingTube]))
  have hW : W ≠ 0 := hw.toGL.vortex_ne_zero (norm_pos_iff.mp (by linarith))
  have hq : q ≠ 0 := Complex.exp_ne_zero _
  have hm : m ≠ 0 := Complex.exp_ne_zero _
  have hv : B.v s y t = W * m := (H.tubeField t ht s y hyS).2 (by linarith)
  have htr (j : Fin 2) := translation_eq_core H s j hy
  rw [reduced_eq_vortex_mul_quotient H _ s hy hr, quotient,
    ((lift_tube H.toIsMovingTube ht ha).1 s y hy).2, Fin.sum_univ_two, Fin.sum_univ_two,
    htr 0, htr 1]
  unfold translationCore
  dsimp only
  rw [H.field s y hyS, lift_v_normal_eq hw H s hy hyr, lift_v_normal_eq hw H s hy hyr, hv]
  change Complex.I * W * (_ / (Complex.I * (q * (W * m)))) = _
  field_simp [Complex.I_ne_zero, hW, hq, hm]
  ring

end GPFilament.LiftSize

end
