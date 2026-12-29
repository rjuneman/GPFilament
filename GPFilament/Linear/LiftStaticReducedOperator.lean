/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftStaticCartOperator
public import GPFilament.Linear.LiftStaticLongDifference
public import GPFilament.Linear.LiftStaticTangentDrift
import GPFilament.Linear.PhaseFormJets

/-! # The lift coefficient in the operator after longitudinal subtraction -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.LiftStatic

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²

/-- The tube operator after subtracting the blended longitudinal square. -/
def transverseSource (B : FilamentData) (t : ℝ) (f : Q → ℂ) (p : Q) : ℂ :=
  cartTransverse B t f p + (B.cut ‖p.2‖ : ℂ) *
    longitudinalCorrection (tangentDirection B t) ((B.V · t) ∘ uncurry (B.point t)) f p

theorem transverseSource_coeff {w K B t} (H : IsStaticBackground w K B t)
    {p : Q} (hp : ‖p.2‖ ≤ Regional.radius B)
    (hV : B.cut ‖p.2‖ ≠ 0 → B.V (B.point t p.1 p.2) t ≠ 0)
    {a : ℝ → ℝ} {f : Q → ℂ} (ha : DifferentiableAt ℝ a p.1) (hf : ContDiffAt ℝ ∞ f p) :
    transverseSource B t (fun p ↦ a p.1 • f p) p =
      a p.1 • transverseSource B t f p - Complex.I *
        (blendedDrift B t p.1 p.2 *
          ((Regional.lam B t * tubeMetric B t p)⁻¹ * deriv a p.1) : ℝ) * f p := by
  let T := tangentDirection B t
  let V := (B.V · t) ∘ uncurry (B.point t)
  let x := B.point t p.1 p.2
  let g := (Regional.lam B t * tubeMetric B t p)⁻¹
  let b := B.cut ‖p.2‖
  let Y := ⟪B.Y x t,B.tangent t p.1⟫_ℝ
  have hD : DifferentiableAt ℝ V p :=
    ((Regional.slice_smooth H).comp (Regional.point_smooth H)).differentiable (by simp) p
  have hV' : (along T V p / V p).im =
      phaseSlope (B.V · t) x (B.tangent t p.1) := by
    rw [along_tangentDirection H hp ((Regional.slice_smooth H).differentiable (by simp) x)]
    exact PhaseForm.imag_div _ _
  have hY : (pullbackDirection B t p (B.Y x t)).1 = g * Y := by
    unfold pullbackDirection tangentDirection horizontal vertical
    dsimp only [g,Y,x]
    change ⟪B.Y (B.point t p.1 p.2) t,B.tangent t p.1⟫_ℝ *
      ((Regional.lam B t * tubeMetric B t p)⁻¹ * 1) + 0 = _
    ring
  have hA : DifferentiableAt ℝ (fun p : Q ↦ a p.1) p :=
    ha.comp p (ContinuousLinearMap.fst ℝ ℝ ℝ²).differentiableAt
  have hTa : along T (fun q ↦ a q.1) p = g * deriv a p.1 := by
    have ha' : HasFDerivAt (fun p : Q ↦ a p.1)
        ((fderiv ℝ a p.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ²)) p :=
      ha.hasFDerivAt.comp p (ContinuousLinearMap.fst ℝ ℝ ℝ²).hasFDerivAt
    have ht : (T p).1 = g := by change g * 1 = g; ring
    unfold along
    rw [ha'.fderiv]
    change fderiv ℝ a p.1 (T p).1 = _
    rw [ht]
    calc
      _ = fderiv ℝ a p.1 (g • (1 : ℝ)) := by simp
      _ = _ := by rw [map_smul]; rfl
  unfold transverseSource
  rw [cartTransverse_mul_coeff ha hf]
  change _ + (b : ℂ) * longitudinalCorrection T V (fun p ↦ a p.1 • f p) p =
    a p.1 • (_ + (b : ℂ) * longitudinalCorrection T V f p) - _
  unfold blendedDrift
  change _ = _ - Complex.I *
    ((2 * b * phaseSlope (B.V · t) x (B.tangent t p.1) - B.c * Y) *
      (g * deriv a p.1) : ℝ) * f p
  rw [hY]
  by_cases hb : b = 0
  · rw [hb]
    push_cast
    simp only [zero_mul,add_zero,Complex.real_smul]
    ring
  · rw [longitudinalCorrection_coeff hD (hf.differentiableAt (by simp)) hA (hV hb),
      hV',hTa]
    simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_ofNat]
    ring

end GPFilament.LiftStatic

end
