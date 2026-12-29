/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftStaticRegularize
import GPFilament.Linear.LiftStaticCommutator
import GPFilament.Inner.MatchingCutoff
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Smooth chart directions and their action on radial cutoffs -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.LiftStatic

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²

theorem tubeMetric_smooth {w K B t} (H : IsStaticBackground w K B t) :
    ContDiff ℝ ∞ (tubeMetric B t) := by
  let l := Regional.lam B t
  have hk : ContDiff ℝ ∞ (normalCurvature l (B.curve t) (B.e₁ · t) (B.e₂ · t)) := by
    have hc := (H.tube.framed.smooth.deriv' (n := ∞)).deriv' (n := ∞)
    apply PiLp.contDiff_toLp.comp
    exact contDiff_pi.mpr fun i ↦ by
      fin_cases i
      · exact (hc.inner ℝ H.tube.framed.smooth_fst).div_const _
      · exact (hc.inner ℝ H.tube.framed.smooth_snd).div_const _
  exact contDiff_const.sub ((hk.comp contDiff_fst).inner ℝ contDiff_snd)

theorem horizontal_smooth {w K B t} (H : IsStaticBackground w K B t) :
    ContDiff ℝ ∞ (horizontal (B.e₁ · t) (B.e₂ · t)) := by
  have hα : ContDiff ℝ ∞ (frameConnection (B.e₁ · t) (B.e₂ · t)) :=
    (H.tube.framed.smooth_fst.deriv' (n := ∞)).inner ℝ H.tube.framed.smooth_snd
  unfold horizontal
  refine contDiff_const.prodMk ?_
  have h : ContDiff ℝ ∞ (fun p : Q ↦ -(frameConnection (B.e₁ · t) (B.e₂ · t) p.1) •
      normalRotation p.2) := (hα.comp contDiff_fst).neg.smul (normalRotation.contDiff.comp contDiff_snd)
  simpa only [normalRotation_eq,Exterior.quarterTurn] using h

theorem smoothTangentDirection_smooth {w K B t} (H : IsStaticBackground w K B t) :
    ContDiff ℝ ∞ (smoothTangentDirection B t) := by
  have hD : ContDiff ℝ ∞ (fun p ↦ Regional.lam B t * positiveFloor (1 / 2) (tubeMetric B t p)) :=
    contDiff_const.mul ((positiveFloor_smooth _).comp (tubeMetric_smooth H))
  exact (hD.inv fun p ↦ mul_ne_zero H.tube.framed.pos.ne' (positiveFloor_pos (by norm_num) _).ne').smul
    (horizontal_smooth H)

theorem tangentDirection_eq_nhds {w K B t} (H : IsStaticBackground w K B t)
    {p : Q} (hp : ‖p.2‖ < Regional.radius B) :
    smoothTangentDirection B t =ᶠ[𝓝 p] tangentDirection B t := by
  filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hp] with q hq
  exact smoothTangentDirection_eq H hq.le

theorem along_tangentDirection_radial {B : FilamentData} {t : ℝ} {p : Q} {f : ℝ → ℝ}
    (hf : DifferentiableAt ℝ f (‖p.2‖ ^ 2)) :
    along (tangentDirection B t) (fun p ↦ f (‖p.2‖ ^ 2)) p = 0 := by
  let L := ContinuousLinearMap.snd ℝ ℝ ℝ²
  have hSq : HasFDerivAt (fun p : Q ↦ ‖p.2‖ ^ 2)
      ((fderiv ℝ (fun y : ℝ² ↦ ‖y‖ ^ 2) p.2).comp L) p := by
    rw [(hasStrictFDerivAt_norm_sq p.2).hasFDerivAt.fderiv]
    exact ((hasStrictFDerivAt_norm_sq p.2).hasFDerivAt).comp p L.hasFDerivAt
  have hd := (hf.hasFDerivAt.comp p hSq).fderiv
  unfold along tangentDirection horizontal
  change (fderiv ℝ (f ∘ fun p : Q ↦ ‖p.2‖ ^ 2) p) _ = 0
  rw [hd]
  change fderiv ℝ f (‖p.2‖ ^ 2) ((fderiv ℝ (fun y : ℝ² ↦ ‖y‖ ^ 2) p.2)
    ((Regional.lam B t * tubeMetric B t p)⁻¹ • (-frameConnection (B.e₁ · t) (B.e₂ · t) p.1 •
      !₂[-p.2 1,p.2 0]))) = 0
  rw [map_smul,map_smul,(hasStrictFDerivAt_norm_sq p.2).hasFDerivAt.fderiv]
  have hinner : ⟪p.2,(!₂[-p.2 1,p.2 0] : ℝ²)⟫_ℝ = 0 := by
    simp only [PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply,
      Matrix.cons_val_zero,Matrix.cons_val_one]
    ring
  have hz : (2 • innerSL ℝ p.2)
      (-frameConnection (B.e₁ · t) (B.e₂ · t) p.1 • !₂[-p.2 1,p.2 0]) = 0 := by
    rw [two_nsmul]
    let z : ℝ² := -frameConnection (B.e₁ · t) (B.e₂ · t) p.1 • !₂[-p.2 1,p.2 0]
    change ⟪p.2,z⟫_ℝ + ⟪p.2,z⟫_ℝ = 0
    have hz' : ⟪p.2,z⟫_ℝ = 0 := by unfold z; rw [real_inner_smul_right,hinner,mul_zero]
    rw [hz',add_zero]
  rw [hz,map_zero,smul_zero]

theorem cut_radial_smooth (B : FilamentData) : ContDiff ℝ ∞ (fun y : ℝ² ↦ B.cut ‖y‖) := by
  unfold FilamentData.cut
  exact Real.smoothTransition.contDiff.comp (((contDiff_norm_sq ℝ).div_const _).sub contDiff_const |>.div_const _)

theorem along_tangentDirection_cut {B : FilamentData} {t : ℝ} {p : Q} :
    along (tangentDirection B t) (fun p ↦ B.cut ‖p.2‖) p = 0 := by
  let f (r : ℝ) := Real.smoothTransition ((r / B.r₁ ^ 2 - 1) / 3)
  have hc : ContDiff ℝ ∞ f :=
    Real.smoothTransition.contDiff.comp (((contDiff_id.div_const _).sub contDiff_const).div_const _)
  exact along_tangentDirection_radial (f := f) (hc.differentiable (by simp) _)

end GPFilament.LiftStatic

end
