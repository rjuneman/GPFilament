/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.StaticLiftSourceNorms
public import GPFilament.Linear.StaticLiftCutoffComm
import GPFilament.Linear.LiftStaticCommutator
import GPFilament.Linear.LiftTube

/-! # Cancellation of the transverse derivatives in the static spatial source -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.StaticLift

open LiftStatic

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²
local notation "en" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

theorem basis_spatial_commutator {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (i : Fin 2) {p : Q} (hp : p.2 ∈ ball 0 B.R) :
    let V := (B.V · t) ∘ uncurry (B.point t)
    let T := tangentDirection B t
    let N := vertical (en i)
    let G := curvatureDirection B t
    let f := basisLift B t i
    basisSpatialSource B t i p =
      liftCutoff B p • (along (directionBracket N G) V p + along N (along T (along T V)) p) -
        liftCutoffError B t (along N V) p +
          (B.cut ‖p.2‖ : ℂ) * longitudinalCorrection T V f p := by
  intro V T N G f
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have htube : ‖p.2‖ < Regional.radius B := by
    have hR : 0 < B.R := LiftGeometry.radius_pos H.toIsMovingTube
    rw [Regional.radius,LiftGeometry.radius_eq]
    exact (mem_ball_zero_iff.mp hp).trans (by linarith only [hR])
  have hV : ContDiffAt ℝ ∞ V p :=
    ((Regional.slice_smooth Hs).comp (Regional.point_smooth Hs)).contDiffAt
  have hT : ContDiffAt ℝ ∞ T p :=
    (smoothTangentDirection_smooth Hs).contDiffAt.congr_of_eventuallyEq
      (tangentDirection_eq_nhds Hs htube).symm
  have hk : ContDiff ℝ ∞ (normalCurvature (Regional.lam B t) (B.curve t) (B.e₁ · t) (B.e₂ · t)) := by
    have hcc := (Hs.tube.framed.smooth.deriv' (n := ∞)).deriv' (n := ∞)
    apply PiLp.contDiff_toLp.comp
    exact contDiff_pi.mpr fun i ↦ by
      fin_cases i
      · exact (hcc.inner ℝ Hs.tube.framed.smooth_fst).div_const _
      · exact (hcc.inner ℝ Hs.tube.framed.smooth_snd).div_const _
  have hh : ContDiff ℝ ∞ (tubeMetric B t) :=
    contDiff_const.sub ((hk.comp contDiff_fst).inner ℝ contDiff_snd)
  have hG : ContDiffAt ℝ ∞ G p := by
    have hc : ContDiff ℝ ∞ (fun z : Q ↦ ((0,normalCurvature (Regional.lam B t) (B.curve t)
      (B.e₁ · t) (B.e₂ · t) z.1) : Q)) := contDiff_const.prodMk (hk.comp contDiff_fst)
    have hh' : ContDiffAt ℝ ∞ (fun z ↦ -(tubeMetric B t z)⁻¹) p := (hh.contDiffAt.inv (tubeMetric_pos Hs htube.le).ne').neg
    convert hh'.smul hc.contDiffAt using 1
    funext z
    simp [G,curvatureDirection,Prod.smul_def]
  have hN : ContDiffAt ℝ ∞ N p := contDiffAt_const
  have hs := basis_spatial_split H i hp
  have hc := tubeLaplacian_normal_comm (v := en i) hV hG hT
  have hh := along_square_comm hN hT hV
  change along N (along T (along T V)) p - along T (along T (along N V)) p =
    along (directionBracket N T) (along T V) p + along T (along (directionBracket N T) V) p at hh
  change (liftCutoff B p • along N (tubeLaplacian B t V) p -
      tubeLaplacian B t (fun z ↦ liftCutoff B z • along N V z) p + along T (along T f) p) +
    (B.cut ‖p.2‖ : ℂ) * longitudinalCorrection T V f p = _
  rw [hs]
  change liftCutoff B p • (_ + along T (along T (along N V)) p) - _ + _ = _
  rw [hc,add_assoc (along (directionBracket N G) V p),add_assoc (along (directionBracket N G) V p), ← hh, sub_add_cancel]

end GPFilament.StaticLift

end
