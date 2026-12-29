/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.StaticLiftBasisIdentity
public import GPFilament.Linear.LiftStaticTangentSquare
import GPFilament.Linear.LiftStaticLongDifference
import GPFilament.Linear.LiftTube

/-! # The spatial commutator and its radial cutoff terms -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Laplacian Topology InnerProductSpace

namespace GPFilament.StaticLift

open LiftStatic

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²
local notation "en" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

def liftCutoffError (B : FilamentData) (t : ℝ) (f : Q → ℂ) (p : Q) : ℂ :=
  let χ (p : Q) := (liftCutoff B p : ℂ)
  (∑ i : Fin 2, (along (vertical (en i)) (along (vertical (en i)) χ) p * f p +
    2 * along (vertical (en i)) χ p * along (vertical (en i)) f p)) +
    along (curvatureDirection B t) χ p * f p

theorem liftCutoff_smooth (B : FilamentData) : ContDiff ℝ ∞ (liftCutoff B) :=
  (Matching.cutoff_smooth (B.R / 4)).comp contDiff_snd

theorem along_tangent_liftCutoff {B : FilamentData} {t : ℝ} {p : Q} :
    along (tangentDirection B t) (liftCutoff B) p = 0 := by
  let f (z : ℝ) := Real.smoothTransition ((225 - 256 * (z / (B.R / 4) ^ 2)) / 29)
  have hc : ContDiff ℝ ∞ f :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul (contDiff_id.div_const _)) |>.div_const _)
  have he : liftCutoff B = fun p ↦ f (‖p.2‖ ^ 2) := by
    funext p
    unfold liftCutoff matchingCutoff f
    rw [div_pow]
  rw [he]
  exact along_tangentDirection_radial (hc.differentiable (by simp) _)

theorem liftCutoff_tangent_square {w K B t} (H : IsStaticBackground w K B t)
    {p : Q} (hp : ‖p.2‖ < Regional.radius B) {f : Q → ℂ} (hf : ContDiffAt ℝ ∞ f p) :
    let T := tangentDirection B t
    along T (along T (fun q ↦ liftCutoff B q • f q)) p =
      liftCutoff B p • along T (along T f) p := by
  intro T
  have hT := (smoothTangentDirection_smooth H).contDiffAt.congr_of_eventuallyEq
    (tangentDirection_eq_nhds H hp).symm
  have hχ := liftCutoff_smooth B
  have hD : along T (fun q ↦ liftCutoff B q • f q) =ᶠ[𝓝 p] fun q ↦ liftCutoff B q • along T f q := by
    filter_upwards [(hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by norm_num)] with q hq
    rw [along_smul (hχ.differentiable (by simp) q) (hq.differentiableAt (by norm_num)),
      along_tangent_liftCutoff,zero_smul,add_zero]
  have h := (along_smooth hT hf).differentiableAt (by simp)
  have he := along_congr_nhds (X := T) hD
  rw [he,along_smul (hχ.differentiable (by simp) p) h,along_tangent_liftCutoff,zero_smul,add_zero]

theorem liftCutoff_commutator {w K B t} (H : IsStaticBackground w K B t)
    {p : Q} (hp : ‖p.2‖ < Regional.radius B) {f : Q → ℂ} (hf : ContDiffAt ℝ ∞ f p) :
    tubeLaplacian B t (fun q ↦ liftCutoff B q • f q) p =
      liftCutoff B p • tubeLaplacian B t f p + liftCutoffError B t f p := by
  let χ (q : Q) := (liftCutoff B q : ℂ)
  let N (i : Fin 2) := vertical (en i)
  have hc : ContDiff ℝ ∞ χ := Complex.ofRealCLM.contDiff.comp (liftCutoff_smooth B)
  have hn (i : Fin 2) : along (N i) (along (N i) (fun q ↦ liftCutoff B q • f q)) p =
      χ p * along (N i) (along (N i) f) p +
        2 * along (N i) χ p * along (N i) f p + along (N i) (along (N i) χ) p * f p := by
    simp_rw [Complex.real_smul]
    exact along_square_mul (X := N i) contDiffAt_const hc.contDiffAt hf
  have hk : along (curvatureDirection B t) (fun q ↦ liftCutoff B q • f q) p =
      χ p * along (curvatureDirection B t) f p + along (curvatureDirection B t) χ p * f p := by
    simp_rw [Complex.real_smul]
    exact along_mul (hc.differentiable (by simp) p) (hf.differentiableAt (by simp))
  unfold tubeLaplacian liftCutoffError
  rw [hk,liftCutoff_tangent_square H hp hf]
  simp only [Fin.sum_univ_two]
  change along (N 0) (along (N 0) (fun q ↦ liftCutoff B q • f q)) p +
      along (N 1) (along (N 1) (fun q ↦ liftCutoff B q • f q)) p + _ + _ = _
  rw [hn 0,hn 1]
  simp only [Complex.real_smul]
  change _ = χ p * _ + _
  ring

theorem basis_spatial_split {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (i : Fin 2) {p : Q} (hp : p.2 ∈ ball 0 B.R) :
    let V := (B.V · t) ∘ uncurry (B.point t)
    let T := tangentDirection B t
    let N := vertical (en i)
    let f := basisLift B t i
    liftCutoff B p • along N (tubeLaplacian B t V) p -
      tubeLaplacian B t (fun z ↦ liftCutoff B z • along N V z) p + along T (along T f) p =
      liftCutoff B p • (along N (tubeLaplacian B t V) p - tubeLaplacian B t (along N V) p +
        along T (along T (along N V)) p) - liftCutoffError B t (along N V) p := by
  intro V T N f
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have hR : B.R < Regional.radius B := by rw [Regional.radius,LiftGeometry.radius_eq]; linarith [LiftGeometry.radius_pos H.toIsMovingTube]
  have hp' := (mem_ball_zero_iff.mp hp).trans hR
  have hV : ContDiff ℝ ∞ V := (Regional.slice_smooth Hs).comp (Regional.point_smooth Hs)
  have hN := along_smooth (X := N) contDiffAt_const (hV.contDiffAt (x := p))
  have h : f =ᶠ[𝓝 p] fun q ↦ liftCutoff B q • along N V q := by
    filter_upwards [continuous_snd.continuousAt.eventually (isOpen_ball.mem_nhds hp)] with q hq
    exact basisLift_normal H i hq
  rw [along_congr_nhds (X := T) (along_eventuallyEq h),liftCutoff_tangent_square Hs hp' hN,
    liftCutoff_commutator Hs hp' hN]
  module

end GPFilament.StaticLift

end
