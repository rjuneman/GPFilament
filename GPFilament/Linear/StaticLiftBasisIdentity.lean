/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.StaticLiftBasisEnvelope
public import GPFilament.Linear.LiftStaticJacobiCommutator
public import GPFilament.Linear.LiftStaticMaterial
public import GPFilament.Linear.LiftStaticLaplacianAlgebra
import GPFilament.Linear.LiftSmooth
import GPFilament.Linear.LiftEnergyTangentBounds
import GPFilament.Linear.Lift
import GPFilament.Approximation.CutSourceCalculus

/-! # The constant-lift Jacobi commutator in tube coordinates -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Laplacian Topology

namespace GPFilament.StaticLift

open LiftStatic

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²
local notation "en" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

def liftCutoff (B : FilamentData) (p : Q) : ℝ := matchingCutoff (B.R / 4) p.2

theorem basisLift_normal {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (i : Fin 2) {p : Q} (hp : p.2 ∈ ball 0 B.R) :
    basisLift B t i p =
      liftCutoff B p • along (vertical (en i)) ((B.V · t) ∘ uncurry (B.point t)) p := by
  let a : ℝ → ℝ² := fun _ ↦ en i
  have ha : Periodic a B.L := fun _ ↦ rfl
  have ht := H.scales.2.2.2.2.2.2.2.2
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have h := (lift_tube H.toIsMovingTube ht ha).1 p.1 p.2 hp
  have hf := Regional.slice_smooth Hs
  have he : fderiv ℝ (fun y ↦ B.V (B.point t p.1 y) t) p.2 (en i) =
      fderiv ℝ (B.V · t) (B.point t p.1 p.2)
        (B.normalVector t (en i) p.1) := by
    have Hf := (H.tubes t ht).framed.hasFDerivAt_tubePoint p.1 p.2
    have hP : HasFDerivAt (B.point t p.1) _ p.2 :=
      Hf.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)
    change fderiv ℝ ((B.V · t) ∘ B.point t p.1) p.2 (en i) = _
    rw [fderiv_comp _ (hf.differentiable (by simp) _) hP.differentiableAt,hP.fderiv]
    change fderiv ℝ (B.V · t) (B.point t p.1 p.2) (tubeLinear _ _ _ (0,en i)) = _
    simp [tubeLinear_apply,FilamentData.normalVector]
  have hs : ContDiff ℝ ∞ ((B.V · t) ∘ uncurry (B.point t)) := hf.comp (Regional.point_smooth Hs)
  have hn := along_vertical_eq (g := fun s y ↦ B.V (B.point t s y) t) (p := p) (en i)
    (hs.differentiable (by simp) p)
  unfold basisLift liftCutoff
  have hN : along (vertical (en i)) ((B.V · t) ∘ uncurry (B.point t)) p =
      fderiv ℝ (fun y ↦ B.V (B.point t p.1 y) t) p.2 (en i) := hn
  rw [hN,he]
  change fderiv ℝ (B.V · t) (B.point t p.1 p.2) (B.normalField t a (B.point t p.1 p.2)) = _
  rw [h.1,map_smul]

set_option maxHeartbeats 600000 in
theorem basis_transverse_jacobi {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (i : Fin 2) {p : Q} (hp : p.2 ∈ ball 0 B.R) :
    let a : ℝ → ℝ² := fun _ ↦ en i
    let x := B.point t p.1 p.2
    let X := uncurry (B.point t)
    let V := (B.V · t) ∘ X
    let f := basisLift B t i
    let T := tangentDirection B t
    let N := vertical (en i)
    let D (τ : ℝ) := B.normalField τ a x
    transverseSource B t f p =
      Complex.I * B.c * movingDeriv B.T B.Y B.θ (fun x τ ↦ B.lift τ a x) x t -
        fderiv ℝ (rescaledResidual B.c B.T B.V · t) x (D t) -
        Complex.I * B.c * fderiv ℝ (B.V · t) x (derivWithin D (Icc 0 B.T) t) +
        liftCutoff B p • along N (tubeLaplacian B t V) p -
        tubeLaplacian B t (fun z ↦ liftCutoff B z • along N V z) p +
        along T (along T f) p + (B.cut ‖p.2‖ : ℂ) * longitudinalCorrection T V f p := by
  intro a x X V f T N D
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hR : B.R < Regional.radius B := by rw [Regional.radius,LiftGeometry.radius_eq]; linarith [LiftGeometry.radius_pos H.toIsMovingTube]
  have hp' := (mem_ball_zero_iff.mp hp).trans hR
  have ha : ContDiff ℝ ∞ a := contDiff_const
  have hap : Periodic a B.L := fun _ ↦ rfl
  have hf := lift_contDiff_slice H.toIsMovingTube ht ha hap
  have ha' : ContDiffOn ℝ ∞ (uncurry fun s (_ : ℝ) ↦ a s) (univ ×ˢ Icc 0 B.T) :=
    (ha.comp contDiff_fst).contDiffOn
  have hξ := (LiftGeometry.lift_regular H.toIsMovingTube ha' (fun _ _ ↦ hap)).1
  have hj := jacobi_spatial_commutator (c := B.c) (Y := B.Y) (θ := B.θ)
    H.toIsMovingTube.positive.2.1 H.fieldSmooth hξ x ht
  change movingOperator B.c (B.V · t) (B.Y · t) (B.θ · t) (B.lift t a) x = _ at hj
  have hdir (q : Q) (hq : q.2 ∈ ball 0 B.R) :
      f q = liftCutoff B q • along N V q := basisLift_normal H i hq
  have he : f =ᶠ[𝓝 p] fun z ↦ liftCutoff B z • along N V z :=
    (continuous_snd.continuousAt.eventually (isOpen_ball.mem_nhds hp)).mono fun q hq ↦ hdir q hq
  have hdl : tubeLaplacian B t f p = tubeLaplacian B t (fun z ↦ liftCutoff B z • along N V z) p :=
    tubeLaplacian_congr he
  have hv := Regional.slice_smooth Hs
  have hlap : ((Δ (B.V · t)) ∘ X) =ᶠ[𝓝 p] tubeLaplacian B t V := by
    filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hp'] with z hz
    exact tubeLaplacian_eq Hs hz hv
  have hξp := ((lift_tube H.toIsMovingTube ht hap).1 p.1 p.2 hp).1
  have hsp : fderiv ℝ (Δ (B.V · t)) x (D t) =
      liftCutoff B p • along N (tubeLaplacian B t V) p := by
    change D t = _ at hξp
    rw [hξp,map_smul]
    have hP := (H.tube.framed.hasFDerivAt_tubePoint p.1 p.2)
    have hLc : ContDiffOn ℝ ∞ (fun q : ℝ³ × ℝ ↦ (Δ (B.V · q.2)) q.1)
        (univ ×ˢ Icc 0 B.T) :=
      CutSource.laplacian_smooth H.toIsMovingTube.positive.2.1 H.fieldSmooth
    have hd : ContDiff ℝ ∞ (Δ (B.V · t)) := by
      have hh := hLc.comp (contDiff_id.prodMk (contDiff_const (c := t))).contDiffOn
        (fun (z : ℝ³) (hz : z ∈ univ) ↦ ⟨hz,ht⟩)
      exact contDiffOn_univ.mp hh
    have hdF : HasFDerivAt (Δ (B.V · t)) (fderiv ℝ (Δ (B.V · t)) x) (X p) :=
      (hd.differentiable (by simp) x).hasFDerivAt
    have hdP := (hdF.comp p hP).fderiv
    have heq : along N ((Δ (B.V · t)) ∘ X) p =
        fderiv ℝ (Δ (B.V · t)) x (B.normalVector t (en i) p.1) := by
      unfold along
      rw [hdP]
      simp [N,vertical,tubeLinear_apply,FilamentData.normalVector]
    rw [← heq]
    exact congrArg (fun L : Q →L[ℝ] ℂ ↦ liftCutoff B p • L (N p)) hlap.fderiv_eq
  unfold transverseSource
  change cartTransverse B t (B.lift t a ∘ X) p + _ = _
  have hcart : cartTransverse B t (B.lift t a ∘ X) p =
      movingOperator B.c (B.V · t) (B.Y · t) (B.θ · t) (B.lift t a) x + along T (along T f) p :=
    cartTransverse_eq Hs hp' hf
  have hj' : movingOperator B.c (B.V · t) (B.Y · t) (B.θ · t) (B.lift t a) x =
      Complex.I * B.c * movingDeriv B.T B.Y B.θ (fun x τ ↦ B.lift τ a x) x t -
        fderiv ℝ (rescaledResidual B.c B.T B.V · t) x (D t) -
        Complex.I * B.c * fderiv ℝ (B.V · t) x (derivWithin D (Icc 0 B.T) t) +
        fderiv ℝ (Δ (B.V · t)) x (D t) - (Δ (B.lift t a)) x := hj
  rw [hcart,hj']
  have hLap : (Δ (B.lift t a)) x = tubeLaplacian B t f p := tubeLaplacian_eq Hs hp' hf
  rw [hLap,hsp,hdl]

end GPFilament.StaticLift

end
