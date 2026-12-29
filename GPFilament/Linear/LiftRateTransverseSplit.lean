/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateJacobiDecomposition
public import GPFilament.Linear.StaticLiftBasisIdentity
public import GPFilament.Linear.StaticLiftSourceNorms
public import GPFilament.Linear.ProjectionsSource
import GPFilament.Linear.LiftStaticSourceSplit
import GPFilament.Linear.LiftStaticCartOperator
import GPFilament.Linear.LiftTube
import GPFilament.Linear.LiftSmooth
import GPFilament.Linear.LiftEnergyTangentBounds

/-! # The transverse and longitudinal parts of the commutator on the lift -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.LiftRate

open LiftStatic LiftSize Moving Projections

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²
local notation "e" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

/-- The chart commutator with its two tangential derivatives moved to the longitudinal form. -/
def transverseComm (B : FilamentData) (t : ℝ) (a : ℝ → ℝ²) (p : Q) : ℂ :=
  let F := (B.lift t a) ∘ uncurry (B.point t)
  let V := (B.V · t) ∘ uncurry (B.point t)
  let T := tangentDirection B t
  jacobiComm B a (B.point t p.1 p.2) t+along T (along T F) p+
    (B.cut ‖p.2‖ : ℂ)*longitudinalCorrection T V F p

theorem transverseComm_basis_eq {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (i : Fin 2) {s : ℝ} {y : ℝ²} (hy : y ∈ ball 0 B.R) :
    transverseComm B t (fun _ ↦ e i) (s,y) = StaticLift.basisSpatialSource B t i (s,y)+StaticLift.basisFrameSource B t i (s,y) := by
  let a : ℝ → ℝ² := fun _ ↦ e i
  let x := B.point t s y
  let p : Q := (s,y)
  let L := B.lift t a ∘ uncurry (B.point t)
  let T := tangentDirection B t
  let V := (B.V · t) ∘ uncurry (B.point t)
  let d := movingDeriv B.T B.Y B.θ (fun x r ↦ B.lift r a x) x t
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have ht := H.scales.2.2.2.2.2.2.2.2
  have ha : Periodic a B.L := fun _ ↦ rfl
  have hL := lift_contDiff_slice H.toIsMovingTube ht (ha := contDiff_const) ha
  have hR : B.R < Regional.radius B := by rw [Regional.radius,LiftGeometry.radius_eq]; linarith [LiftGeometry.radius_pos H.toIsMovingTube]
  have hOp := lift_operator_eq H (a := a) contDiff_const ha x
  have hC := cartTransverse_eq Hs (p := p) ((mem_ball_zero_iff.mp hy).trans hR) hL
  have h := StaticLift.basis_transverse_jacobi H i (p := p) hy
  change cartTransverse B t L p+(B.cut ‖y‖ : ℂ)*longitudinalCorrection T V L p = _ at h
  rw [hC,hOp,jacobiSource_eq_comm_add] at h
  change transverseComm B t a p = _
  unfold transverseComm StaticLift.basisSpatialSource StaticLift.basisFrameSource
  have he : LiftStatic.jacobiSource B a x t = jacobiComm B a x t + residualSource B a x t :=
    jacobiSource_eq_comm_add B a x t
  dsimp only [p,x,L,T,V,d,a] at h he ⊢
  unfold residualSource at h
  linear_combination h

set_option maxHeartbeats 650000 in
theorem transverseComm_split {w K P B μ t} (hw : IsVortexProfile w) (H : IsLiftBackground w K P B μ t)
    (hm : B.ε^(3/4:ℝ) ≤ 1/2) {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L)
    (s : ℝ) {y : ℝ²} (hy : y ∈ ball 0 B.R) :
    let b (u : ℝ) := B.ε • deriv a u
    let p : Q := (s,y)
    (B.area t s y : ℂ)*transverseComm B t a p =
      (B.area t s y : ℂ)*∑ i : Fin 2, (a s i : ℂ)*transverseComm B t (fun _ ↦ e i) p+
        (driftWeight B t s y : ℂ)*projectionSource B t b s y := by
  intro b p
  let x := B.point t s y
  let A := B.area t s y
  let L (a : ℝ → ℝ²) := B.lift t a ∘ uncurry (B.point t)
  let M (a : ℝ → ℝ²) := movingDeriv B.T B.Y B.θ (fun x r ↦ B.lift r a x) x t
  let R (a : ℝ → ℝ²) := residualSource B a x t
  let J (a : ℝ → ℝ²) := transverseSource B t (L a) p
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hR : B.R < Regional.radius B := by rw [Regional.radius,LiftGeometry.radius_eq]; linarith [LiftGeometry.radius_pos H.toIsMovingTube]
  have hRx := (mem_ball_zero_iff.mp hy).trans hR
  have hJ (a : ℝ → ℝ²) (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L) :
      J a = transverseComm B t a p+R a+Complex.I*(B.c:ℂ)*M a := by
    have hL := lift_contDiff_slice H.toIsMovingTube ht ha hp
    have hOp := lift_operator_eq H ha hp x
    have hC := cartTransverse_eq Hs (p := p) hRx hL
    unfold J transverseSource
    change cartTransverse B t (L a) p+_ = _
    rw [hC,hOp,jacobiSource_eq_comm_add]
    unfold transverseComm M R L x p
    ring
  have hRsplit : R a = ∑ i : Fin 2, (a s i : ℂ)*R (fun _ ↦ e i) := by
    have hN (a : ℝ → ℝ²) (hp : Periodic a B.L) := ((lift_tube H.toIsMovingTube ht hp).1 s y hy).1
    have hA (i : Fin 2) : Periodic (fun _ ↦ e i) B.L := fun _ ↦ rfl
    have hEq : B.normalField t a x = a s 0 • B.normalField t (fun _ ↦ e 0) x+
        a s 1 • B.normalField t (fun _ ↦ e 1) x := by
      rw [hN a hp,hN _ (hA 0),hN _ (hA 1)]
      simp [FilamentData.normalVector,EuclideanSpace.single,smul_add,smul_smul,mul_comm]
    unfold R residualSource
    rw [hEq,map_add,map_smul,map_smul,Fin.sum_univ_two]
    simp only [Complex.real_smul]
    ring
  have hMsplit : M a = ∑ i : Fin 2, (a s i : ℂ)*M (fun _ ↦ e i) := by
    let S := Icc 0 B.T
    let X (r : ℝ) := B.point r s y
    let U (a : ℝ → ℝ²) (r : ℝ) := B.lift r a (X r)
    have hU (a : ℝ → ℝ²) (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L) :
        HasDerivWithinAt (U a) (derivWithin (U a) S t) S t := by
      have h := (LiftGeometry.lift_regular (a := fun s (_ : ℝ) ↦ a s) H.toIsMovingTube
        ((ha.comp contDiff_fst).contDiffOn : ContDiffOn ℝ ∞ (uncurry fun s (_ : ℝ) ↦ a s) (univ ×ˢ S))
        (fun _ _ ↦ hp)).2.1.1
      have hx := (H.material t ht s y hy).1
      have hxt := hx.prodMk (hasDerivWithinAt_id t S)
      have hMap : MapsTo (fun r ↦ (X r,r)) S (univ ×ˢ S) := fun r hr ↦ ⟨mem_univ _,hr⟩
      exact (((h (X t,t) ⟨mem_univ _,ht⟩).differentiableWithinAt (by simp)).comp (f := fun r ↦ (X r,r)) t
        hxt.differentiableWithinAt hMap).hasDerivWithinAt
    have hEq (r : ℝ) (hr : r ∈ S) : U a r = (a s 0 : ℂ)*U (fun _ ↦ e 0) r+(a s 1 : ℂ)*U (fun _ ↦ e 1) r := by
      have hA₀ : Periodic (fun _ ↦ e 0) B.L := fun _ ↦ rfl
      have hA₁ : Periodic (fun _ ↦ e 1) B.L := fun _ ↦ rfl
      have h₀ := ((lift_tube H.toIsMovingTube hr hp).1 s y hy).2
      have h₁ := ((lift_tube H.toIsMovingTube hr hA₀).1 s y hy).2
      have h₂ := ((lift_tube H.toIsMovingTube hr hA₁).1 s y hy).2
      unfold U X
      rw [h₀,h₁,h₂]
      simp only [EuclideanSpace.single,Fin.sum_univ_two,PiLp.ofLp_single,Pi.single_eq_same,
        Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
        Complex.ofReal_zero,Complex.ofReal_one,zero_mul,one_mul,zero_add,add_zero]
    have hD (a : ℝ → ℝ²) (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L) : M a =
        derivWithin (U a) S t + ((fieldDivergence (B.Y · t) (X t)/2 : ℝ) : ℂ)*U a t-
          Complex.I*(B.θ (X t) t : ℂ)*U a t := by
      have h := (LiftGeometry.lift_regular (a := fun s (_ : ℝ) ↦ a s) H.toIsMovingTube
        ((ha.comp contDiff_fst).contDiffOn : ContDiffOn ℝ ∞ (uncurry fun s (_ : ℝ) ↦ a s) (univ ×ˢ S))
        (fun _ _ ↦ hp)).2.1.1
      have hh := material_chain (F := fun x r ↦ B.lift r a x) H.toIsMovingTube.positive.2.1 ht h
        (H.material t ht s y hy).1
      unfold M movingDeriv transport
      change _ = derivWithin (U a) S t + _ - _
      rw [show derivWithin (U a) S t = _ from hh]
      dsimp only [U,X,x]
      ring
    have hA (i : Fin 2) : Periodic (fun _ ↦ e i) B.L := fun _ ↦ rfl
    have hV := (((hU _ contDiff_const (hA 0)).const_mul (a s 0 : ℂ)).add
      ((hU _ contDiff_const (hA 1)).const_mul (a s 1 : ℂ))).congr hEq (hEq t ht)
    have hDer := hV.derivWithin (uniqueDiffOn_Icc H.toIsMovingTube.positive.2.1 t ht)
    rw [hD a ha hp,Fin.sum_univ_two,hD _ contDiff_const (hA 0),hD _ contDiff_const (hA 1),hDer,hEq t ht]
    ring
  have hs := transverseSource_split hw H hm ha hp s hy
  change (A:ℂ)*J a = (A:ℂ)*∑ i : Fin 2, (a s i : ℂ)*J (fun _ ↦ e i)+_ at hs
  have hA (i : Fin 2) : Periodic (fun _ ↦ e i) B.L := fun _ ↦ rfl
  change (A:ℂ)*transverseComm B t a p = (A:ℂ)*∑ i : Fin 2, (a s i : ℂ)*transverseComm B t (fun _ ↦ e i) p+_
  simp only [Fin.sum_univ_two] at hs hRsplit hMsplit ⊢
  rw [hJ a ha hp,hJ _ contDiff_const (hA 0),hJ _ contDiff_const (hA 1),hRsplit,hMsplit] at hs
  linear_combination hs

end GPFilament.LiftRate

end
