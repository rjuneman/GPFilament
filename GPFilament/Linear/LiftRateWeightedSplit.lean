/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateRawSplit
public import GPFilament.Linear.LiftRateRawBasis
import GPFilament.Linear.LiftRateGeometryBounds
import GPFilament.Linear.LiftTube

/-! # The volume-weighted coefficients of the Jacobi commutator -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.LiftRate

open LiftStatic LiftSize StaticLift

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²
local notation "e" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

/-- The basis coefficient with the chart volume included. -/
def centeredWeightedBasis (B : FilamentData) (i : Fin 2) (p : Q) (t : ℝ) : ℂ :=
  (B.area t p.1 p.2 : ℂ)*centeredRawBasis B i p t

/-- The part of the axial first derivative coming from the spatial operator. -/
def centeredAxialFirst (B : FilamentData) (i : Fin 2) (p : Q) (t : ℝ) : ℂ :=
  -(2:ℂ)*(liftCutoff B p : ℂ)*along (tangentDirection B t)
    (along (vertical (e i)) (centeredField B p · t)) p-
      (along (horizontal (B.e₁ · t) (B.e₂ · t)) (inverseMetric B t) p : ℝ) • centeredTranslation B i p t

/-- The velocity term in the axial first derivative of the commutator. -/
def centeredAxialDrift (B : FilamentData) (i : Fin 2) (p : Q) (t : ℝ) : ℂ :=
  Complex.I*(B.c:ℂ)*(⟪B.Y (B.point t p.1 p.2) t,B.tangent t p.1⟫_ℝ : ℂ)*centeredTranslation B i p t

/-- The coefficient of the derivative of the scaled axial coefficient. -/
def centeredAxialSecond (B : FilamentData) (i : Fin 2) (p : Q) (t : ℝ) : ℂ :=
  (inverseMetric B t p : ℂ)*centeredTranslation B i p t

set_option maxHeartbeats 850000 in
theorem centered_weighted_comm_split {w K P B μ t} (hw : IsVortexProfile w)
    (H : IsLiftBackground w K P B μ t) (hm : B.ε^(3/4:ℝ) ≤ 1/2)
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L)
    (s : ℝ) {y : ℝ²} (hy : y ∈ ball 0 B.R) :
    let p : Q := (s,y)
    let b (s : ℝ) := B.ε • deriv a s
    (B.area t s y : ℂ)*jacobiComm B a (B.point t s y) t = pointPhase B p t*(∑ i : Fin 2, (
      (a s i : ℂ)*centeredWeightedBasis B i p t+(b s i : ℂ)*(centeredAxialFirst B i p t+centeredAxialDrift B i p t)-
        (deriv b s i : ℂ)*centeredAxialSecond B i p t)) := by
  intro p b
  let x := B.point t s y
  let z := pointPhase B p t
  let A := B.area t s y
  let g := inverseMetric B t
  let X := horizontal (B.e₁ · t) (B.e₂ · t)
  let T := tangentDirection B t
  let J (i : Fin 2) := jacobiComm B (fun _ ↦ e i) x t
  let U (i : Fin 2) := basisLift B t i p
  let V (i : Fin 2) := along T (basisLift B t i) p
  let n (i : Fin 2) := centeredTranslation B i p t
  let Tn (i : Fin 2) := (liftCutoff B p:ℂ)*along T (along (vertical (e i)) (centeredField B p · t)) p
  let v := ⟪B.Y x t,B.tangent t s⟫_ℝ
  have hz : z ≠ 0 := pointPhase_ne_zero B p t
  have hU (i : Fin 2) : U i = z*n i := (centered_translation_eq H (p := p) hy i).1
  have hV (i : Fin 2) : V i = z*Tn i := by
    simpa only [V,Tn,Complex.real_smul] using (centered_translation_eq H (p := p) hy i).2.1
  have hTg : along T g p = g p*along X g p := by
    change (fderiv ℝ g p) (g p • X p) = _
    rw [map_smul,smul_eq_mul]
    rfl
  have hR : ‖p.2‖ < Regional.radius B := by rw [Regional.radius,LiftGeometry.radius_eq]; linarith [mem_ball_zero_iff.mp hy,LiftGeometry.radius_pos H.toIsMovingTube]
  have hε := H.scales.2.2.2.1
  have hA₀ : A ≠ 0 := (mul_pos (gram_speed_pos H) ((by norm_num : (0:ℝ) < 1/2).trans_le
    (Exterior.tubeFactor_bounds H.tube s hR.le).1)).ne'
  have hAg : (A:ℂ)*(g p:ℂ) = (B.ε:ℂ) := by
    rw [← Complex.ofReal_mul]
    change ((A*inverseMetric B t p:ℝ):ℂ) = _
    rw [← area_inverseMetric_eq B t p]
    congr 1
    change A*(B.ε/A) = B.ε
    field_simp [hA₀]
  have hb (i : Fin 2) : b s i = B.ε*deriv a s i := rfl
  have hb' (i : Fin 2) : deriv b s i = B.ε*deriv (deriv a) s i := by
    have h := (((ha.deriv' (n := ∞)).differentiable (by simp) s).hasDerivAt.const_smul B.ε).deriv
    rw [show deriv b s = B.ε • deriv (deriv a) s from h]
    rfl
  have h := jacobiComm_coefficient_split hw H hm ha hp s hy
  dsimp only at h
  rw [Fin.sum_univ_two] at h
  change jacobiComm B a x t = ((a s 0:ℂ)*J 0+(deriv a s 0:ℂ)*(Complex.I*(B.c:ℂ)*(g p:ℂ)*(v:ℂ)*U 0-
      (2*g p:ℝ) • V 0-along T g p • U 0)-(deriv (deriv a) s 0:ℂ)*(g p^2 • U 0))+
    ((a s 1:ℂ)*J 1+(deriv a s 1:ℂ)*(Complex.I*(B.c:ℂ)*(g p:ℂ)*(v:ℂ)*U 1-
      (2*g p:ℝ) • V 1-along T g p • U 1)-(deriv (deriv a) s 1:ℂ)*(g p^2 • U 1)) at h
  rw [h,hU 0,hU 1,hV 0,hV 1,hTg,Fin.sum_univ_two,hb 0,hb 1,hb' 0,hb' 1]
  unfold centeredWeightedBasis centeredAxialFirst centeredAxialDrift centeredAxialSecond centeredRawBasis
  have hTn (i : Fin 2) : -(2:ℂ)*(liftCutoff B p:ℂ)*along T (along (vertical (e i)) (centeredField B p · t)) p = -(2:ℂ)*Tn i := by unfold Tn; ring
  rw [hTn 0,hTn 1]
  change _ = z*((((a s 0:ℂ)*((A:ℂ)*(J 0/z)))+((B.ε*deriv a s 0:ℝ):ℂ)*
      (-(2:ℂ)*Tn 0-along X g p • n 0+Complex.I*(B.c:ℂ)*(v:ℂ)*n 0)-
      ((B.ε*deriv (deriv a) s 0:ℝ):ℂ)*((g p:ℂ)*n 0))+
    (((a s 1:ℂ)*((A:ℂ)*(J 1/z)))+((B.ε*deriv a s 1:ℝ):ℂ)*
      (-(2:ℂ)*Tn 1-along X g p • n 1+Complex.I*(B.c:ℂ)*(v:ℂ)*n 1)-
      ((B.ε*deriv (deriv a) s 1:ℝ):ℂ)*((g p:ℂ)*n 1)))
  simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat]
  rw [← hAg]
  field_simp [hz]
  ring

end GPFilament.LiftRate

end
