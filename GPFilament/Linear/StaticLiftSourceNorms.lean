/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.StaticLiftBasisIdentity
public import GPFilament.Linear.LiftStaticExteriorTime
public import GPFilament.Linear.LiftStaticCoreTime
public import GPFilament.Linear.LiftStaticResidual
import GPFilament.Linear.LiftGramArea
import GPFilament.Linear.Lift

/-! # Combining the contributions to the constant-lift source -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff Laplacian InnerProductSpace

namespace GPFilament.StaticLift

open LiftStatic

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²
local notation "en" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

/-- The spatial part of the unadjusted Jacobi source after longitudinal subtraction. -/
def basisSpatialSource (B : FilamentData) (t : ℝ) (i : Fin 2) (p : Q) : ℂ :=
  let V := (B.V · t) ∘ uncurry (B.point t)
  let T := tangentDirection B t
  let N := vertical (en i)
  let f := basisLift B t i
  liftCutoff B p • along N (tubeLaplacian B t V) p -
    tubeLaplacian B t (fun z ↦ liftCutoff B z • along N V z) p +
    along T (along T f) p + (B.cut ‖p.2‖ : ℂ) * longitudinalCorrection T V f p

def basisFrameSource (B : FilamentData) (t : ℝ) (i : Fin 2) (p : Q) : ℂ :=
  let a : ℝ → ℝ² := fun _ ↦ en i
  let x := B.point t p.1 p.2
  show ℂ from -(Complex.I * (B.c : ℂ) * fderiv ℝ (B.V · t) x
    (derivWithin (fun τ ↦ B.normalField τ a x) (Icc 0 B.T) t))

def basisMaterialSource (B : FilamentData) (t : ℝ) (i : Fin 2) (p : Q) : ℂ :=
  let a : ℝ → ℝ² := fun _ ↦ en i
  let x := B.point t p.1 p.2
  Complex.I * (B.c : ℂ) * movingDeriv B.T B.Y B.θ (fun x τ ↦ B.lift τ a x) x t

def basisResidualSource (B : FilamentData) (t : ℝ) (i : Fin 2) (p : Q) : ℂ :=
  let a : ℝ → ℝ² := fun _ ↦ en i
  let x := B.point t p.1 p.2
  show ℂ from -(fderiv ℝ ((rescaledResidual B.c B.T B.V) · t) x (B.normalField t a x))

theorem basisSource_eq {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (i : Fin 2) {p : Q} (hp : p.2 ∈ ball 0 B.R) :
    basisSource B t i p = (B.area t p.1 p.2 : ℂ) *
      (basisMaterialSource B t i p + basisResidualSource B t i p + basisFrameSource B t i p +
        basisSpatialSource B t i p) := by
  unfold basisSource
  rw [basis_transverse_jacobi H i hp]
  unfold basisMaterialSource basisResidualSource basisFrameSource basisSpatialSource
  ring

theorem basisResidualSource_bound {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (i : Fin 2) {p : Q} (hp : p.2 ∈ ball 0 B.R) :
    ‖basisResidualSource B t i p‖ ≤ B.ε ^ 10 := by
  let a : ℝ → ℝ² := fun _ ↦ en i
  let x := B.point t p.1 p.2
  have ht := H.scales.2.2.2.2.2.2.2.2
  have ha : Periodic a B.L := fun _ ↦ rfl
  have hf := ((lift_tube H.toIsMovingTube ht ha).1 p.1 p.2 hp).1
  change B.normalField t a x = _ at hf
  unfold basisResidualSource
  change ‖-fderiv ℝ ((rescaledResidual B.c B.T B.V) · t) x (B.normalField t a x)‖ ≤ _
  rw [norm_neg]
  refine (residual_spatial_bound H x _).trans ?_
  rw [hf,norm_smul,Real.norm_eq_abs]
  have hn : ‖B.normalVector t (a p.1) p.1‖ = 1 :=
    (H.tube.framed.normal_norm p.1 (en i)).trans (by simp)
  rw [hn,mul_one]
  exact mul_le_of_le_one_right (by positivity [H.scales.2.2.2.1]) (gram_cutoff_abs_le B p.2)

theorem basisMaterialSource_core_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) :
    ∃ C ≥ 0, ∀ {P B μ t}, IsLiftBackground w K P B μ t →
      K * B.ε * |Real.log B.ε| ≤ 1 → ∀ i (p : Q), ‖p.2‖ ≤ 2 * B.r₁ →
        ‖basisMaterialSource B t i p‖ ≤ C * B.c := by
  obtain ⟨C,hC,hb⟩ := core_material_bound hw K
  refine ⟨C,hC,?_⟩
  intro P B μ t H hs i p hp
  have hc : 0 ≤ B.c := by unfold FilamentData.c; positivity
  unfold basisMaterialSource
  rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]
  exact (mul_le_mul_of_nonneg_left (hb H hs p.1 i p.2 hp) hc).trans_eq (mul_comm _ _)

theorem basisMaterialSource_exterior_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ C ≥ 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ},
      IsLiftBackground w K P B μ t → B.d ≤ 1 → B.ε ≤ 1 →
      ∀ i (p : Q), B.r₁ ≤ ‖p.2‖ → p.2 ∈ ball 0 B.R →
        let V := B.V (B.point t p.1 p.2) t
        |⟪Complex.I * V,basisMaterialSource B t i p⟫_ℝ| ≤ C * B.c / ‖p.2‖ ^ 2 ∧
          |⟪V,basisMaterialSource B t i p⟫_ℝ| ≤ C * B.c / ‖p.2‖ := by
  obtain ⟨C,hC,hb⟩ := exterior_material_components hw K P
  exact ⟨C,hC,fun H hd he i p hr hp ↦ hb H hd he p.1 i p.2 hr hp⟩

end GPFilament.StaticLift

end
