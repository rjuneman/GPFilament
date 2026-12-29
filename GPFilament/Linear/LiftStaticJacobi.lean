/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftData
public import GPFilament.Linear.JacobiIdentity
import GPFilament.Linear.LiftSmooth
import GPFilament.Linear.MovingCalculus

/-! # The Jacobi source for the unadjusted lifts -/

@[expose] public noncomputable section

open Set Function MeasureTheory
open scoped ContDiff Laplacian InnerProductSpace

namespace GPFilament.LiftStatic

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e" => fun i : Fin 3 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ³)

/-- The Eulerian Jacobi commutator of the unadjusted lift. -/
def jacobiSource (B : FilamentData) (a : ℝ → ℝ²) (x : ℝ³) (t : ℝ) : ℂ :=
  let ξ (z : ℝ³) (τ : ℝ) := B.normalField τ a z
  show ℂ from -(fderiv ℝ (rescaledResidual B.c B.T B.V · t) x (ξ x t)
    + Complex.I * (B.c : ℂ) * fderiv ℝ (B.V · t) x (derivWithin (ξ x) (Icc 0 B.T) t)
    + fderiv ℝ (B.V · t) x ((Δ (ξ · t)) x)
    + 2 * (∑ i : Fin 3, fderiv ℝ (fun x ↦ fderiv ℝ (B.V · t) x) x (e i)
      (fderiv ℝ (ξ · t) x (e i))))

theorem lift_operator_eq {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L) (x : ℝ³) :
    movingOperator B.c (B.V · t) (B.Y · t) (B.θ · t) (B.lift t a) x =
      jacobiSource B a x t + Complex.I * (B.c : ℂ) *
        movingDeriv B.T B.Y B.θ (fun x t ↦ B.lift t a x) x t := by
  let ξ (x : ℝ³) (t : ℝ) := B.normalField t a x
  have ha' : ContDiffOn ℝ ∞ (uncurry fun s (_ : ℝ) ↦ a s) (univ ×ˢ Icc 0 B.T) :=
    (ha.comp contDiff_fst).contDiffOn
  have hξ : ContDiffOn ℝ ∞ (uncurry ξ) (univ ×ˢ Icc 0 B.T) :=
    (LiftGeometry.lift_regular H.toIsMovingTube ha' (fun _ _ ↦ hp)).1
  have h := jacobi_identity (c := B.c) (Y := B.Y) (θ := B.θ) (ξ := ξ)
    H.toIsMovingTube.positive.2.1 H.toIsMovingTube.fieldSmooth hξ x
    H.scales.2.2.2.2.2.2.2.2
  exact eq_add_of_sub_eq h

theorem lift_form_eq_jacobi {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L)
    {u : ℝ³ → ℂ} (hu : IsSobolevSmooth u) :
    movingForm B.c (B.V · t) (B.Y · t) (B.θ · t) (B.lift t a) u =
      ∫ x, ⟪jacobiSource B a x t + Complex.I * (B.c : ℂ) *
        movingDeriv B.T B.Y B.θ (fun x t ↦ B.lift t a x) x t, u x⟫_ℝ := by
  have ha' : ContDiffOn ℝ ∞ (uncurry fun s (_ : ℝ) ↦ a s) (univ ×ˢ Icc 0 B.T) :=
    (ha.comp contDiff_fst).contDiffOn
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hT := H.toIsMovingTube.positive.2.1
  have hk := Moving.slab_smooth_slice hT
    (LiftGeometry.lift_regular H.toIsMovingTube ha' (fun _ _ ↦ hp)).2.1 ht
  rw [(movingForm_eq_operator hT H.data ht hk hu).2.2]
  exact integral_congr_ae (ae_of_all _ fun x ↦
    congrArg (fun z : ℂ ↦ ⟪z,u x⟫_ℝ) (lift_operator_eq H ha hp x))

end GPFilament.LiftStatic

end
