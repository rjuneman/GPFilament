/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftStaticRadialDirections
public import GPFilament.Linear.LiftStaticCommutator
public import GPFilament.Linear.LiftStaticMixedJets

/-! # The tangential square in terms of the two coordinate directions -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.LiftStatic

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²

/-- The angular derivative as a vector field on the cylinder. -/
def angularDirection : Q → Q := fun p ↦ (0,normalRotation p.2)

/-- The horizontal derivative combines one axial and one angular derivative. -/
theorem horizontal_eq_axial_angular (B : FilamentData) (t : ℝ) :
    horizontal (B.e₁ · t) (B.e₂ · t) =
      fun p ↦ axialDirection p - frameConnection (B.e₁ · t) (B.e₂ · t) p.1 • angularDirection p := by
  funext p
  simp [horizontal,axialDirection,angularDirection,normalRotation_eq,Exterior.quarterTurn,Prod.smul_def,neg_smul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem along_add_dir{p : Q} {X Y : Q → Q} {f : Q → E} :
    along (fun p ↦ X p + Y p) f p = along X f p + along Y f p :=
  (fderiv ℝ f p).map_add _ _

theorem along_sub_dir {p : Q} {X Y : Q → Q} {f : Q → E} :
    along (fun p ↦ X p - Y p) f p = along X f p - along Y f p :=
  (fderiv ℝ f p).map_sub _ _

theorem along_smul_dir {p : Q} {X : Q → Q} {a : Q → ℝ} {f : Q → E} :
    along (fun p ↦ a p • X p) f p = a p • along X f p :=
  (fderiv ℝ f p).map_smul _ _

theorem angularDirection_smooth : ContDiff ℝ ∞ angularDirection :=
  contDiff_const.prodMk (normalRotation.contDiff.comp contDiff_snd)

theorem angular_axial_comm {f : Q → E} {p : Q} (hf : ContDiffAt ℝ ∞ f p) :
    along angularDirection (along axialDirection f) p =
      along axialDirection (along angularDirection f) p := by
  have ha : along angularDirection axialDirection p = 0 := by unfold along axialDirection; simp
  have hb : along axialDirection angularDirection p = 0 := by
    have H := (normalRotation.comp (ContinuousLinearMap.snd ℝ ℝ ℝ²)).hasFDerivAt (x := p)
    have HD := (hasFDerivAt_const (0 : ℝ) p).prodMk H
    change HasFDerivAt angularDirection _ p at HD
    unfold along
    rw [HD.fderiv]
    simp [axialDirection]
  have h := along_comm (X := angularDirection) (Y := axialDirection)
    (angularDirection_smooth.differentiable (by simp) p) (differentiableAt_const _) (hf.of_le (by simp))
  rw [ha,hb,sub_self,map_zero] at h
  exact sub_eq_zero.mp h

theorem horizontal_square_expand {w K B t} (H : IsStaticBackground w K B t)
    {f : Q → E} {p : Q} (hf : ContDiffAt ℝ ∞ f p) :
    let A := axialDirection
    let N := angularDirection
    let X := horizontal (B.e₁ · t) (B.e₂ · t)
    let α := frameConnection (B.e₁ · t) (B.e₂ · t)
    along X (along X f) p =
      along A (along A f) p - (2 * α p.1) • along A (along N f) p +
        α p.1 ^ 2 • along N (along N f) p - deriv α p.1 • along N f p := by
  intro A N X α
  let a (p : Q) := α p.1
  have hα : ContDiff ℝ ∞ α :=
    (H.tube.framed.smooth_fst.deriv' (n := ∞)).inner ℝ H.tube.framed.smooth_snd
  have ha : ContDiff ℝ ∞ a := hα.comp contDiff_fst
  have hA := along_smooth (X := A) contDiffAt_const hf
  have hN := along_smooth (X := N) angularDirection_smooth.contDiffAt hf
  have hda : along X a p = deriv α p.1 := by
    have h := ((hα.differentiable (by simp) p.1).hasFDerivAt.comp p
      (ContinuousLinearMap.fst ℝ ℝ ℝ²).hasFDerivAt).fderiv
    unfold along
    change fderiv ℝ (α ∘ Prod.fst) p (X p) = _
    rw [h]
    change fderiv ℝ α p.1 (1 : ℝ) = _
    rfl
  have hX : X = fun p ↦ A p - a p • N p := horizontal_eq_axial_angular B t
  have h₀ (f : Q → E) (p : Q) : along X f p = along A f p - a p • along N f p := by
    rw [hX,along_sub_dir,along_smul_dir]
  have he : along X f = fun p ↦ along A f p - a p • along N f p := funext (h₀ f)
  have hs : along X (fun p ↦ along A f p - a p • along N f p) p =
      along X (along A f) p - along X (fun p ↦ a p • along N f p) p :=
    along_sub (hA.differentiableAt (by simp)) ((ha.contDiffAt.smul hN).differentiableAt (by simp))
  rw [he,hs,
    along_smul (ha.differentiable (by simp) p) (hN.differentiableAt (by simp)),hda,
    h₀ (along A f),h₀ (along N f),angular_axial_comm hf]
  change along A (along A f) p - a p • along A (along N f) p -
      (a p • (along A (along N f) p - a p • along N (along N f) p) + deriv α p.1 • along N f p) = _
  change _ = _ - (2 * a p) • _ + a p ^ 2 • _ - _
  module

theorem tangent_square_expand {w K B t} (H : IsStaticBackground w K B t)
    {f : Q → E} {p : Q} (hp : ‖p.2‖ ≤ Regional.radius B) (hf : ContDiffAt ℝ ∞ f p) :
    let T := tangentDirection B t
    let X := horizontal (B.e₁ · t) (B.e₂ · t)
    let g (p : Q) := (Regional.lam B t * tubeMetric B t p)⁻¹
    along T (along T f) p =
      g p ^ 2 • along X (along X f) p + (g p * along X g p) • along X f p := by
  intro T X g
  have hG : ContDiffAt ℝ ∞ g p :=
    (contDiff_const.mul (tubeMetric_smooth H)).contDiffAt.inv
      (mul_ne_zero H.tube.framed.pos.ne' (tubeMetric_pos H hp).ne')
  have hX := along_smooth (horizontal_smooth H).contDiffAt hf
  have he : along T f = fun p ↦ g p • along X f p := funext fun _ ↦ along_smul_dir
  rw [he,along_smul (hG.differentiableAt (by simp)) (hX.differentiableAt (by simp))]
  change g p • along (fun p ↦ g p • X p) (along X f) p +
    along (fun p ↦ g p • X p) g p • along X f p = _
  rw [along_smul_dir,along_smul_dir,smul_smul,pow_two]
  rfl

end GPFilament.LiftStatic

end
