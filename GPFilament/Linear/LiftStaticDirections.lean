/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Geometry.Coordinates
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Commuting normal and horizontal derivatives -/

@[expose] public noncomputable section

open Filter
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.LiftStatic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Differentiation along a variable direction. -/
def along (X : E → E) (f : E → F) (x : E) : F := fderiv ℝ f x (X x)

theorem along_smooth {X : E → E} {f : E → F} {x : E}
    (hX : ContDiffAt ℝ ∞ X x) (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (along X f) x :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply hX

theorem along_along {X Y : E → E} {f : E → F} {x : E}
    (hY : DifferentiableAt ℝ Y x) (hf : ContDiffAt ℝ 2 f x) :
    along X (along Y f) x =
      (fderiv ℝ (fderiv ℝ f) x (X x)) (Y x) + fderiv ℝ f x (along X Y x) := by
  have hD := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have h := (hD.clm_apply hY.hasFDerivAt).fderiv
  unfold along
  exact (congrArg (fun A : E →L[ℝ] F ↦ A (X x)) h).trans (add_comm _ _)

theorem along_comm {X Y : E → E} {f : E → F} {x : E}
    (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x)
    (hf : ContDiffAt ℝ 2 f x) :
    along X (along Y f) x - along Y (along X f) x =
      fderiv ℝ f x (along X Y x - along Y X x) := by
  rw [along_along hY hf,along_along hX hf,map_sub,
    (hf.isSymmSndFDerivAt (by simp)).eq (X x) (Y x)]
  abel

theorem along_smul {X : E → E} {a : E → ℝ} {f : E → F} {x : E}
    (ha : DifferentiableAt ℝ a x) (hf : DifferentiableAt ℝ f x) :
    along X (fun x ↦ a x • f x) x = a x • along X f x + along X a x • f x := by
  exact congrArg (fun A : E →L[ℝ] F ↦ A (X x)) (ha.hasFDerivAt.smul hf.hasFDerivAt).fderiv

theorem along_sub {X : E → E} {f g : E → F} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    along X (fun x ↦ f x - g x) x = along X f x - along X g x := by
  unfold along
  rw [fderiv_fun_sub hf hg]
  rfl

theorem along_mul {X : E → E} {f g : E → ℂ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    along X (fun x ↦ f x * g x) x = f x * along X g x + along X f x * g x := by
  exact congrArg (fun A : E →L[ℝ] ℂ ↦ A (X x)) (hf.hasFDerivAt.mul' hg.hasFDerivAt).fderiv

theorem along_inner {X : E → E} {f g : E → ℂ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    along X (fun x ↦ ⟪f x,g x⟫_ℝ) x =
      ⟪along X f x,g x⟫_ℝ + ⟪f x,along X g x⟫_ℝ := by
  have H := (hf.hasFDerivAt.inner ℝ hg.hasFDerivAt).fderiv
  exact (congrArg (fun A : E →L[ℝ] ℝ ↦ A (X x)) H).trans (add_comm _ _)

/-- The commutator of two directions. -/
def directionBracket (X Y : E → E) (x : E) : E := along X Y x - along Y X x

theorem along_square_comm {X Y : E → E} {f : E → F} {x : E}
    (hX : ContDiffAt ℝ ∞ X x) (hY : ContDiffAt ℝ ∞ Y x) (hf : ContDiffAt ℝ ∞ f x) :
    along X (along Y (along Y f)) x - along Y (along Y (along X f)) x =
      along (directionBracket X Y) (along Y f) x + along Y (along (directionBracket X Y) f) x := by
  have he : (fun z ↦ along X (along Y f) z - along Y (along X f) z) =ᶠ[nhds x]
      along (directionBracket X Y) f := by
    filter_upwards [(hX.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp),
      (hY.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp),
      (hf.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).eventually (by simp)]
      with z hXz hYz hfz
    exact along_comm (hXz.differentiableAt (by simp)) (hYz.differentiableAt (by simp)) hfz
  have h₁ := along_comm (hX.differentiableAt (by simp)) (hY.differentiableAt (by simp))
    ((along_smooth hY hf).of_le (by simp))
  have h₂ : along Y (along (directionBracket X Y) f) x =
      along Y (along X (along Y f)) x - along Y (along Y (along X f)) x := by
    rw [show along Y (along (directionBracket X Y) f) x =
        along Y (fun z ↦ along X (along Y f) z - along Y (along X f) z) x from
      congrArg (fun A : E →L[ℝ] F ↦ A (Y x)) he.fderiv_eq.symm]
    exact along_sub ((along_smooth hX (along_smooth hY hf)).differentiableAt (by simp))
      ((along_smooth hY (along_smooth hX hf)).differentiableAt (by simp))
  rw [h₂]
  change along X (along Y (along Y f)) x - along Y (along Y (along X f)) x =
    _ + _
  rw [show along (directionBracket X Y) (along Y f) x =
      along X (along Y (along Y f)) x - along Y (along X (along Y f)) x from h₁.symm]
  abel

theorem along_square_smul {X : E → E} {a : E → ℝ} {f : E → F} {x : E}
    (hX : ContDiffAt ℝ ∞ X x) (ha : ContDiffAt ℝ ∞ a x) (hf : ContDiffAt ℝ ∞ f x) :
    along X (along X (fun x ↦ a x • f x)) x =
      a x • along X (along X f) x + (2 * along X a x) • along X f x +
        along X (along X a) x • f x := by
  have he : along X (fun x ↦ a x • f x) =ᶠ[nhds x]
      fun z ↦ a z • along X f z + along X a z • f z := by
    filter_upwards [(ha.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp),
      (hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)] with z haz hfz
    exact along_smul (haz.differentiableAt (by simp)) (hfz.differentiableAt (by simp))
  have hda := ha.differentiableAt (by simp)
  have hdf := hf.differentiableAt (by simp)
  have hda' := (along_smooth hX ha).differentiableAt (by simp)
  have hdf' := (along_smooth hX hf).differentiableAt (by simp)
  rw [show along X (along X (fun x ↦ a x • f x)) x =
      along X (fun z ↦ a z • along X f z + along X a z • f z) x from
    congrArg (fun A : E →L[ℝ] F ↦ A (X x)) he.fderiv_eq]
  have hadd : along X (fun z ↦ a z • along X f z + along X a z • f z) x =
      along X (fun z ↦ a z • along X f z) x + along X (fun z ↦ along X a z • f z) x := by
    have H := fderiv_fun_add (hda.smul hdf') (hda'.smul hdf)
    exact congrArg (fun A : E →L[ℝ] F ↦ A (X x)) H
  rw [hadd,along_smul hda hdf',along_smul hda' hdf]
  module

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²

/-- The horizontal coordinate direction before division by the axial metric factor. -/
def horizontal (e₁ e₂ : ℝ → ℝ³) (p : Q) : Q :=
  (1,-frameConnection e₁ e₂ p.1 • !₂[-p.2 1,p.2 0])

/-- The direction of a derivative in a fiber. -/
def vertical (v : ℝ²) : Q → Q := fun _ ↦ (0,v)

theorem along_vertical_eq {g : ℝ → ℝ² → F} {p : Q} (v : ℝ²)
    (hg : DifferentiableAt ℝ (Function.uncurry g) p) :
    along (vertical v) (Function.uncurry g) p = fderiv ℝ (g p.1) p.2 v := by
  have h := (hg.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)).fderiv
  exact (congrArg (fun A : ℝ² →L[ℝ] F ↦ A v) h).symm

theorem along_horizontal_eq {e₁ e₂ : ℝ → ℝ³} {g : ℝ → ℝ² → F} {p : Q}
    (hg : DifferentiableAt ℝ (Function.uncurry g) p) :
    along (horizontal e₁ e₂) (Function.uncurry g) p = horizontalDeriv e₁ e₂ g p.1 p.2 := by
  have hpair : HasDerivAt (fun s : ℝ ↦ (s,p.2)) (1,0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have he : deriv (fun s ↦ g s p.2) p.1 = fderiv ℝ (Function.uncurry g) p (1,0) := by
    have h := hg.hasFDerivAt
    exact (h.comp_hasDerivAt p.1 hpair).deriv
  rw [horizontalDeriv,he,angularDeriv,← along_vertical_eq _ hg]
  unfold along horizontal vertical
  rw [show (1,-frameConnection e₁ e₂ p.1 • (!₂[-p.2 1,p.2 0] : ℝ²)) =
      ((1,0) : Q) - frameConnection e₁ e₂ p.1 • (0,(!₂[-p.2 1,p.2 0] : ℝ²)) by
    ext <;> simp [neg_smul],map_sub,map_smul]

theorem axial_mul_coefficient {X : Q → Q} {a : ℝ → ℝ} {f : Q → ℂ} {p : Q}
    (ha : DifferentiableAt ℝ a p.1) (hf : DifferentiableAt ℝ f p) :
    along X (fun p ↦ a p.1 • f p) p =
      a p.1 • along X f p + ((X p).1 * deriv a p.1) • f p := by
  have ham : HasFDerivAt (fun p : Q ↦ a p.1)
      ((fderiv ℝ a p.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ²)) p :=
    ha.hasFDerivAt.comp p (ContinuousLinearMap.fst ℝ ℝ ℝ²).hasFDerivAt
  have he : along X (fun p ↦ a p.1) p = (X p).1 * deriv a p.1 := by
    unfold along
    rw [ham.fderiv]
    change fderiv ℝ a p.1 (X p).1 = (X p).1 * deriv a p.1
    calc
      _ = fderiv ℝ a p.1 ((X p).1 • (1 : ℝ)) := by simp
      _ = _ := by rw [map_smul]; rfl
  rw [along_smul ham.differentiableAt hf,he]

end GPFilament.LiftStatic

end
