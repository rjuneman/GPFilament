/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.Superposition
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Continuous functions on the circle and their translations

The definitions that the nodes S5, C1 and C3 of `BLUEPRINT.md` share.
-/

@[expose] public section

open Set Function MeasureTheory

noncomputable section

namespace GPFilament

variable {L : ℝ} {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

open Classical in
/-- A continuous `L`-periodic function as a function on the circle; zero for other functions. -/
def toCircle (L : ℝ) (f : ℝ → E) : C(AddCircle L, E) :=
  if h : Continuous f ∧ Periodic f L then ⟨h.2.lift, h.1.quotient_lift _⟩ else 0

/-- The translate `s ↦ u (s + a)`. -/
def translateCircle (a : ℝ) (u : C(AddCircle L, E)) : C(AddCircle L, E) :=
  u.comp ⟨fun x ↦ x + (a : AddCircle L), by fun_prop⟩

/-- `𝔽` commutes with the translations of the circle, on the translation invariant set `U`. -/
def TranslationEquivariant (U : Set C(AddCircle L, E)) (𝔽 : C(AddCircle L, E) → C(AddCircle L, F)) : Prop :=
  ∀ a : ℝ, ∀ u ∈ U, translateCircle a u ∈ U ∧ 𝔽 (translateCircle a u) = translateCircle a (𝔽 u)

theorem toCircle_apply {f : ℝ → E} (hf : Continuous f) (hp : Periodic f L) (s : ℝ) : toCircle L f (s : AddCircle L) = f s := by
  rw [toCircle, dite_eq_left ⟨hf, hp⟩]
  exact hp.lift_coe s

@[simp] theorem translateCircle_apply (a : ℝ) (u : C(AddCircle L, E)) (x : AddCircle L) :
    translateCircle a u x = u (x + (a : AddCircle L)) := rfl

theorem translateCircle_toCircle {f : ℝ → E} (hf : Continuous f) (hp : Periodic f L) (a : ℝ) :
    translateCircle a (toCircle L f) = toCircle L fun s ↦ f (s + a) := by
  have hp' : Periodic (fun s ↦ f (s + a)) L := fun s ↦ by
    change f (s + L + a) = f (s + a)
    rw [add_right_comm, hp]
  ext x
  induction x using QuotientAddGroup.induction_on with
  | H s =>
    rw [translateCircle_apply, ← AddCircle.coe_add, toCircle_apply hf hp]
    exact (toCircle_apply (hf.comp (by fun_prop)) hp' s).symm

/-- A map that acts pointwise commutes with translations. -/
theorem translationEquivariant_of_pointwise {O : Set E} {g : E → F} {G : C(AddCircle L, E) → C(AddCircle L, F)}
    (hG : ∀ u : C(AddCircle L, E), (∀ x, u x ∈ O) → ∀ x, G u x = g (u x)) :
    TranslationEquivariant {u | ∀ x, u x ∈ O} G := fun a u hu ↦ by
  have hu' : ∀ x, translateCircle a u x ∈ O := fun x ↦ hu _
  exact ⟨hu', by ext x; rw [hG _ hu' x, translateCircle_apply, translateCircle_apply, hG u hu]⟩

/-- The mean of a periodic function. -/
def circleMean (L : ℝ) (g : ℝ → ℝ) : ℝ := L⁻¹ * ∫ s in (0 : ℝ)..L, g s

/-- The primitive with mean zero of `g` minus its mean. -/
def meanPrimitive (L : ℝ) (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  (∫ r in (0 : ℝ)..s, (g r - circleMean L g)) - circleMean L fun s ↦ ∫ r in (0 : ℝ)..s, (g r - circleMean L g)

end GPFilament

end
