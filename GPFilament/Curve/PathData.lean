/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.Paths
public import GPFilament.Curve.FieldData

/-! # Paths of backgrounds and graphs, and the curve equation on the path spaces

The definitions for C8, C10–C13 and C15: the unknown `z = (f, β)` as an element of a graded space of smooth paths, the data `(h, y₀)`, the
curve map `Φ z = (z_t - 𝒢_ε(t, z), z(0))` and its derivative. -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace Matrix

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- A smooth path of admissible backgrounds, whose rates are the time derivatives. -/
structure IsBackgroundPath (L T R 𝔞 δ 𝔠 : ℝ) (b : ℝ → Background) : Prop where
  smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ ((b p.2).c p.1, (b p.2).e₁ p.1, (b p.2).e₂ p.1)) (univ ×ˢ Icc 0 T)
  slice : ∀ t ∈ Icc 0 T, (b t).IsSmooth L 𝔞 ∧ (b t).IsBounded L R δ 𝔠
  rate : ∀ s, ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun τ ↦ ((b τ).c s, (b τ).e₁ s, (b τ).e₂ s)) ((b t).c' s, (b t).e₁' s, (b t).e₂' s) (Icc 0 T) t

/-- A smooth path of small graphs over the backgrounds, with the tangential components and speeds of C1. -/
structure IsGraphPath (L T ρ ρ₁ : ℝ) (b : ℝ → Background) (f : ℝ → ℝ → ℝ²) (β : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (lam : ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (f p.1 p.2, β p.2, g p.1 p.2, lam p.2)) (univ ×ˢ Icc 0 T)
  chart : ∀ t ∈ Icc 0 T, (b t).IsChart L ρ₁ (f · t) (β t) (g · t) (lam t)
  small : ∀ t ∈ Icc 0 T, (∀ s, ∀ i ≤ 3, ‖iteratedDeriv i (f · t) s‖ < ρ) ∧ |β t| < ρ

/-- The values `(f₁, f₂, β)` of the unknown. -/
abbrev StateValue := EuclideanSpace ℝ (Fin 3)

/-- The space `𝔛_T`: smooth paths whose last component does not depend on `s`. -/
def graphSpace (L T : ℝ) : Submodule ℝ (pathSpace L T StateValue) where
  carrier := {z | ∀ s s' t, (z : ℝ → ℝ → StateValue) s t 2 = (z : ℝ → ℝ → StateValue) s' t 2}
  add_mem' h h' s s' t := by
    have := h s s' t; have := h' s s' t
    simp_all
  zero_mem' _ _ _ := rfl
  smul_mem' c z h s s' t := by
    have := h s s' t
    simp_all

/-- The space `ℌ` of initial values. -/
def initialSpace (L : ℝ) : Submodule ℝ (ℝ → StateValue) where
  carrier := {y | IsSmoothPeriodic L y ∧ ∀ s s', y s 2 = y s' 2}
  add_mem' h h' := ⟨⟨h.1.1.add h'.1.1, h.1.2.add h'.1.2⟩, fun s s' ↦ by simp [h.2 s s', h'.2 s s']⟩
  zero_mem' := ⟨⟨contDiff_const, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  smul_mem' c y h := ⟨⟨contDiff_const.smul h.1.1, fun s ↦ by simp [h.1.2 s]⟩, fun s s' ↦ by simp [h.2 s s']⟩

/-- The normal graph and the mean at the time `t`. -/
def graphOf {L T : ℝ} (z : graphSpace L T) (t s : ℝ) : ℝ² := !₂[(z.1 : ℝ → ℝ → StateValue) s t 0, (z.1 : ℝ → ℝ → StateValue) s t 1]

def meanOf {L T : ℝ} (z : graphSpace L T) (t : ℝ) : ℝ := (z.1 : ℝ → ℝ → StateValue) 0 t 2

/-- The time derivative at the time `t`, as an element of the target of `𝔾`. -/
def rateOf {L T : ℝ} (z : graphSpace L T) (t s : ℝ) : ℝ² × ℝ :=
  (derivWithin (fun t ↦ graphOf z t s) (Icc 0 T) t, derivWithin (meanOf z) (Icc 0 T) t)

/-- The jet of `z` at the time `t`. -/
def jetOf {L T : ℝ} (z : graphSpace L T) (t s : ℝ) : StateJet := stateJet (graphOf z t) (meanOf z t) s

/-- The seminorms of the Nash–Moser grades: `𝔛^{40 + 20 n}` for the unknown. -/
def graphSeminorm {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (n : ℕ) : Seminorm ℝ (graphSpace L T) :=
  (pathSeminorm hL hT (40 + 20 * n)).comp (graphSpace L T).subtype

/-- `M` are the seminorms `𝔜^{40 + 20 n}` of the data `(h, y₀)`. -/
def IsDataSeminorm {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (M : ℕ → Seminorm ℝ (graphSpace L T × initialSpace L)) : Prop :=
  ∀ n d, M n d = graphSeminorm hL hT n d.1 + circleNorm L (40 + 20 * n) (d.2 : ℝ → StateValue)

/-- `Φ z = (z_t - 𝒢_ε(t, z), z(0))` for `z` in the low ball. -/
def IsCurveMap {L T : ℝ} [Fact (0 < L)] (hT : 0 < T) (𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)) (δ 𝔠 r : ℝ)
    (b : ℝ → Background) (Φ : graphSpace L T → graphSpace L T × initialSpace L) : Prop :=
  ∀ z, graphSeminorm Fact.out hT 0 z ≤ r → (∀ s, ((Φ z).2 : ℝ → StateValue) s = (z.1 : ℝ → ℝ → StateValue) s 0) ∧
    ∀ t ∈ Icc 0 T, toCircle L (rateOf z t) = 𝔾 (toCircle L fun s ↦ (jetOf z t s, backgroundJet (b t) δ 𝔠 s))
      + toCircle L fun s ↦ (graphOf (Φ z).1 t s, meanOf (Φ z).1 t)

/-- `D z w = (w_t - D_z𝒢_ε(t, z) w, w(0))` for `z` in the low ball. -/
def IsCurveDerivative {L T : ℝ} [Fact (0 < L)] (hT : 0 < T) (𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)) (δ 𝔠 r : ℝ)
    (b : ℝ → Background) (D : graphSpace L T → graphSpace L T → graphSpace L T × initialSpace L) : Prop :=
  ∀ z w, graphSeminorm Fact.out hT 0 z ≤ r → (∀ s, ((D z w).2 : ℝ → StateValue) s = (w.1 : ℝ → ℝ → StateValue) s 0) ∧
    ∀ t ∈ Icc 0 T, toCircle L (rateOf w t) =
      fderiv ℝ 𝔾 (toCircle L fun s ↦ (jetOf z t s, backgroundJet (b t) δ 𝔠 s)) (toCircle L fun s ↦ (jetOf w t s, 0))
      + toCircle L fun s ↦ (graphOf (D z w).1 t s, meanOf (D z w).1 t)

end GPFilament

end
