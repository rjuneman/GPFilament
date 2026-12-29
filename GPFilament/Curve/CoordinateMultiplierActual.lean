/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateConstraint
public import GPFilament.Curve.CoordinateRetained

/-! # Fourier multiplication on retained graph jets -/

@[expose] public noncomputable section

open Function Set
open scoped ContDiff

namespace GPFilament.Coordinate

open FieldChart FieldRecovery FieldMaps OpMatrix

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)
local notation "EndC" => (ℂ³ →L[ℂ] ℂ³)

variable {L : ℝ} [Fact (0 < L)]

/-- A matrix assembled from the retained jet pair acts by its pointwise coefficient on smooth fields. -/
theorem multiplierMatrix_retained_action {U : Set (Path L InputJet)} (hU : IsOpen U)
    {G : Path L InputJet → Path L EndC} (hG : Built U G)
    (htr : ∀ a, MapsTo (translateCircle a) U U)
    {a δ 𝔠 β : ℝ} {b : Background} (hb : b.IsSmooth L a)
    {f : ℝ → ℝ²} (hf : IsSmoothPeriodic L f) {m : ℕ} (hm : m < 9)
    (hu : retainedField m (input L b f β δ 𝔠) ∈ U)
    {z : ℝ → ℂ³} (hz : IsSmoothPeriodic L z) :
    let u := input L b f β δ 𝔠
    let C := G (retainedField m u)
    (multiplierMatrix G (retainedField m u,shiftedField m hm u)).apply (AddCircle.fourierCoeff (toCircle L z)) =
      AddCircle.fourierCoeff (toCircle L fun s ↦ C (s : AddCircle L) (z s)) := by
  intro u C
  obtain ⟨hp,hp₀,hp₁⟩ := retainedField_actual (β := β) (δ := δ) (𝔠 := 𝔠) hb hf m hm
  let p (s : ℝ) := truncateFieldRows m (stateJet f β s,backgroundJet b δ 𝔠 s)
  have he : TranslationEquivariant U G := fun a v hv ↦ ⟨htr a hv,hG.2 a v hv⟩
  have hpU : toCircle L p ∈ U := hp₀ ▸ hu
  have hC : IsSmoothPeriodic L (fun s : ℝ ↦ C (s : AddCircle L)) := by
    change IsSmoothPeriodic L (fun s : ℝ ↦ G (retainedField m u) (s : AddCircle L))
    rw [hp₀]
    exact smooth_periodic_evaluation hG.1 he hp hpU
  have hJ : coefficientJet G (retainedField m u) (shiftedField m hm u) =
      toCircle L (fun s : ℝ ↦ (C (s : AddCircle L),deriv (fun x : ℝ ↦ C (x : AddCircle L)) s)) := by
    have hc (s : ℝ) : G (toCircle L p) (s : AddCircle L) = C (s : AddCircle L) := by
      change G (toCircle L p) (s : AddCircle L) = G (retainedField m u) (s : AddCircle L)
      rw [hp₀]
    rw [hp₀,hp₁]
    exact coefficientJet_actual hU hG.1 he hp hpU hc
  change (multiplication L (coefficientJet G (retainedField m u) (shiftedField m hm u))).apply
    (AddCircle.fourierCoeff (toCircle L z)) = _
  rw [hJ]
  exact multiplication_action (hC.smooth.of_le (by simp)) hC.periodic hz

theorem multiplierMatrix_coordinate_eq {U : Set (Path L InputJet)} (hU : IsOpen U)
    {G : Path L InputJet → Path L EndC} (hG : Built U G)
    (htr : ∀ a, MapsTo (translateCircle a) U U)
    {a δ 𝔠 β : ℝ} {b : Background} (hb : b.IsSmooth L a)
    {f : ℝ → ℝ²} (hf : IsSmoothPeriodic L f) {C : ℝ → EndC}
    (hu : (coordinateInput (input L b f β δ 𝔠)).1 ∈ U)
    (he : ∀ s : ℝ, G (coordinateInput (input L b f β δ 𝔠)).1 (s : AddCircle L) = C s) :
    multiplierMatrix G (coordinateInput (input L b f β δ 𝔠)) = multiplyField (L := L) C := by
  let u := input L b f β δ 𝔠
  obtain ⟨hp,hp₀⟩ := coordinateInput_actual (β := β) (δ := δ) (𝔠 := 𝔠) hb hf.smooth hf.periodic
  have hpt : toCircle L (fun s ↦ truncateInput 3 (stateJet f β s,backgroundJet b δ 𝔠 s)) ∈ U := by
    rw [hp₀] at hu
    exact hu
  have hEq : ∀ s : ℝ,
      G (toCircle L (fun s ↦ truncateInput 3 (stateJet f β s,backgroundJet b δ 𝔠 s))) (s : AddCircle L) = C s :=
    fun s ↦ (congrArg (fun p ↦ G p.1 (s : AddCircle L)) hp₀).symm.trans (he s)
  have hE : TranslationEquivariant U G := fun a v hv ↦ ⟨htr a hv,hG.2 a v hv⟩
  unfold multiplierMatrix multiplyField
  rw [hp₀,coefficientJet_actual hU hG.1 hE hp hpt hEq]

end GPFilament.Coordinate
