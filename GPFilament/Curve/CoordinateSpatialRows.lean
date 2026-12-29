/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateVelocity
public import GPFilament.Curve.CoordinateJetRates
import all GPFilament.Curve.CoordinateJetRates

/-! # Spatial differentiation of the graph and background coefficients -/

@[expose] public noncomputable section

open Function Set
open scoped ContDiff

namespace GPFilament.Coordinate

open FieldChart FieldRecovery FieldMaps

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {L : ℝ} [Fact (0 < L)]
variable {r σ R K : ℝ} (S : Solver L r σ (R+1) K)

/-- Spatial differentiation of the retained state rows and of the relevant background rows. -/
def shiftFieldRows (m : ℕ) (hm : m < 9) (u : InputJet) : InputJet :=
  ((shiftedInput m hm u).1,
    (fun i j ↦ if hi : i.val < m then u.2.1 ⟨i.val+1,by omega⟩ j else 0,0))

theorem shiftFieldRows_smooth (m : ℕ) (hm : m < 9) : ContDiff ℝ ∞ (shiftFieldRows m hm) := by
  refine (contDiff_fst.comp (shiftedInput_smooth m hm)).prodMk
    ((contDiff_pi.mpr fun i ↦ ?_).prodMk contDiff_const)
  by_cases hi : i.val < m
  · have h : ContDiff ℝ ∞ (fun u : InputJet ↦ u.2.1 (⟨i.val+1,by omega⟩ : Fin 11)) :=
      (contDiff_apply ℝ (fun _ : Fin 11 ↦ Fin 6 → ℝ³) _).comp contDiff_snd.fst
    simpa only [dite_eq_left hi] using h
  · simp only [dite_eq_right hi]
    exact contDiff_const (c := (0 : Fin 6 → ℝ³))

/-- Retain all six background columns in the required spatial derivative rows. -/
def truncateFieldRows (m : ℕ) (u : InputJet) : InputJet :=
  ((truncateInput m u).1,(fun i ↦ if i.val < m then u.2.1 i else 0,u.2.2))

theorem truncateFieldRows_smooth (m : ℕ) : ContDiff ℝ ∞ (truncateFieldRows m) := by
  refine (contDiff_fst.comp (truncateInput_smooth m)).prodMk
    ((contDiff_pi.mpr fun i ↦ ?_).prodMk contDiff_snd.snd)
  by_cases hi : i.val < m
  · simp only [ite_eq_left hi]
    exact (contDiff_apply ℝ (fun _ : Fin 11 ↦ Fin 6 → ℝ³) i).comp
        (contDiff_snd.fst : ContDiff ℝ ∞ (fun u : InputJet ↦ u.2.1))
  · simpa only [ite_eq_right hi] using (contDiff_const (c := (0 : Fin 6 → ℝ³)))

def retainedField (m : ℕ) (u : Path L InputJet) : Path L InputJet :=
  superposition univ (truncateFieldRows m) u

def shiftedField (m : ℕ) (hm : m < 9) (u : Path L InputJet) : Path L InputJet :=
  superposition univ (shiftFieldRows m hm) u

theorem retainedField_built (m : ℕ) : Built (L := L) univ (retainedField m) :=
  Built.global (truncateFieldRows_smooth m)

theorem shiftedField_built (m : ℕ) (hm : m < 9) : Built (L := L) univ (shiftedField m hm) :=
  Built.global (shiftFieldRows_smooth m hm)

omit [Fact (0 < L)] in
theorem retainedField_apply (m : ℕ) (u : Path L InputJet) (x : AddCircle L) :
    retainedField m u x = truncateFieldRows m (u x) :=
  superposition_apply (truncateFieldRows_smooth m).continuous.continuousOn (fun _ ↦ mem_univ _) _

omit [Fact (0 < L)] in
theorem shiftedField_apply (m : ℕ) (hm : m < 9) (u : Path L InputJet) (x : AddCircle L) :
    shiftedField m hm u x = shiftFieldRows m hm (u x) :=
  superposition_apply (shiftFieldRows_smooth m hm).continuous.continuousOn (fun _ ↦ mem_univ _) _

omit [Fact (0 < L)] in
theorem hasDerivAt_truncateFieldRows {a : ℝ} {b : Background} (hb : b.IsSmooth L a)
    {f : ℝ → ℝ²} (hf : ContDiff ℝ ∞ f) (β δ 𝔠 : ℝ) (m : ℕ) (hm : m < 9) (s : ℝ) :
    HasDerivAt (fun x ↦ truncateFieldRows m (stateJet f β x,backgroundJet b δ 𝔠 x))
      (shiftFieldRows m hm (stateJet f β s,backgroundJet b δ 𝔠 s)) s := by
  have h := (hasDerivAt_cutInput_jet hb hf β δ 𝔠 m hm s)
  have hF : HasDerivAt (fun x ↦ (truncateInput m (stateJet f β x, backgroundJet b δ 𝔠 x)).1)
      ((shiftedInput m hm (stateJet f β s, backgroundJet b δ 𝔠 s)).1) s :=
    (ContinuousLinearMap.fst ℝ StateJet BackgroundJet).hasFDerivAt.comp_hasDerivAt s h
  refine hF.prodMk ((hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_).prodMk (hasDerivAt_const s (δ,𝔠)))
  by_cases hi : i.val < m
  · have h₁ := ((iterated_smooth (geometryColumn_smooth hb j) i.val).differentiable (by simp) s).hasDerivAt
    rw [← iteratedDeriv_succ] at h₁
    simpa only [truncateFieldRows,shiftFieldRows,ite_eq_left hi,dite_eq_left hi,backgroundJet_geometryColumn] using h₁
  · simpa only [truncateFieldRows,shiftFieldRows,ite_eq_right hi,dite_eq_right hi,Pi.zero_apply] using
      (hasDerivAt_const s (0 : ℝ³))

omit [Fact (0 < L)] in
theorem retainedField_actual {a δ 𝔠 β : ℝ} {b : Background} (hb : b.IsSmooth L a)
    {f : ℝ → ℝ²} (hf : IsSmoothPeriodic L f) (m : ℕ) (hm : m < 9) :
    let p (s : ℝ) := truncateFieldRows m (stateJet f β s,backgroundJet b δ 𝔠 s)
    IsSmoothPeriodic L p ∧ retainedField m (input L b f β δ 𝔠) = toCircle L p ∧
      shiftedField m hm (input L b f β δ 𝔠) = toCircle L (deriv p) := by
  intro p
  have hp : IsSmoothPeriodic L p := ⟨(truncateFieldRows_smooth m).comp (input_smooth hb hf.smooth β δ 𝔠),
    (input_periodic hb hf.periodic β δ 𝔠).comp (truncateFieldRows m)⟩
  refine ⟨hp,?_,?_⟩
  · symm
    exact toCircle_of_pointwise _ fun s ↦ by
      rw [retainedField_apply,input_apply L hb hf.smooth hf.periodic]
  · symm
    exact toCircle_of_pointwise _ fun s ↦ by
      rw [shiftedField_apply,input_apply L hb hf.smooth hf.periodic,
        (hasDerivAt_truncateFieldRows hb hf.smooth β δ 𝔠 m hm s).deriv]

end GPFilament.Coordinate
