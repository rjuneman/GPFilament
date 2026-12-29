/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateCut

/-! # The spatial and time derivatives of the retained graph jets -/

@[expose] public noncomputable section

open Function Set
open scoped ContDiff Matrix

namespace GPFilament.Coordinate

open FieldChart FieldRecovery FieldMaps

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {L : ℝ} [Fact (0 < L)]

/-- Shift the retained derivative rows by one and differentiate the constant rows to zero. -/
def shiftedInput (m : ℕ) (hm : m < 9) (u : InputJet) : InputJet :=
  ((fun i ↦ if hi : i.val < m then u.1.1 ⟨i.val+1, by omega⟩ else 0,0),
    (fun i j ↦ if hi : i.val < m then if j.val < 3 then u.2.1 ⟨i.val+1, by omega⟩ j else 0 else 0,0,0))

theorem shiftedInput_smooth (m : ℕ) (hm : m < 9) : ContDiff ℝ ∞ (shiftedInput m hm) := by
  refine ((contDiff_pi.mpr fun i ↦ ?_).prodMk contDiff_const).prodMk
    ((contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ ?_).prodMk contDiff_const)
  · by_cases hi : i.val < m
    · have h : ContDiff ℝ ∞ (fun x : InputJet ↦ x.1.1 ⟨i.val+1, by omega⟩) :=
        (contDiff_apply ℝ (fun _ : Fin 9 ↦ ℝ²) _).comp contDiff_fst.fst
      simpa only [dite_eq_left hi] using h
    · simpa only [dite_eq_right hi] using (contDiff_const (c := (0 : ℝ²)))
  · by_cases hi : i.val < m
    · by_cases hj : j.val < 3
      · have h : ContDiff ℝ ∞ (fun x : InputJet ↦ x.2.1 ⟨i.val+1, by omega⟩ j) :=
          (contDiff_apply ℝ (fun _ : Fin 6 ↦ ℝ³) j).comp
            ((contDiff_apply ℝ (fun _ : Fin 11 ↦ Fin 6 → ℝ³) _).comp contDiff_snd.fst)
        simpa only [dite_eq_left hi, ite_eq_left hj] using h
      · simpa only [dite_eq_left hi, ite_eq_right hj] using (contDiff_const (c := (0 : ℝ³)))
    · simpa only [dite_eq_right hi] using (contDiff_const (c := (0 : ℝ³)))

/-- The shift of derivative rows is a bounded linear map. -/
def shiftedInputCLM (m : ℕ) (hm : m < 9) : InputJet →L[ℝ] InputJet :=
  (show InputJet →ₗ[ℝ] InputJet from
    { toFun := shiftedInput m hm
      map_add' := fun u v ↦ by
        refine Prod.ext (Prod.ext ?_ (by simp [shiftedInput])) (Prod.ext ?_ (by simp [shiftedInput]))
        · funext i
          by_cases hi : i.val < m <;> simp [shiftedInput,hi]
        · funext i j
          by_cases hi : i.val < m <;> by_cases hj : j.val < 3 <;> simp [shiftedInput,hi,hj]
      map_smul' := fun c u ↦ by
        refine Prod.ext (Prod.ext ?_ (by simp [shiftedInput])) (Prod.ext ?_ (by simp [shiftedInput]))
        · funext i
          by_cases hi : i.val < m <;> simp [shiftedInput,hi]
        · funext i j
          by_cases hi : i.val < m <;> by_cases hj : j.val < 3 <;> simp [shiftedInput,hi,hj] }).toContinuousLinearMap

theorem shiftedInput_cut (m k : ℕ) (hm : m < 9) (hk : m < k) (u : InputJet) :
    shiftedInput m hm (truncateInput k u) = shiftedInput m hm u := by
  refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)
  · funext i
    by_cases hi : i.val < m
    · have h' : i.val + 1 < k := by omega
      simp [shiftedInput,truncateInput,hi,h']
    · simp [shiftedInput,hi]
  · funext i j
    by_cases hi : i.val < m
    · have h' : i.val + 1 < k := by omega
      by_cases hj : j.val < 3 <;> simp [shiftedInput,truncateInput,hi,hj,h']
    · simp [shiftedInput,hi]

theorem norm_shiftedInput_le (m : ℕ) (hm : m < 9) (u : InputJet) : ‖shiftedInput m hm u‖ ≤ ‖u‖ := by
  have hr : 0 ≤ ‖u‖ := norm_nonneg _
  have hnorm : ‖shiftedInput m hm u‖ =
      max ‖(shiftedInput m hm u).1.1‖ ‖(shiftedInput m hm u).2.1‖ := by
    simp [Prod.norm_def,shiftedInput]
  rw [hnorm,max_le_iff]
  refine ⟨?_,?_⟩
  · refine (pi_norm_le_iff_of_nonneg hr).mpr fun i ↦ ?_
    by_cases hi : i.val < m
    · simp only [shiftedInput,dite_eq_left hi]
      exact ((norm_le_pi_norm u.1.1 _).trans (norm_fst_le u.1)).trans (norm_fst_le u)
    · simp [shiftedInput,hi]
  · refine (pi_norm_le_iff_of_nonneg hr).mpr fun i ↦ (pi_norm_le_iff_of_nonneg hr).mpr fun j ↦ ?_
    by_cases hi : i.val < m
    · by_cases hj : j.val < 3
      · simp only [shiftedInput,dite_eq_left hi,ite_eq_left hj]
        exact (((norm_le_pi_norm _ j).trans (norm_le_pi_norm u.2.1 _)).trans (norm_fst_le u.2)).trans (norm_snd_le u)
      · simp [shiftedInput,hi,hj]
    · simp [shiftedInput,hi]

def shiftRows (m : ℕ) (hm : m < 9) (u : Path L InputJet) : Path L InputJet :=
  superposition univ (shiftedInput m hm) u

theorem shiftRows_built (m : ℕ) (hm : m < 9) : Built (L := L) univ (shiftRows m hm) :=
  Built.global (shiftedInput_smooth m hm)

/-- Four rows of the time derivative of the geometry, using the rates in the linear jet. -/
def geometryRate (u : LinearJet) : InputJet :=
  ((fun i ↦ if hi : i.val < 4 then u.2.1 ⟨i.val, by omega⟩ else 0,u.2.2),
    (fun i j ↦ if hi : i.val < 4 then
      ![u.1.2.1 ⟨i.val+1, by omega⟩ 3, u.1.2.1 i 4, u.1.2.1 i 5,0,0,0] j else 0,0,0))

theorem geometryRate_smooth : ContDiff ℝ ∞ geometryRate := by
  refine ((contDiff_pi.mpr fun i ↦ ?_).prodMk contDiff_snd.snd).prodMk
    ((contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ ?_).prodMk contDiff_const)
  · by_cases hi : i.val < 4
    · have h : ContDiff ℝ ∞ (fun u : LinearJet ↦ u.2.1 ⟨i.val, by omega⟩) :=
        (contDiff_apply ℝ (fun _ : Fin 5 ↦ ℝ²) _).comp contDiff_snd.fst
      simpa only [dite_eq_left hi] using h
    · simpa only [dite_eq_right hi] using (contDiff_const (c := (0 : ℝ²)))
  · by_cases hi : i.val < 4
    · have h (a : Fin 11) (b : Fin 6) : ContDiff ℝ ∞ (fun u : LinearJet ↦ u.1.2.1 a b) :=
        (contDiff_apply ℝ (fun _ : Fin 6 ↦ ℝ³) b).comp
          ((contDiff_apply ℝ (fun _ : Fin 11 ↦ Fin 6 → ℝ³) a).comp contDiff_fst.snd.fst)
      simp only [dite_eq_left hi]
      fin_cases j
      · exact h ⟨i.val+1, by omega⟩ 3
      · exact h i 4
      · exact h i 5
      · exact contDiff_const
      · exact contDiff_const
      · exact contDiff_const
    · simpa only [dite_eq_right hi] using (contDiff_const (c := (0 : ℝ³)))

def geometryRateCircle (u : Path L LinearJet) : Path L InputJet :=
  superposition univ geometryRate u

theorem geometryRateCircle_built : Built (L := L) univ geometryRateCircle :=
  Built.global geometryRate_smooth

private def geometryColumn (b : Background) (j : Fin 6) : ℝ → ℝ³ :=
  ![deriv b.c,b.e₁,b.e₂,b.c',b.e₁',b.e₂'] j

omit [Fact (0 < L)] in
private theorem geometryColumn_smooth {a : ℝ} {b : Background} (hb : b.IsSmooth L a) (j : Fin 6) :
    ContDiff ℝ ∞ (geometryColumn b j) := by
  fin_cases j
  · exact Field.smooth_deriv hb.loop.framed.smooth
  · exact hb.loop.framed.smooth_fst
  · exact hb.loop.framed.smooth_snd
  · exact hb.c'.smooth
  · exact hb.e₁'.smooth
  · exact hb.e₂'.smooth

private theorem backgroundJet_geometryColumn (b : Background) (δ 𝔠 s : ℝ) (i : Fin 11) (j : Fin 6) :
    (backgroundJet b δ 𝔠 s).1 i j = iteratedDeriv i.val (geometryColumn b j) s := by
  fin_cases j <;> rfl

omit [Fact (0 < L)] in
theorem hasDerivAt_cutInput_jet {a : ℝ} {b : Background} (hb : b.IsSmooth L a)
    {f : ℝ → ℝ²} (hf : ContDiff ℝ ∞ f) (β δ 𝔠 : ℝ) (m : ℕ) (hm : m < 9) (s : ℝ) :
    HasDerivAt (fun x ↦ truncateInput m (stateJet f β x, backgroundJet b δ 𝔠 x))
      (shiftedInput m hm (stateJet f β s, backgroundJet b δ 𝔠 s)) s := by
  refine ((hasDerivAt_pi.mpr fun i ↦ ?_).prodMk (hasDerivAt_const s β)).prodMk
    ((hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_).prodMk (hasDerivAt_const s (δ,𝔠)))
  · by_cases hi : i.val < m
    · have h₁ := ((iterated_smooth hf i.val).differentiable (by simp) s).hasDerivAt
      rw [← iteratedDeriv_succ] at h₁
      simpa only [stateJet, derivs, ite_eq_left hi, dite_eq_left hi] using h₁
    · simpa only [ite_eq_right hi, dite_eq_right hi] using (hasDerivAt_const s (0 : ℝ²))
  · by_cases hi : i.val < m
    · by_cases hj : j.val < 3
      · have h₁ := ((iterated_smooth (geometryColumn_smooth hb j) i.val).differentiable (by simp) s).hasDerivAt
        rw [← iteratedDeriv_succ] at h₁
        have hij : i.val < m ∧ j.val < 3 := ⟨hi,hj⟩
        simpa only [ite_eq_left hij, dite_eq_left hi, ite_eq_left hj, backgroundJet_geometryColumn] using h₁
      · simpa only [ite_eq_right (not_and_of_not_right _ hj), dite_eq_left hi, ite_eq_right hj] using
          (hasDerivAt_const s (0 : ℝ³))
    · simpa only [ite_eq_right (not_and_of_not_left _ hi), dite_eq_right hi] using (hasDerivAt_const s (0 : ℝ³))

omit [Fact (0 < L)] in
theorem hasDerivAt_shiftedInput_jet {a : ℝ} {b : Background} (hb : b.IsSmooth L a)
    {f : ℝ → ℝ²} (hf : ContDiff ℝ ∞ f) (β δ 𝔠 : ℝ) (s : ℝ) :
    HasDerivAt (fun x ↦ shiftedInput 3 (by decide) (stateJet f β x, backgroundJet b δ 𝔠 x))
      (shiftedInput 3 (by decide) (shiftedInput 4 (by decide) (stateJet f β s, backgroundJet b δ 𝔠 s))) s := by
  have h := (shiftedInputCLM 3 (by decide)).hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_cutInput_jet hb hf β δ 𝔠 4 (by decide) s)
  change HasDerivAt (fun x ↦ shiftedInput 3 (by decide) (truncateInput 4 (stateJet f β x, backgroundJet b δ 𝔠 x)))
    (shiftedInput 3 (by decide) (shiftedInput 4 (by decide) (stateJet f β s, backgroundJet b δ 𝔠 s))) s at h
  simpa only [shiftedInput_cut 3 4 (by decide) (by decide)] using h

end GPFilament.Coordinate
