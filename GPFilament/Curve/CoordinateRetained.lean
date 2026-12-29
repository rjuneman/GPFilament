/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateVelocityDerivative

/-! # Comparisons of the retained and differentiated jet rows -/

@[expose] public noncomputable section

open Set
open scoped ContDiff

namespace GPFilament.Coordinate

open FieldChart FieldRecovery FieldMaps

variable {L : ℝ} [Fact (0 < L)]
variable {r σ R K : ℝ} (S : Solver L r σ (R+1) K)

omit [Fact (0 < L)] in
theorem retainedField_retainedField {m n : ℕ} (hmn : m ≤ n) (u : Path L InputJet) :
    retainedField m (retainedField n u) = retainedField m u := by
  apply ContinuousMap.ext
  intro x
  rw [retainedField_apply,retainedField_apply,retainedField_apply]
  refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)
  · funext i
    by_cases h : i.val < m
    · simp [truncateFieldRows,truncateInput,h,h.trans_le hmn]
    · simp [truncateFieldRows,truncateInput,h]
  · funext i
    by_cases h : i.val < m
    · simp [truncateFieldRows,h,h.trans_le hmn]
    · simp [truncateFieldRows,h]

omit [Fact (0 < L)] in
theorem shiftedField_retainedField {m n : ℕ} (hm : m < 9) (hmn : m < n) (u : Path L InputJet) :
    shiftedField m hm (retainedField n u) = shiftedField m hm u := by
  apply ContinuousMap.ext
  intro x
  rw [shiftedField_apply,shiftedField_apply,retainedField_apply]
  refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)
  · funext i
    by_cases h : i.val < m
    · have h' : i.val+1 < n := by omega
      simp [shiftFieldRows,shiftedInput,truncateFieldRows,truncateInput,h,h']
    · simp [shiftFieldRows,shiftedInput,h]
  · funext i j
    by_cases h : i.val < m
    · have h' : i.val+1 < n := by omega
      simp [shiftFieldRows,truncateFieldRows,h,h']
    · simp [shiftFieldRows,h]

omit [Fact (0 < L)] in
theorem shiftRows_retainedField {m n : ℕ} (hm : m < 9) (hmn : m < n) (u : Path L InputJet) :
    shiftRows m hm (retainedField n u) = shiftRows m hm u := by
  apply ContinuousMap.ext
  intro x
  unfold shiftRows
  rw [superposition_apply (shiftedInput_smooth m hm).continuous.continuousOn (fun _ ↦ mem_univ _),
    superposition_apply (shiftedInput_smooth m hm).continuous.continuousOn (fun _ ↦ mem_univ _),
    retainedField_apply]
  refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)
  · funext i
    by_cases h : i.val < m
    · have h' : i.val+1 < n := by omega
      simp [shiftedInput,truncateFieldRows,truncateInput,h,h']
    · simp [shiftedInput,h]
  · funext i j
    by_cases h : i.val < m
    · have h' : i.val+1 < n := by omega
      simp [shiftedInput,truncateFieldRows,h,h']
    · simp [shiftedInput,h]

omit [Fact (0 < L)] in
theorem read_retainedField {n : ℕ} (hn : 2 ≤ n) (u : Path L InputJet) :
    read L (retainedField n u) = read L u := by
  rw [← read_cutInput le_rfl (retainedField n u),cutInput_retainedField hn,read_cutInput le_rfl]

theorem ambientVelocitySpatial_retainedField {n : ℕ} (hn : 4 < n) (u : Path L InputJet) :
    ambientVelocitySpatial S (retainedField n u) = ambientVelocitySpatial S u := by
  unfold ambientVelocitySpatial
  rw [cutInput_retainedField hn.le,shiftRows_retainedField (by decide) hn]

end GPFilament.Coordinate
