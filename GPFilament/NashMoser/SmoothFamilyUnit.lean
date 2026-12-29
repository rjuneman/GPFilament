/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.NashMoser.SmoothFamilyJet

/-! # From estimates on unit directions to the full operator estimates -/

@[expose] public noncomputable section

open Function Filter Asymptotics Set
open scoped Topology BigOperators

namespace GPFilament.NashMoser.SmoothFamily

variable {P X : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [AddCommGroup X] [Module ℝ X]

/-- Tuples whose entries have norm at most one. -/
abbrev UnitDirections (P : Type*) [NormedAddCommGroup P] (j : ℕ) :=
  {v : Fin j → P // ∀ i, ‖v i‖ ≤ 1}

private def unitDirection (x : P) : P := ‖x‖⁻¹ • x

private theorem units_norm (x : P) : ‖unitDirection x‖ ≤ 1 := by
  have hx := norm_nonneg x
  unfold unitDirection
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hx)]
  by_cases h : ‖x‖ = 0
  · simp [h]
  · exact (inv_mul_le_one₀ (lt_of_le_of_ne hx (Ne.symm h))).mpr le_rfl

private theorem units_smul (x : P) : ‖x‖ • unitDirection x = x := by
  by_cases hx : x = 0
  · simp [hx,unitDirection]
  · rw [unitDirection,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul]

private def units {j : ℕ} (v : Fin j → P) : UnitDirections P j :=
  ⟨fun i ↦ unitDirection (v i),fun i ↦ units_norm (v i)⟩

private theorem apply_units {j : ℕ} (F : MultilinearMap (RingHom.id ℝ) (fun _ : Fin j ↦ P) X)
    (v : Fin j → P) : F v = (∏ i, ‖v i‖) • F (units v).1 := by
  simpa only [units,units_smul,RingHom.id_apply] using F.map_smul_univ (fun i ↦ ‖v i‖) (units v).1

private theorem apply_cons_units {j : ℕ} (F : MultilinearMap (RingHom.id ℝ) (fun _ : Fin (j+1) ↦ P) X)
    (h : P) (v : Fin j → P) : F (Fin.cons h v) = (∏ i, ‖v i‖) • F (Fin.cons h (units v).1) := by
  let c : Fin (j+1) → ℝ := Fin.cons 1 fun i ↦ ‖v i‖
  let w : Fin (j+1) → P := Fin.cons h (units v).1
  have H := F.map_smul_univ c w
  have he : (fun i ↦ c i • w i) = Fin.cons h v := by
    funext i
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · simp only [c,w,Fin.cons_zero,one_smul]
    · exact units_smul (v i)
  have hProd : (∏ i, c i) = ∏ i, ‖v i‖ := by
    simp only [c,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,one_mul]
  simpa only [he,RingHom.id_apply,hProd] using H

theorem operator_bound_of_unit {j : ℕ} {p : Seminorm ℝ X}
    {F : MultilinearMap (RingHom.id ℝ) (fun _ : Fin j ↦ P) X} {B : ℝ}
    (h : ∀ v : UnitDirections P j, p (F v.1) ≤ B) (v : Fin j → P) :
    p (F v) ≤ B*∏ i, ‖v i‖ := by
  rw [apply_units F v,map_smul_eq_mul,Real.norm_eq_abs,abs_of_nonneg (Finset.prod_nonneg (fun _ _ ↦ norm_nonneg _)),mul_comm]
  exact mul_le_mul_of_nonneg_right (h (units v)) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)

theorem gradeJet_of_uniform {N : ℕ → Seminorm ℝ X} {V : Set P} {z : P → X} {J : JetSeq P X}
    (h₀ : ∀ a ∈ V, J 0 a ![] = z a)
    (hJ : ∀ n j, ∀ a ∈ V, UniformDeriv (N n) a
      (fun b (v : UnitDirections P j) ↦ J j b v.1)
      (fun h v ↦ J (j+1) a (Fin.cons h v.1))) :
    GradeJetOn N V z J := by
  refine ⟨h₀,?_⟩
  intro n j a ha
  obtain ⟨B,hB,hJ₀⟩ := (hJ n j a ha).value
  refine ⟨⟨B,hB,operator_bound_of_unit hJ₀⟩,?_⟩
  intro e he
  have h := (eventually_uniform_iff (p := fun h (v : UnitDirections P j) ↦
    ‖N n (J j (a+h) v.1-J j a v.1-J (j+1) a (Fin.cons h v.1))‖ ≤ e*‖‖h‖‖)).mp
      ((hJ n j a ha).error.def he)
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨δ,hδ,fun h hh _ v ↦ ?_⟩
  have hv := hδ' (by rwa [dist_zero_right]) (units v)
  rw [Real.norm_of_nonneg (apply_nonneg _ _),Real.norm_of_nonneg (norm_nonneg _)] at hv
  rw [apply_units (J j (a+h)) v,apply_units (J j a) v,apply_cons_units (J (j+1) a) h v,← smul_sub,← smul_sub,
    map_smul_eq_mul,Real.norm_eq_abs,abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _),mul_comm]
  exact mul_le_mul_of_nonneg_right hv (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)

end GPFilament.NashMoser.SmoothFamily

end
