/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.SchrodingerCauchy
import all GPFilament.Analysis.SchrodingerCauchy
import all GPFilament.Analysis.SchrodingerPicard
import all GPFilament.Analysis.SchrodingerMixed
import all GPFilament.Analysis.SchrodingerJets
import all GPFilament.Analysis.SchrodingerFourier
import all GPFilament.Analysis.Sobolev

/-! # Time derivatives of the Picard iterates -/

@[expose] public section

open MeasureTheory Set Function Filter
open scoped ContDiff Topology ComplexConjugate

noncomputable section

namespace GPFilament.Schrodinger

open Sobolev

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => ℝ³ × ℝ
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Set.Icc (0 : ℝ) T)
local notation "U" => ℝ³ → ℝ → ℂ

private def timeIter (T : ℝ) : ℕ → U → U
  | 0, W => W
  | n+1, W => timeIter T n (dir T timeDir W)

private theorem timeIter_sobolev {T : ℝ} (hT : 0 < T) (n : ℕ) {W : U}
    (hW : IsSlabSobolev T W) : IsSlabSobolev T (timeIter T n W) := by
  induction n generalizing W with
  | zero => exact hW
  | succ n ih => exact ih (dir_sobolev hT timeDir timeDir_norm.le hW)

private theorem SlabEq.timeIter {T : ℝ} (n : ℕ) {W V : U} (he : SlabEq T W V) :
    SlabEq T (Schrodinger.timeIter T n W) (Schrodinger.timeIter T n V) := by
  induction n generalizing W V with
  | zero => exact he
  | succ n ih => exact ih (he.dir timeDir)

private theorem timeIter_dir_comm {T : ℝ} (hT : 0 < T) (n : ℕ) (v : P) {W : U}
    (hW : ContDiffOn ℝ ∞ (uncurry W) (slab T)) :
    SlabEq T (timeIter T n (dir T v W)) (dir T v (timeIter T n W)) := by
  induction n generalizing W with
  | zero => exact fun _ _ _ ↦ rfl
  | succ n ih =>
    have he : SlabEq T (dir T timeDir (dir T v W)) (dir T v (dir T timeDir W)) :=
      fun x t ht ↦ dir_comm hT timeDir v hW x ht
    have hh := he.timeIter n
    exact fun x t ht ↦ (hh x t ht).trans (ih (dir_smooth hT timeDir hW) x t ht)

private def Through (T : ℝ) (k : ℕ) (W : ℕ → U) : Prop :=
  ∀ j ≤ k, SpatialCauchy T (fun n ↦ timeIter T j (W n))

private theorem Through.congr {T : ℝ} {k : ℕ} {W V : ℕ → U} (hW : Through T k W)
    (he : ∀ n, SlabEq T (V n) (W n)) : Through T k V :=
  fun j hj ↦ (hW j hj).congr (fun n ↦ (he n).timeIter j)

private theorem Through.shift {T : ℝ} {k : ℕ} {W : ℕ → U} (hW : Through T k W) :
    Through T k (fun n ↦ W (n+1)) := by
  intro j hj
  have hh := hW j hj
  refine ⟨fun n ↦ hh.1 (n+1),fun m η hη ↦ ?_⟩
  obtain ⟨N,hN⟩ := hh.2 m η hη
  exact ⟨N,fun n hn n' hn' t ht ↦ hN (n+1) (by omega) (n'+1) (by omega) t ht⟩

private theorem Through.tail {T : ℝ} (hT : 0 < T) {k : ℕ} {W : ℕ → U}
    (hW : Through T k (fun n ↦ W (n+1))) (h₀ : IsSlabSobolev T (W 0)) : Through T k W :=
  fun j hj ↦ (hW j hj).tail (timeIter_sobolev hT j h₀)

private theorem Through.const {T : ℝ} (hT : 0 < T) {k : ℕ} {F : U}
    (hF : IsSlabSobolev T F) : Through T k (fun _ ↦ F) :=
  fun j _ ↦ SpatialCauchy.const (timeIter_sobolev hT j hF)

private theorem Through.derivative {T : ℝ} {k : ℕ} {W : ℕ → U} (hW : Through T (k+1) W) :
    Through T k (fun n ↦ dir T timeDir (W n)) :=
  fun j hj ↦ hW (j+1) (by omega)

private theorem Through.add {T : ℝ} (hT : 0 < T) {k : ℕ} {W V : ℕ → U}
    (hW : Through T k W) (hV : Through T k V) : Through T k (fun n ↦ W n + V n) := by
  induction k generalizing W V with
  | zero =>
    intro j hj
    have hj' : j = 0 := by omega
    subst j
    exact (hW 0 le_rfl).add hT (hV 0 le_rfl)
  | succ k ih =>
    intro j hj
    cases j with
    | zero => exact (hW 0 (Nat.zero_le _)).add hT (hV 0 (Nat.zero_le _))
    | succ j =>
      have h := ih hW.derivative hV.derivative
      exact (h j (by omega)).congr (fun n ↦
        (dir_add_eq hT timeDir ((hW 0 (Nat.zero_le _)).1 n).1 ((hV 0 (Nat.zero_le _)).1 n).1).timeIter j)

private theorem Through.mul_coeff {T : ℝ} (hT : 0 < T) {k : ℕ} {a : U}
    (ha : IsSlabBounded T a) {W : ℕ → U} (hW : Through T k W) :
    Through T k (fun n ↦ a*W n) := by
  induction k generalizing a W with
  | zero =>
    intro j hj
    have hj' : j = 0 := by omega
    subst j
    exact (hW 0 le_rfl).mul_coeff hT ha
  | succ k ih =>
    intro j hj
    cases j with
    | zero => exact (hW 0 (Nat.zero_le _)).mul_coeff hT ha
    | succ j =>
      have h₁ := ih (dir_bounded hT timeDir ha) (fun j hj ↦ hW j (by omega))
      have h₂ := ih ha hW.derivative
      exact ((h₁.add hT h₂) j (by omega)).congr (fun n ↦
        (dir_mul_eq hT timeDir ha.1 ((hW 0 (Nat.zero_le _)).1 n).1).timeIter j)

private theorem Through.scale {T : ℝ} (hT : 0 < T) (c : ℂ) {k : ℕ} {W : ℕ → U}
    (hW : Through T k W) : Through T k (fun n ↦ Schrodinger.scale c (W n)) :=
  hW.mul_coeff hT (scale_bounded T c)

private theorem Through.sub {T : ℝ} (hT : 0 < T) {k : ℕ} {W V : ℕ → U}
    (hW : Through T k W) (hV : Through T k V) : Through T k (fun n ↦ W n - V n) :=
  (hW.add hT (hV.scale hT (-1))).congr (fun n x t ht ↦ by
    change W n x t - V n x t = W n x t + (-1:ℂ)*V n x t
    ring)

private theorem Through.conjugate {T : ℝ} (hT : 0 < T) {k : ℕ} {W : ℕ → U}
    (hW : Through T k W) : Through T k (fun n ↦ Schrodinger.conjugate (W n)) := by
  induction k generalizing W with
  | zero =>
    intro j hj
    have hj' : j = 0 := by omega
    subst j
    exact (hW 0 le_rfl).conjugate hT
  | succ k ih =>
    intro j hj
    cases j with
    | zero => exact (hW 0 (Nat.zero_le _)).conjugate hT
    | succ j =>
      exact ((ih hW.derivative) j (by omega)).congr (fun n ↦
        (dir_conj_eq hT timeDir ((hW 0 (Nat.zero_le _)).1 n).1).timeIter j)

private theorem Through.spaceDir {T : ℝ} (hT : 0 < T) {k : ℕ} {W : ℕ → U}
    (hW : Through T k W) (i : Fin 3) : Through T k (fun n ↦ dir T (Schrodinger.spaceDir i) (W n)) :=
  fun j hj ↦ ((hW j hj).spaceDir hT i).congr fun n ↦
    timeIter_dir_comm hT j (Schrodinger.spaceDir i) ((hW 0 (Nat.zero_le _)).1 n).1

private theorem Through.sum {I : Type*} {T : ℝ} (hT : 0 < T) {k : ℕ} {W : I → ℕ → U}
    (s : Finset I) (hW : ∀ i ∈ s, Through T k (W i)) : Through T k (fun n ↦ ∑ i ∈ s, W i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Through.const hT (k := k) (zero_sobolev T))
  | insert i s hi ih =>
    rw [show (fun n ↦ ∑ j ∈ insert i s, W j n) = (fun n ↦ W i n + ∑ j ∈ s, W j n) from
      funext fun _ ↦ Finset.sum_insert hi]
    exact (hW i (Finset.mem_insert_self _ _)).add hT (ih (fun j hj ↦ hW j (Finset.mem_insert_of_mem hj)))

private theorem picard_time_cauchy {c T : ℝ} (hc : 0 < c) (hT : 0 < T) {a b F : U}
    (ha : IsSlabBounded T a) (hb : IsSlabBounded T b) (hF : IsSlabSobolev T F)
    {W : ℕ → U} (hW : SpatialCauchy T W)
    (he : ∀ n, IsSchrodingerSolution c T 0 0 (F-zeroth a b (W n)) (W (n+1))) (k : ℕ) :
    Through T k W := by
  induction k with
  | zero =>
    intro j hj
    have hj' : j = 0 := by omega
    subst j
    exact hW
  | succ k ih =>
    have hZ : Through T k (fun n ↦ zeroth a b (W n)) :=
      (ih.mul_coeff hT ha).add hT ((ih.conjugate hT).mul_coeff hT hb)
    have hL : Through T k (fun n ↦ ∑ i : Fin 3, dir T (spaceDir i) (dir T (spaceDir i) (W (n+1)))) :=
      Through.sum hT Finset.univ fun i _ ↦ (ih.shift.spaceDir hT i).spaceDir hT i
    have hR := ((Through.const hT (k := k) hF).sub hT hZ).sub hT hL
    have hD : Through T k (fun n ↦ dir T timeDir (W (n+1))) :=
      (hR.scale hT (sourceFactor c)).congr fun n x t ht ↦
        time_dir_eq hc hT (hW.1 (n+1)).1 (he n) x ht
    have hD' := hD.tail hT (W := fun n ↦ dir T timeDir (W n)) (dir_sobolev hT timeDir timeDir_norm.le (hW.1 0))
    intro j hj
    cases j with
    | zero => exact hW
    | succ j => exact hD' j (by omega)

end GPFilament.Schrodinger

end
