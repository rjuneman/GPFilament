/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.SchrodingerPicard
import all GPFilament.Analysis.SchrodingerPicard
import all GPFilament.Analysis.SchrodingerJets
import all GPFilament.Analysis.SchrodingerMixed
import all GPFilament.Analysis.FreeEnergy
import all GPFilament.Analysis.Sobolev

/-! # Closure operations for spatially Sobolev-Cauchy sequences -/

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

private def SlabEq (T : ℝ) (F G : U) : Prop := ∀ x t, t ∈ Icc 0 T → F x t = G x t

private theorem SlabEq.eqOn {T : ℝ} {F G : U} (h : SlabEq T F G) :
    EqOn (uncurry F) (uncurry G) (slab T) := fun p hp ↦ h p.1 p.2 hp.2

private theorem SlabEq.slice {T : ℝ} {F G : U} (h : SlabEq T F G) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (F · t) = (G · t) := funext fun x ↦ h x t ht

private theorem SlabEq.sobolev {T : ℝ} {F G : U} (he : SlabEq T F G) (hG : IsSlabSobolev T G) :
    IsSlabSobolev T F := by
  refine ⟨hG.1.congr he.eqOn, fun k ↦ ?_⟩
  obtain ⟨A,hA⟩ := hG.2 k
  refine ⟨A, fun t ht ↦ ?_⟩
  have hh (x : ℝ³) : slabJet T k F x t = slabJet T k G x t :=
    iteratedFDerivWithin_congr (𝕜 := ℝ) (x := (x,t)) he.eqOn ⟨mem_univ _,ht⟩ k
  have heq : (fun x ↦ ‖slabJet T k F x t‖^2) = (fun x ↦ ‖slabJet T k G x t‖^2) :=
    funext fun x ↦ congrArg (fun M ↦ ‖M‖^2) (hh x)
  change Integrable (fun x ↦ ‖slabJet T k F x t‖^2) ∧ (∫ x, ‖slabJet T k F x t‖^2) ≤ A
  rw [heq]
  exact hA t ht

private theorem SlabEq.dir {T : ℝ} {F G : U} (he : SlabEq T F G) (v : P) :
    SlabEq T (dir T v F) (dir T v G) := fun x t ht ↦
  congrArg (fun L : P →L[ℝ] ℂ ↦ L v) (fderivWithin_congr he.eqOn (he x t ht))

private theorem dir_add_eq {T : ℝ} (hT : 0 < T) (v : P) {F G : U}
    (hF : ContDiffOn ℝ ∞ (uncurry F) (slab T)) (hG : ContDiffOn ℝ ∞ (uncurry G) (slab T)) :
    SlabEq T (dir T v (F+G)) (dir T v F + dir T v G) := by
  intro x t ht
  change fderivWithin ℝ (uncurry F + uncurry G) (slab T) (x,t) v = _
  rw [fderivWithin_add (slab_uniqueDiff hT (x,t) ⟨mem_univ _,ht⟩)
    ((hF (x,t) ⟨mem_univ _,ht⟩).differentiableWithinAt (by simp))
    ((hG (x,t) ⟨mem_univ _,ht⟩).differentiableWithinAt (by simp))]
  rfl

private theorem dir_sub_eq {T : ℝ} (hT : 0 < T) (v : P) {F G : U}
    (hF : ContDiffOn ℝ ∞ (uncurry F) (slab T)) (hG : ContDiffOn ℝ ∞ (uncurry G) (slab T)) :
    SlabEq T (dir T v (F-G)) (dir T v F - dir T v G) := by
  intro x t ht
  change fderivWithin ℝ (uncurry F - uncurry G) (slab T) (x,t) v = _
  rw [fderivWithin_sub (slab_uniqueDiff hT (x,t) ⟨mem_univ _,ht⟩)
    ((hF (x,t) ⟨mem_univ _,ht⟩).differentiableWithinAt (by simp))
    ((hG (x,t) ⟨mem_univ _,ht⟩).differentiableWithinAt (by simp))]
  rfl

private theorem dir_mul_eq {T : ℝ} (hT : 0 < T) (v : P) {F G : U}
    (hF : ContDiffOn ℝ ∞ (uncurry F) (slab T)) (hG : ContDiffOn ℝ ∞ (uncurry G) (slab T)) :
    SlabEq T (dir T v (F*G)) (dir T v F*G + F*dir T v G) := by
  intro x t ht
  have hp : (x,t) ∈ slab T := ⟨mem_univ _,ht⟩
  have hh := (((hF (x,t) hp).differentiableWithinAt (by simp)).hasFDerivWithinAt.mul
    ((hG (x,t) hp).differentiableWithinAt (by simp)).hasFDerivWithinAt).fderivWithin
      (slab_uniqueDiff hT _ hp)
  have he := congrArg (fun L : P →L[ℝ] ℂ ↦ L v) hh
  refine he.trans ?_
  change F x t * dir T v G x t + G x t * dir T v F x t =
    dir T v F x t * G x t + F x t * dir T v G x t
  ring

private def conjugate (F : U) (x : ℝ³) (t : ℝ) : ℂ := conj (F x t)

private def scale (c : ℂ) (F : U) (x : ℝ³) (t : ℝ) : ℂ := c * F x t

private theorem dir_conj_eq {T : ℝ} (hT : 0 < T) (v : P) {F : U}
    (hF : ContDiffOn ℝ ∞ (uncurry F) (slab T)) :
    SlabEq T (dir T v (conjugate F)) (conjugate (dir T v F)) := by
  intro x t ht
  have hp : (x,t) ∈ slab T := ⟨mem_univ _,ht⟩
  have he := (Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasFDerivWithinAt
    (x,t) ((hF (x,t) hp).differentiableWithinAt (by simp)).hasFDerivWithinAt).fderivWithin
      (slab_uniqueDiff hT _ hp)
  exact congrArg (fun L : P →L[ℝ] ℂ ↦ L v) he

private theorem dir_scale_eq {T : ℝ} (hT : 0 < T) (v : P) (c : ℂ) {F : U}
    (hF : ContDiffOn ℝ ∞ (uncurry F) (slab T)) :
    SlabEq T (dir T v (scale c F)) (scale c (dir T v F)) := by
  intro x t ht
  change fderivWithin ℝ (fun p ↦ c * uncurry F p) (slab T) (x,t) v = _
  rw [fderivWithin_const_mul (slab_uniqueDiff hT (x,t) ⟨mem_univ _,ht⟩)
    ((hF (x,t) ⟨mem_univ _,ht⟩).differentiableWithinAt (by simp))]
  rfl

private theorem scale_bounded (T : ℝ) (c : ℂ) : IsSlabBounded T (fun _ _ ↦ c) := by
  refine ⟨contDiffOn_const, fun k ↦ ⟨‖c‖,fun x t ht ↦ ?_⟩⟩
  cases k with
  | zero => simp [slabJet]
  | succ k =>
    change ‖iteratedFDerivWithin ℝ (k+1) (fun _ : P ↦ c) (slab T) (x,t)‖ ≤ _
    rw [iteratedFDerivWithin_succ_const]
    simp

private theorem dir_bounded {T : ℝ} (hT : 0 < T) (v : P) {a : U}
    (ha : IsSlabBounded T a) : IsSlabBounded T (dir T v a) := by
  refine ⟨dir_smooth hT v ha.1, fun k ↦ ?_⟩
  obtain ⟨A,hA⟩ := ha.2 (k+1)
  exact ⟨‖v‖*A, fun x t ht ↦ (jet_dir_bound hT v ha.1 k x ht).trans
    (mul_le_mul_of_nonneg_left (hA x t ht) (norm_nonneg _))⟩

private def SpatialCauchy (T : ℝ) (W : ℕ → U) : Prop :=
  (∀ n, IsSlabSobolev T (W n)) ∧ ∀ m η, 0 < η → ∃ N, ∀ n ≥ N, ∀ n' ≥ N, ∀ t ∈ Icc 0 T,
    hNorm m ((W n-W n') · t) ≤ η

private theorem SpatialCauchy.congr {T : ℝ} {W V : ℕ → U} (hW : SpatialCauchy T W)
    (he : ∀ n, SlabEq T (V n) (W n)) : SpatialCauchy T V := by
  refine ⟨fun n ↦ (he n).sobolev (hW.1 n), fun m η hη ↦ ?_⟩
  obtain ⟨N,hN⟩ := hW.2 m η hη
  refine ⟨N,fun n hn n' hn' t ht ↦ ?_⟩
  have hh : ((V n-V n') · t) = ((W n-W n') · t) := by
    funext x
    change V n x t - V n' x t = W n x t - W n' x t
    rw [he n x t ht, he n' x t ht]
  rw [hh]
  exact hN n hn n' hn' t ht

private theorem SpatialCauchy.const {T : ℝ} {W : U} (hW : IsSlabSobolev T W) :
    SpatialCauchy T (fun _ ↦ W) := by
  refine ⟨fun _ ↦ hW,fun _ η hη ↦ ⟨0,fun _ _ _ _ _ _ ↦ ?_⟩⟩
  simp [hNorm, hη.le]

private theorem SpatialCauchy.tail {T : ℝ} {W : ℕ → U} (hW : SpatialCauchy T (fun n ↦ W (n+1)))
    (h₀ : IsSlabSobolev T (W 0)) : SpatialCauchy T W := by
  refine ⟨(fun n ↦ match n with | 0 => h₀ | n+1 => hW.1 n), fun m η hη ↦ ?_⟩
  obtain ⟨N,hN⟩ := hW.2 m η hη
  refine ⟨N+1, fun n hn n' hn' t ht ↦ ?_⟩
  cases n with
  | zero => omega
  | succ n =>
    cases n' with
    | zero => omega
    | succ n' => exact hN n (by omega) n' (by omega) t ht

private theorem SpatialCauchy.add {T : ℝ} (hT : 0 < T) {W V : ℕ → U}
    (hW : SpatialCauchy T W) (hV : SpatialCauchy T V) : SpatialCauchy T (fun n ↦ W n + V n) := by
  refine ⟨fun n ↦ slab_add hT (hW.1 n) (hV.1 n), fun m η hη ↦ ?_⟩
  obtain ⟨N,hN⟩ := hW.2 m (η/2) (half_pos hη)
  obtain ⟨M,hM⟩ := hV.2 m (η/2) (half_pos hη)
  refine ⟨max N M,fun n hn n' hn' t ht ↦ ?_⟩
  let f := ((W n-W n') · t)
  let g := ((V n-V n') · t)
  have he : (((W n+V n)-(W n'+V n')) · t) = f+g := by
    funext x
    change W n x t + V n x t - (W n' x t + V n' x t) =
      W n x t - W n' x t + (V n x t - V n' x t)
    ring
  rw [he]
  refine (hNorm_add (space_slice_smooth hT (slab_sub hT (hW.1 n) (hW.1 n')) ht)
    (space_slice_smooth hT (slab_sub hT (hV.1 n) (hV.1 n')) ht) m).trans ?_
  exact (add_le_add (hN n ((le_max_left _ _).trans hn) n' ((le_max_left _ _).trans hn') t ht)
    (hM n ((le_max_right _ _).trans hn) n' ((le_max_right _ _).trans hn') t ht)).trans_eq (by ring)

private theorem SpatialCauchy.mul_coeff {T : ℝ} (hT : 0 < T) {a : U} (ha : IsSlabBounded T a)
    {W : ℕ → U} (hW : SpatialCauchy T W) : SpatialCauchy T (fun n ↦ a*W n) := by
  refine ⟨fun n ↦ (slab_products hT ha (hW.1 n) (hW.1 n)).1, fun m η hη ↦ ?_⟩
  obtain ⟨C,hC,h⟩ := coefficient_multiplier hT ha m
  have hc : 0 < 1+C := by linarith
  obtain ⟨N,hN⟩ := hW.2 m (η/(1+C)) (div_pos hη hc)
  refine ⟨N,fun n hn n' hn' t ht ↦ ?_⟩
  rw [← mul_sub]
  refine (h (slab_sub hT (hW.1 n) (hW.1 n')) t ht).trans
    ((mul_le_mul_of_nonneg_left (hN n hn n' hn' t ht) hC).trans ?_)
  rw [← mul_div_assoc, div_le_iff₀ hc]
  nlinarith

private theorem SpatialCauchy.scale {T : ℝ} (hT : 0 < T) (c : ℂ) {W : ℕ → U}
    (hW : SpatialCauchy T W) : SpatialCauchy T (fun n ↦ Schrodinger.scale c (W n)) :=
  hW.mul_coeff hT (scale_bounded T c)

private theorem SpatialCauchy.sub {T : ℝ} (hT : 0 < T) {W V : ℕ → U}
    (hW : SpatialCauchy T W) (hV : SpatialCauchy T V) : SpatialCauchy T (fun n ↦ W n - V n) := by
  apply (hW.add hT (hV.scale hT (-1))).congr
  intro n x t ht
  change W n x t - V n x t = W n x t + (-1) * V n x t
  ring

private theorem SpatialCauchy.conjugate {T : ℝ} (hT : 0 < T) {W : ℕ → U}
    (hW : SpatialCauchy T W) : SpatialCauchy T (fun n ↦ Schrodinger.conjugate (W n)) := by
  refine ⟨fun n ↦ (slab_products hT (scale_bounded T 0) (hW.1 n) (hW.1 n)).2.2.1, fun m η hη ↦ ?_⟩
  obtain ⟨N,hN⟩ := hW.2 m η hη
  refine ⟨N,fun n hn n' hn' t ht ↦ ?_⟩
  have hh : ((Schrodinger.conjugate (W n)-Schrodinger.conjugate (W n')) · t) =
      fun x ↦ conj ((W n-W n') x t) := by
    funext x
    change conj (W n x t) - conj (W n' x t) = conj (W n x t - W n' x t)
    rw [map_sub]
  rw [hh,hNorm_conj]
  exact hN n hn n' hn' t ht

private theorem SpatialCauchy.spaceDir {T : ℝ} (hT : 0 < T) {W : ℕ → U}
    (hW : SpatialCauchy T W) (i : Fin 3) : SpatialCauchy T (fun n ↦ dir T (Schrodinger.spaceDir i) (W n)) := by
  let v := Schrodinger.spaceDir i
  have hv : ‖v‖ ≤ 1 := (spaceDir_norm i).le
  refine ⟨fun n ↦ dir_sobolev hT v hv (hW.1 n),fun m η hη ↦ ?_⟩
  let δ := η/((m:ℝ)+1)
  have hd : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N,hN⟩ := hW.2 (m+1) δ hd
  refine ⟨N,fun n hn n' hn' t ht ↦ ?_⟩
  have he := (dir_sub_eq hT v (hW.1 n).1 (hW.1 n').1).slice ht
  rw [← he]
  have hs : SpaceBound T (m+1) δ (W n-W n') := fun j hj t ht ↦
    (jet_integral_le_hNorm_sq hj _).trans (pow_le_pow_left₀ (hNorm_nonneg _ _) (hN n hn n' hn' t ht) 2)
  have hb := space_dir_bound hT (slab_sub hT (hW.1 n) (hW.1 n')) (spaceBasis.norm_eq_one i).le hs
  exact (hNorm_le_of_jets hd.le (fun j hj ↦ hb j hj t ht)).trans_eq (by dsimp [δ]; field_simp)

end GPFilament.Schrodinger

end
