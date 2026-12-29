/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.MovingCalculus
import all GPFilament.Analysis.SchrodingerJets
import GPFilament.Approximation.CalculusJets
import GPFilament.Approximation.ModulationTime

/-! # Reconstructing slab jets from mixed spatial and temporal estimates -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.TerminalBackground

open Sobolev Schrodinger

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ³ × ℝ
local notation "Slab" T => Set.prod (univ : Set ℝ³) (Icc (0 : ℝ) T)
local notation "τ" => ((0,1) : Q)

private theorem dir_congr_slab {T : ℝ} {f g : ℝ³ → ℝ → ℂ}
    (he : EqOn (uncurry f) (uncurry g) (Slab T)) (v : Q) :
    EqOn (uncurry (dir T v f)) (uncurry (dir T v g)) (Slab T) := by
  intro p hp
  change fderivWithin ℝ (uncurry f) (Slab T) p v =
    fderivWithin ℝ (uncurry g) (Slab T) p v
  rw [fderivWithin_congr he (he hp)]

private theorem time_iterate_smooth {T : ℝ} (hT : 0 < T) {f : ℝ³ → ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (Slab T)) (j : ℕ) :
    ContDiffOn ℝ ∞ (uncurry ((dir T τ)^[j] f)) (Slab T) := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact dir_smooth hT τ ih

private theorem time_iterate_eq {T : ℝ} (hT : 0 < T) {f : ℝ³ → ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (Slab T)) (j : ℕ) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ((dir T τ)^[j] f) x t = iteratedDerivWithin j (f x) (Icc 0 T) t := by
  induction j generalizing t with
  | zero => simp only [Function.iterate_zero,id_eq,iteratedDerivWithin_zero]
  | succ j ih =>
    rw [Function.iterate_succ_apply',iteratedDerivWithin_succ]
    have H := Moving.time_eq hT (time_iterate_smooth hT hf j) ht x
    change (dir T τ ((dir T τ)^[j] f)) x t = _ at H
    exact H.trans (derivWithin_congr (fun _ hs ↦ ih hs) (ih ht))

theorem time_jet_sobolev {T : ℝ} (hT : 0 < T) {f : ℝ³ → ℝ → ℂ}
    (hf : IsSlabSobolev T f) (j : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IsSobolevSmooth (fun x ↦ iteratedDerivWithin j (f x) (Icc 0 T) t) := by
  have H (j : ℕ) : IsSlabSobolev T ((dir T τ)^[j] f) := by
    induction j with
    | zero => exact hf
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact Moving.time_sobolev hT ih
  rw [show (fun x ↦ iteratedDerivWithin j (f x) (Icc 0 T) t) =
    (((dir T τ)^[j] f) · t) from funext (fun x ↦ (time_iterate_eq hT hf.1 j x ht).symm)]
  exact Moving.slab_smooth_slice hT (H j) ht

private theorem time_iterate_comm {T : ℝ} (hT : 0 < T) {f : ℝ³ → ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (Slab T)) (j : ℕ) (v : Q) :
    EqOn (uncurry ((dir T τ)^[j] (dir T v f))) (uncurry (dir T v ((dir T τ)^[j] f))) (Slab T) := by
  induction j with
  | zero => exact fun _ _ ↦ rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact (dir_congr_slab ih τ).trans (fun p hp ↦
      dir_comm hT τ v (time_iterate_smooth hT hf j) p.1 hp.2)

private theorem spatial_direction_eval {T : ℝ} (hT : 0 < T) {f : ℝ³ → ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (Slab T)) {t : ℝ} (ht : t ∈ Icc 0 T)
    (x v : ℝ³) :
    dir T (v,0) f x t = fderiv ℝ (f · t) x v := by
  exact (DFunLike.congr_fun (space_hasFDeriv hT hf x ht).fderiv v).symm

private theorem norm_space_direction_jet {f : ℝ³ → ℂ} (hf : ContDiff ℝ ∞ f)
    (v x : ℝ³) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun x ↦ fderiv ℝ f x v) x‖ ≤ ‖iteratedFDeriv ℝ (i+1) f x‖ * ‖v‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun u ↦ ?_
  have h := SymbolCalculus.iterated_eval uniqueDiffOn_univ (mem_univ x) hf.contDiffOn i (Fin.snoc u v)
  simp only [iteratedFDerivWithin_univ,fderivWithin_univ,Fin.init_snoc,Fin.snoc_last] at h
  rw [← h]
  refine ((iteratedFDeriv ℝ (i+1) f x).le_opNorm _).trans_eq ?_
  rw [Fin.prod_univ_castSucc,Fin.snoc_last]
  simp only [Fin.snoc_castSucc]
  ring

set_option maxHeartbeats 1000000 in
private theorem joint_jet_le {T : ℝ} (hT : 0 < T) {f : ℝ³ → ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (Slab T)) {t : ℝ} (ht : t ∈ Icc 0 T)
    (x : ℝ³) (n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hMixed : ∀ i j, i+j ≤ n → ‖iteratedFDeriv ℝ i (fun y ↦ ((dir T τ)^[j] f) y t) x‖ ≤ B) :
    ‖iteratedFDerivWithin ℝ n (uncurry f) (Slab T) (x,t)‖ ≤ (2:ℝ)^n*B := by
  let S := Slab T
  have hu : UniqueDiffOn ℝ S := slab_uniqueDiff hT
  have hp : (x,t) ∈ S := ⟨mem_univ _,ht⟩
  induction n generalizing f B with
  | zero =>
    have H := hMixed 0 0 (by decide)
    simpa only [norm_iteratedFDerivWithin_zero,norm_iteratedFDeriv_zero,Function.iterate_zero,
      id_eq,uncurry_apply_pair,pow_zero,one_mul] using H
  | succ n ih =>
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun u ↦ ?_
    let v := u (Fin.last n)
    let g := dir T (v.1,0) f
    let h := dir T τ f
    have hg := dir_smooth hT (v.1,0) hf
    have hh := dir_smooth hT τ hf
    have hG : ‖iteratedFDerivWithin ℝ n (uncurry g) S (x,t)‖ ≤ 2^n*(B*‖v.1‖) := by
      refine ih hg (mul_nonneg hB (norm_nonneg _)) fun i j hij ↦ ?_
      let f' := (dir T τ)^[j] f
      have hF := time_iterate_smooth hT hf j
      have hs := ModulationTime.space_slice hF ht
      have he : (fun y ↦ ((dir T τ)^[j] g) y t) =
          fun y ↦ fderiv ℝ (f' · t) y v.1 := by
        funext y
        exact (time_iterate_comm hT hf j (v.1,0) (x := (y,t)) ⟨mem_univ _,ht⟩).trans
          (spatial_direction_eval hT hF ht y v.1)
      rw [he]
      exact (norm_space_direction_jet hs v.1 x i).trans
        (mul_le_mul_of_nonneg_right (hMixed (i+1) j (by omega)) (norm_nonneg _))
    have hH : ‖iteratedFDerivWithin ℝ n (uncurry h) S (x,t)‖ ≤ 2^n*B := by
      refine ih hh hB fun i j hij ↦ ?_
      have H := hMixed i (j+1) (by omega)
      rwa [Function.iterate_succ_apply] at H
    have he : EqOn (fun p ↦ fderivWithin ℝ (uncurry f) S p v)
        (uncurry g + v.2 • uncurry h) S := by
      intro p _
      let D := fderivWithin ℝ (uncurry f) S p
      change D v = D (v.1,0) + v.2 • D τ
      rw [← map_smul,← map_add]
      congr 1
      ext <;> simp
    have hhs : ContDiffOn ℝ ∞ (v.2 • uncurry h) S := hh.const_smul v.2
    rw [SymbolCalculus.iterated_eval hu hp hf n u,he.iteratedFDerivWithin n hp,
      iteratedFDerivWithin_add_apply ((hg (x,t) hp).of_le (by simp))
        ((hhs (x,t) hp).of_le (by simp)) hu hp]
    have hScale := iteratedFDerivWithin_const_smul_apply (a := v.2)
      ((hh (x,t) hp).of_le (by simp : (n : ℕ∞ω) ≤ ∞)) hu hp
    rw [hScale,add_apply,smul_apply,
      Fin.prod_univ_castSucc]
    let M := ∏ i, ‖Fin.init u i‖
    have hM : 0 ≤ M := by positivity
    have hG' := ContinuousMultilinearMap.le_of_opNorm_le hG (Fin.init u)
    have hH' := ContinuousMultilinearMap.le_of_opNorm_le hH (Fin.init u)
    have h₁ := mul_le_mul_of_nonneg_right (norm_fst_le v) (show 0 ≤ (2:ℝ)^n*B*M by positivity)
    have h₂ := mul_le_mul_of_nonneg_right (norm_snd_le v) (show 0 ≤ (2:ℝ)^n*B*M by positivity)
    refine (norm_add_le ..).trans ?_
    rw [norm_smul,pow_succ]
    change _ ≤ (2:ℝ)^n*2*B*(M*‖v‖)
    exact (add_le_add hG' (mul_le_mul_of_nonneg_left hH' (norm_nonneg _))).trans
      (by nlinarith only [h₁,h₂])

theorem joint_time_spatial_le {T : ℝ} (hT : 0 < T) {f : ℝ³ → ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (Slab T)) {t : ℝ} (ht : t ∈ Icc 0 T)
    (x : ℝ³) (n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hMixed : ∀ i j, i+j ≤ n →
      ‖iteratedFDeriv ℝ i (fun y ↦ iteratedDerivWithin j (f y) (Icc 0 T) t) x‖ ≤ B) :
    ‖iteratedFDerivWithin ℝ n (uncurry f) (Slab T) (x,t)‖ ≤ (2:ℝ)^n*B :=
  joint_jet_le hT hf ht x n hB fun i j hij ↦ by
    rw [show (fun y ↦ ((dir T τ)^[j] f) y t) = _ from funext (fun y ↦ time_iterate_eq hT hf j y ht)]
    exact hMixed i j hij

end GPFilament.TerminalBackground
