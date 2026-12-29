/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.MovingDensity
import GPFilament.Approximation.StageRegularSlab
import GPFilament.Analysis.SobolevJets
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! # Material differentiation on the closed slab -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.ResidualReserve

open StageRegular

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => ℝ³ × ℝ
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Icc (0 : ℝ) T)

def transportDirection (Y : ℝ³ → ℝ → ℝ³) (q : P) : P := (Y q.1 q.2,1)

def material (T : ℝ) (Y : ℝ³ → ℝ → ℝ³) (F : ℝ³ → ℝ → ℂ) : ℝ³ → ℝ → ℂ :=
  fun x t ↦ fderivWithin ℝ (uncurry F) (slab T) (x,t) (transportDirection Y (x,t))

theorem spatial_part {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {F : P → E} (hF : ContDiffOn ℝ ∞ F (slab T))
    {t : ℝ} (ht : t ∈ Icc 0 T) (x v : ℝ³) :
    fderivWithin ℝ F (slab T) (x,t) (v,0) = fderiv ℝ (fun y ↦ F (y,t)) x v := by
  have ha := (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t).hasFDerivWithinAt (s := (univ : Set ℝ³))
  have hf := ((hF (x,t) ⟨mem_univ _,ht⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hm : MapsTo (fun y : ℝ³ ↦ (y,t)) univ (slab T) := fun y _ ↦ ⟨mem_univ y,ht⟩
  have H := (hf.comp x ha hm).fderivWithin uniqueDiffWithinAt_univ
  rw [fderivWithin_univ] at H
  exact (congrArg (fun A : ℝ³ →L[ℝ] E ↦ A v) H).symm

theorem along_parts {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 < T) {F : P → E} (hF : ContDiffOn ℝ ∞ F (slab T))
    {t : ℝ} (ht : t ∈ Icc 0 T) (x v : ℝ³) :
    fderivWithin ℝ F (slab T) (x,t) (v,1) =
      derivWithin (fun s ↦ F (x,s)) (Icc 0 T) t + fderiv ℝ (fun y ↦ F (y,t)) x v := by
  rw [show (v,(1 : ℝ)) = (0,1)+(v,0) by simp,map_add,spatial_part hF ht]
  exact congrArg (· + _) (time_direction hT (W := univ) (p := (x,t)) ⟨mem_univ _,ht⟩ hF)

theorem material_eq {T : ℝ} (hT : 0 < T) {Y : ℝ³ → ℝ → ℝ³} {F : ℝ³ → ℝ → ℂ}
    (hF : ContDiffOn ℝ ∞ (uncurry F) (slab T)) {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ³) :
    backgroundDefect T F Y 0 x t = material T Y F x t := by
  unfold material transportDirection backgroundDefect
  rw [along_parts hT hF ht]
  simp

theorem direction_smooth {T : ℝ} {Y : ℝ³ → ℝ → ℝ³} (hY : ContDiffOn ℝ ∞ (uncurry Y) (slab T)) :
    ContDiffOn ℝ ∞ (transportDirection Y) (slab T) :=
  hY.prodMk contDiffOn_const

theorem material_smooth {T : ℝ} (hT : 0 < T) {Y : ℝ³ → ℝ → ℝ³} {F : ℝ³ → ℝ → ℂ}
    (hY : ContDiffOn ℝ ∞ (uncurry Y) (slab T)) (hF : ContDiffOn ℝ ∞ (uncurry F) (slab T)) :
    ContDiffOn ℝ ∞ (uncurry (material T Y F)) (slab T) :=
  (hF.fderivWithin (Sobolev.slab_uniqueDiff hT) (by simp)).clm_apply (direction_smooth hY)

theorem material_iter_eq {T : ℝ} (hT : 0 < T) {Y : ℝ³ → ℝ → ℝ³} {F : ℝ³ → ℝ → ℂ}
    (hY : ContDiffOn ℝ ∞ (uncurry Y) (slab T)) (hF : ContDiffOn ℝ ∞ (uncurry F) (slab T))
    (j : ℕ) :
    let D : (ℝ³ → ℝ → ℂ) → ℝ³ → ℝ → ℂ := fun f ↦ backgroundDefect T f Y 0
    ∀ t ∈ Icc 0 T, ∀ x, D^[j] F x t = (material T Y)^[j] F x t := by
  let D : (ℝ³ → ℝ → ℂ) → ℝ³ → ℝ → ℂ := fun f ↦ backgroundDefect T f Y 0
  have hMs (k : ℕ) : ContDiffOn ℝ ∞ (uncurry ((material T Y)^[k] F)) (slab T) := by
    induction k with
    | zero => exact hF
    | succ k ih => rw [Function.iterate_succ_apply']; exact material_smooth hT hY ih
  change ∀ t ∈ Icc 0 T, ∀ x, D^[j] F x t = (material T Y)^[j] F x t
  induction j with
  | zero => simp
  | succ j ih =>
    intro t ht x
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    change backgroundDefect T (D^[j] F) Y 0 x t = _
    have htEq : derivWithin (D^[j] F x) (Icc 0 T) t =
        derivWithin ((material T Y)^[j] F x) (Icc 0 T) t :=
      derivWithin_congr (fun s hs ↦ ih s hs x) (ih t ht x)
    have hxEq : (fun y ↦ D^[j] F y t) = fun y ↦ (material T Y)^[j] F y t :=
      funext (ih t ht)
    simpa [backgroundDefect,htEq,hxEq] using
      (material_eq (Y := Y) hT (hMs j) ht x)

theorem acceleration_eq {T : ℝ} (hT : 0 < T) {Y : ℝ³ → ℝ → ℝ³}
    (hY : ContDiffOn ℝ ∞ (uncurry Y) (slab T)) {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ³) :
    fderivWithin ℝ (transportDirection Y) (slab T) (x,t) (transportDirection Y (x,t)) =
      (derivWithin (Y x) (Icc 0 T) t + fderiv ℝ (Y · t) x (Y x t),0) := by
  have h := (((hY (x,t) ⟨mem_univ _,ht⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt.prodMk
    (hasFDerivWithinAt_const (1 : ℝ) (x,t) (slab T))).fderivWithin
      (Sobolev.slab_uniqueDiff hT (x,t) ⟨mem_univ _,ht⟩)
  change fderivWithin ℝ (transportDirection Y) (slab T) (x,t) = _ at h
  rw [h]
  change ((fderivWithin ℝ (uncurry Y) (slab T) (x,t)) (Y x t,1), (0 : ℝ)) = _
  rw [along_parts hT hY ht]
  rfl

theorem material_twice {T : ℝ} (hT : 0 < T) {Y : ℝ³ → ℝ → ℝ³} {F : ℝ³ → ℝ → ℂ}
    (hY : ContDiffOn ℝ ∞ (uncurry Y) (slab T)) (hF : ContDiffOn ℝ ∞ (uncurry F) (slab T))
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ³) :
    let W := transportDirection Y (x,t)
    let L := fderivWithin ℝ (uncurry F) (slab T)
    material T Y (material T Y F) x t =
      L (x,t) (derivWithin (Y x) (Icc 0 T) t + fderiv ℝ (Y · t) x (Y x t),0) +
        fderivWithin ℝ L (slab T) (x,t) W W := by
  intro W L
  have hu := Sobolev.slab_uniqueDiff hT
  have hp : (x,t) ∈ slab T := ⟨mem_univ _,ht⟩
  have hLs : ContDiffOn ℝ ∞ L (slab T) := hF.fderivWithin hu (by simp)
  have h := fderivWithin_clm_apply (hu _ hp)
    ((hLs _ hp).differentiableWithinAt (by simp))
    (((direction_smooth hY) _ hp).differentiableWithinAt (by simp))
  change fderivWithin ℝ (fun q ↦ L q (transportDirection Y q)) (slab T) (x,t) W = _
  rw [h]
  change L (x,t) (fderivWithin ℝ (transportDirection Y) (slab T) (x,t) W) +
    fderivWithin ℝ L (slab T) (x,t) W W = _
  exact congrArg (fun v ↦ L (x,t) v + fderivWithin ℝ L (slab T) (x,t) W W) (acceleration_eq hT hY ht x)

end GPFilament.ResidualReserve

end
