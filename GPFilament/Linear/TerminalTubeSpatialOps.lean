/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TerminalTubeTimeOps
import GPFilament.Approximation.CalculusJets
import GPFilament.Approximation.ChartMotionModel

/-! # Spatial slices of the time derivatives of a tube field -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.TerminalTube

open PhaseKernel ProfileUpdate SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def axialOp (f : (ℝ × ℝ) → ℝ² → E) (p : ℝ × ℝ) (y : ℝ²) : E :=
  deriv (fun s ↦ f (s,p.2) y) p.1

private theorem axialOp_eq {T : ℝ} (hT : 0 < T) {D : Set ℝ²}
    {f : (ℝ × ℝ) → ℝ² → E} (hf : ContDiffOn ℝ ∞ (uncurry f) (uSet (Icc 0 T) ×ˢ D))
    {p : ℝ × ℝ} (hp : p ∈ uSet (Icc 0 T)) {y : ℝ²} (hy : y ∈ D) :
    axialOp f p y = paramOp (uSet (Icc 0 T)) (1,0) f p y :=
  spatial_deriv_eq (f := fun s t ↦ f (s,t) y) (uniqueDiffOn_Icc hT)
    (smooth_section_right hf hy) p hp

private theorem axialOp_smooth {T : ℝ} (hT : 0 < T) {D : Set ℝ²} (hD : IsOpen D)
    {f : (ℝ × ℝ) → ℝ² → E} (hf : ContDiffOn ℝ ∞ (uncurry f) (uSet (Icc 0 T) ×ˢ D)) :
    ContDiffOn ℝ ∞ (uncurry (axialOp f)) (uSet (Icc 0 T) ×ˢ D) :=
  (smooth_paramOp (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)) hD hf (1,0)).congr
    (fun _ hp ↦ axialOp_eq hT hf hp.1 hp.2)

private theorem axialOp_normal {T t s : ℝ} (hT : 0 < T) {D : Set ℝ²} (hD : IsOpen D)
    {f : (ℝ × ℝ) → ℝ² → E} (hf : ContDiffOn ℝ ∞ (uncurry f) (uSet (Icc 0 T) ×ˢ D))
    (ht : t ∈ Icc 0 T) {y : ℝ²} (hy : y ∈ D) (i : ℕ) :
    iteratedFDeriv ℝ i (axialOp f (s,t)) y =
      deriv (fun u ↦ iteratedFDeriv ℝ i (f (u,t)) y) s := by
  let U := uSet (Icc 0 T)
  have hu : UniqueDiffOn ℝ U := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have hp : (s,t) ∈ U := ⟨mem_univ _,ht⟩
  have he : EqOn (axialOp f (s,t)) (paramOp U (1,0) f (s,t)) D :=
    fun _ hz ↦ axialOp_eq hT hf hp hz
  rw [← iteratedFDerivWithin_of_isOpen i hD hy, he.iteratedFDerivWithin i hy,
    iteratedFDerivWithin_of_isOpen i hD hy]
  have h := spatial_deriv_eq (f := fun s t ↦ iteratedFDeriv ℝ i (f (s,t)) y)
    (uniqueDiffOn_Icc hT) (partial_iterated_smooth hu hD hy hf i) (s,t) hp
  rw [h]
  ext v
  rw [paramOp_iterated_apply hu hD hf hp hy (1,0) v]
  have H := mixed_eval hu hD hf hp hy (fun _ : Fin 1 ↦ ((1,0) : ℝ × ℝ)) v
  rw [iteratedFDerivWithin_one_apply (hu _ hp), iteratedFDerivWithin_one_apply (hu _ hp)] at H
  exact H

theorem spatial_slice {T t s : ℝ} (hT : 0 < T) {D : Set ℝ²} (hD : IsOpen D)
    {f : (ℝ × ℝ) → ℝ² → E} (hf : ContDiffOn ℝ ∞ (uncurry f) (uSet (Icc 0 T) ×ˢ D))
    (ht : t ∈ Icc 0 T) {y : ℝ²} (hy : y ∈ D) (i k : ℕ) :
    iteratedDeriv k (fun s ↦ iteratedFDeriv ℝ i (f (s,t)) y) s =
      iteratedFDeriv ℝ i (fun z ↦ iteratedDeriv k (fun u ↦ f (u,t) z) s) y := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ']
    change iteratedDeriv k (deriv (fun s ↦ iteratedFDeriv ℝ i (f (s,t)) y)) s =
      iteratedFDeriv ℝ i (fun z ↦ iteratedDeriv (k+1) (fun u ↦ f (u,t) z) s) y
    rw [show deriv (fun s ↦ iteratedFDeriv ℝ i (f (s,t)) y) =
      fun s ↦ iteratedFDeriv ℝ i (axialOp f (s,t)) y from
      funext (fun s ↦ (axialOp_normal hT hD hf ht hy i (s := s)).symm)]
    rw [ih (axialOp_smooth hT hD hf)]
    simp only [axialOp, iteratedDeriv_succ']

theorem tubeJet_spatial_slice {T t s : ℝ} (hT : 0 < T) {D : Set ℝ²} (hD : IsOpen D)
    {f : (ℝ × ℝ) → ℝ² → E} (hf : ContDiffOn ℝ ∞ (uncurry f) (uSet (Icc 0 T) ×ˢ D))
    (ht : t ∈ Icc 0 T) {y : ℝ²} (hy : y ∈ D) (i k q : ℕ) :
    tubeJet T (fun s y t ↦ f (s,t) y) i k q s y t =
      iteratedFDeriv ℝ i (fun z ↦ iteratedDeriv k
        (fun u ↦ iteratedDerivWithin q (fun v ↦ f (u,v) z) (Icc 0 T) t) s) y := by
  induction q generalizing f with
  | zero =>
    simp only [iteratedDerivWithin_zero, tubeJet]
    exact spatial_slice hT hD hf ht hy i k
  | succ q ih =>
    rw [tubeJet_timeOp hT ht hD hf hy, ih (timeOp_smooth hT hD hf)]
    simp only [iteratedDerivWithin_succ', timeOp]

end GPFilament.TerminalTube
