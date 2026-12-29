/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TerminalTubeJets
import GPFilament.Approximation.CalculusJets
import GPFilament.Approximation.ChartMotionModel

/-! # Commuting the time derivative with the spatial tube jets -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.TerminalTube

open PhaseKernel ProfileUpdate SymbolCalculus ChartMotion

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def timeOp (T : ℝ) (f : (ℝ × ℝ) → ℝ² → E) (p : ℝ × ℝ) (y : ℝ²) : E :=
  derivWithin (fun t ↦ f (p.1,t) y) (Icc 0 T) p.2

private theorem rate_slice {T : ℝ} (hT : 0 < T) {g : ℝ × ℝ → E}
    (hg : ContDiffOn ℝ ∞ g (uSet (Icc 0 T))) {p : ℝ × ℝ} (hp : p ∈ uSet (Icc 0 T)) :
    parameterRate (Icc 0 T) 1 g p = derivWithin (fun t ↦ g (p.1,t)) (Icc 0 T) p.2 := by
  rw [parameterRate_slice (uniqueDiffOn_Icc hT) hg 1 hp]
  exact fderivWithin_derivWithin

private theorem timeOp_eq {T : ℝ} (hT : 0 < T) {D : Set ℝ²} (_hD : IsOpen D)
    {f : (ℝ × ℝ) → ℝ² → E} (hf : ContDiffOn ℝ ∞ (uncurry f) (uSet (Icc 0 T) ×ˢ D))
    {p : ℝ × ℝ} (hp : p ∈ uSet (Icc 0 T)) {y : ℝ²} (hy : y ∈ D) :
    timeOp T f p y = paramOp (uSet (Icc 0 T)) (0,1) f p y :=
  (rate_slice hT (smooth_section_right hf hy) hp).symm

theorem timeOp_smooth {T : ℝ} (hT : 0 < T) {D : Set ℝ²} (hD : IsOpen D)
    {f : (ℝ × ℝ) → ℝ² → E} (hf : ContDiffOn ℝ ∞ (uncurry f) (uSet (Icc 0 T) ×ˢ D)) :
    ContDiffOn ℝ ∞ (uncurry (timeOp T f)) (uSet (Icc 0 T) ×ˢ D) :=
  (smooth_paramOp (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)) hD hf (0,1)).congr
    (fun _ hp ↦ timeOp_eq hT hD hf hp.1 hp.2)

private theorem timeOp_normal {T : ℝ} (hT : 0 < T) {D : Set ℝ²} (hD : IsOpen D)
    {f : (ℝ × ℝ) → ℝ² → E} (hf : ContDiffOn ℝ ∞ (uncurry f) (uSet (Icc 0 T) ×ˢ D))
    {p : ℝ × ℝ} (hp : p ∈ uSet (Icc 0 T)) {y : ℝ²} (hy : y ∈ D) (i : ℕ) :
    iteratedFDeriv ℝ i (timeOp T f p) y =
      parameterRate (Icc 0 T) 1 (fun p ↦ iteratedFDeriv ℝ i (f p) y) p := by
  let U := uSet (Icc 0 T)
  have hu : UniqueDiffOn ℝ U := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have he : EqOn (timeOp T f p) (paramOp U (0,1) f p) D :=
    fun _ hz ↦ timeOp_eq hT hD hf hp hz
  rw [← iteratedFDerivWithin_of_isOpen i hD hy, he.iteratedFDerivWithin i hy,
    iteratedFDerivWithin_of_isOpen i hD hy]
  ext v
  rw [paramOp_iterated_apply hu hD hf hp hy (0,1) v]
  have H := mixed_eval hu hD hf hp hy (fun _ : Fin 1 ↦ ((0,1) : ℝ × ℝ)) v
  rw [iteratedFDerivWithin_one_apply (hu p hp), iteratedFDerivWithin_one_apply (hu p hp)] at H
  exact H

theorem time_spatial_jet {T t s : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T)
    {D : Set ℝ²} (hD : IsOpen D) {f : (ℝ × ℝ) → ℝ² → E}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (uSet (Icc 0 T) ×ˢ D))
    {y : ℝ²} (hy : y ∈ D) (i k : ℕ) :
    derivWithin (fun t ↦ iteratedDeriv k (fun s ↦ iteratedFDeriv ℝ i (f (s,t)) y) s) (Icc 0 T) t =
      iteratedDeriv k (fun s ↦ iteratedFDeriv ℝ i (timeOp T f (s,t)) y) s := by
  let G (p : ℝ × ℝ) := iteratedFDeriv ℝ i (f p) y
  have hG := partial_iterated_smooth (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)) hD hy hf i
  have hI := uniqueDiffOn_Icc hT
  have hS := spatial_iterate_smooth hI hG k
  have H := spatial_iterate_rate hI hG 1 k ht s
  rw [rate_slice hT hS ⟨mem_univ _,ht⟩] at H
  have he : (fun s ↦ parameterRate (Icc 0 T) 1 G (s,t)) =
      (fun s ↦ iteratedFDeriv ℝ i (timeOp T f (s,t)) y) :=
    funext (fun s ↦ (timeOp_normal hT hD hf ⟨mem_univ _,ht⟩ hy i).symm)
  change derivWithin (fun t ↦ iteratedDeriv k (fun s ↦ G (s,t)) s) (Icc 0 T) t =
    iteratedDeriv k (fun s ↦ parameterRate (Icc 0 T) 1 G (s,t)) s at H
  rw [he] at H
  exact H

theorem tubeJet_timeOp {T t s : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T)
    {D : Set ℝ²} (hD : IsOpen D) {f : (ℝ × ℝ) → ℝ² → E}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (uSet (Icc 0 T) ×ˢ D))
    {y : ℝ²} (hy : y ∈ D) (i k q : ℕ) :
    tubeJet T (fun s y t ↦ f (s,t) y) i k (q + 1) s y t =
      tubeJet T (fun s y t ↦ timeOp T f (s,t) y) i k q s y t := by
  unfold tubeJet
  rw [iteratedDerivWithin_succ']
  exact iteratedDerivWithin_congr (fun _ ht ↦ time_spatial_jet hT ht hD hf hy i k) ht

theorem tubeJet_eqOn {T s t : ℝ} {D : Set ℝ²} {f g : (ℝ × ℝ) → ℝ² → E}
    (ht : t ∈ Icc 0 T) (hD : IsOpen D) {y : ℝ²} (hy : y ∈ D)
    (he : EqOn (uncurry f) (uncurry g) (uSet (Icc 0 T) ×ˢ D)) (i k q : ℕ) :
    tubeJet T (fun s y t ↦ f (s,t) y) i k q s y t =
      tubeJet T (fun s y t ↦ g (s,t) y) i k q s y t := by
  unfold tubeJet
  refine iteratedDerivWithin_congr (fun u hu ↦ ?_) ht
  congr 1
  funext v
  rw [← iteratedFDerivWithin_of_isOpen i hD hy, ← iteratedFDerivWithin_of_isOpen i hD hy]
  have hfg : EqOn (f (v,u)) (g (v,u)) D :=
    fun z hz ↦ he (x := ((v,u),z)) ⟨⟨mem_univ _,hu⟩,hz⟩
  exact hfg.iteratedFDerivWithin i hy

end GPFilament.TerminalTube
