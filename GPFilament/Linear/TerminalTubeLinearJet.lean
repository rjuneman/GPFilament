/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TerminalTubeSeparate
public import GPFilament.Linear.TerminalTubeTimeModels

/-! # The mixed tube jets commute with continuous linear maps -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.TerminalTube

open PhaseKernel ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

private theorem time_iter_map {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} (hT : 0 < T)
    {g : ℝ → E} (hg : ContDiffOn ℝ ∞ g (Icc 0 T)) (A : E →L[ℝ] F) (q : ℕ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    iteratedDerivWithin q (fun t ↦ A (g t)) (Icc 0 T) t =
      A (iteratedDerivWithin q g (Icc 0 T) t) := by
  have he := A.iteratedFDerivWithin_comp_left (f := g) (i := q) (hg t ht)
    (uniqueDiffOn_Icc hT) ht (by simp : (q : ℕ∞ω) ≤ ∞)
  exact congrArg (fun M : ℝ [×q]→L[ℝ] F ↦ M (fun _ ↦ 1)) he

theorem tubeJet_linear {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T s t : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T)
    {D : Set ℝ²} (hD : IsOpen D) {f : (ℝ × ℝ) → ℝ² → E}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (uSet (Icc 0 T) ×ˢ D)) (A : E →L[ℝ] F)
    {y : ℝ²} (hy : y ∈ D) (i k q : ℕ) :
    ‖tubeJet T (fun s y t ↦ A (f (s,t) y)) i k q s y t‖ ≤
      ‖A‖ * ‖tubeJet T (fun s y t ↦ f (s,t) y) i k q s y t‖ := by
  let G (p : ℝ × ℝ) (z : ℝ²) := A (f p z)
  have hG : ContDiffOn ℝ ∞ (uncurry G) (uSet (Icc 0 T) ×ˢ D) :=
    A.contDiff.comp_contDiffOn hf
  rw [tubeJet_spatial_slice (f := G) hT hD hG ht hy, tubeJet_spatial_slice hT hD hf ht hy]
  let J (z : ℝ²) := iteratedDeriv k
    (fun u ↦ iteratedDerivWithin q (fun v ↦ f (u,v) z) (Icc 0 T) t) s
  have hJ := slice_spatial_smooth (s := s) hT hD hf ht k q
  have he : EqOn (fun z ↦ iteratedDeriv k
      (fun u ↦ iteratedDerivWithin q (fun v ↦ G (u,v) z) (Icc 0 T) t) s) (A ∘ J) D := by
    intro z hz
    let j (u : ℝ) := iteratedDerivWithin q (fun v ↦ f (u,v) z) (Icc 0 T) t
    have hu (u : ℝ) : ContDiffOn ℝ ∞ (fun v ↦ f (u,v) z) (Icc 0 T) :=
      hf.comp (f := fun v : ℝ ↦ ((u,v),z))
        ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const).contDiffOn
        (fun _ hv ↦ ⟨⟨mem_univ _,hv⟩,hz⟩)
    have h₀ (u : ℝ) : iteratedDerivWithin q (fun v ↦ G (u,v) z) (Icc 0 T) t = A (j u) :=
      time_iter_map hT (hu u) A q ht
    have hSlice (n : ℕ) : ContDiffOn ℝ ∞ (uncurry (fun u v ↦ iteratedDerivWithin n
        (fun t ↦ f (u,t) z) (Icc 0 T) v)) (uSet (Icc 0 T)) := by
      induction n with
      | zero => exact SymbolCalculus.smooth_section_right hf hz
      | succ n ih =>
        simp only [iteratedDerivWithin_succ]
        exact timeRate_smooth (g := fun u v ↦ iteratedDerivWithin n
          (fun t ↦ f (u,t) z) (Icc 0 T) v) hT uniqueDiffOn_univ ih
    have hj : ContDiff ℝ ∞ j := contDiffOn_univ.mp ((hSlice q).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ _ ↦ ⟨mem_univ _,ht⟩))
    change iteratedDeriv k (fun u ↦ iteratedDerivWithin q (fun v ↦ G (u,v) z) (Icc 0 T) t) s =
      A (iteratedDeriv k j s)
    rw [funext h₀]
    have he := A.iteratedFDerivWithin_comp_left (f := j) (i := k) hj.contDiffAt.contDiffWithinAt
      uniqueDiffOn_univ (mem_univ s) (by simp : (k : ℕ∞ω) ≤ ∞)
    simp only [iteratedFDerivWithin_univ] at he
    exact congrArg (fun M : ℝ [×k]→L[ℝ] F ↦ M (fun _ ↦ 1)) he
  rw [← iteratedFDerivWithin_of_isOpen i hD hy, he.iteratedFDerivWithin i hy]
  rw [iteratedFDerivWithin_of_isOpen i hD hy]
  have H := A.norm_iteratedFDerivWithin_comp_left (hJ y hy) hD.uniqueDiffOn hy
    (by simp : (i : ℕ∞ω) ≤ ∞)
  simpa only [iteratedFDerivWithin_of_isOpen i hD hy] using H

end GPFilament.TerminalTube
