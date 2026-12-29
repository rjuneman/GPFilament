/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.TimeExtensionDefs
import all GPFilament.Analysis.TimeExtensionReflect
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations

open Set Filter Function
open scoped Topology BigOperators

noncomputable section

namespace GPFilament.Prelim

local notation "∞ₛ" => ((⊤ : ℕ∞) : WithTop ℕ∞)

private theorem timeTaylor_union {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {p : E → FormalMultilinearSeries ℝ E F}
    {s t : Set E} (hs : IsClosed s) (ht : IsClosed t)
    (h₁ : HasFTaylorSeriesUpToOn ∞ₛ f p s) (h₂ : HasFTaylorSeriesUpToOn ∞ₛ f p t) :
    HasFTaylorSeriesUpToOn ∞ₛ f p (s ∪ t) where
  zero_eq x hx := hx.elim (h₁.zero_eq x) (h₂.zero_eq x)
  fderivWithin n hn x hx := by
    apply HasFDerivWithinAt.union
    · by_cases hxs : x ∈ s
      · exact h₁.fderivWithin n hn x hxs
      · exact HasFDerivWithinAt.of_notMem_closure (by rwa [hs.closure_eq])
    · by_cases hxt : x ∈ t
      · exact h₂.fderivWithin n hn x hxt
      · exact HasFDerivWithinAt.of_notMem_closure (by rwa [ht.closure_eq])
  cont n hn := (continuousOn_union_iff_of_isClosed hs ht).2 ⟨h₁.cont n hn,h₂.cont n hn⟩

private theorem time_iterated_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Set E) (x : E) (n : ℕ) :
    iteratedFDerivWithin ℝ n (fun _ : E => (0:F)) s x = 0 := by
  cases n with
  | zero => ext; simp
  | succ n => exact congrFun (iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero n) (0:F) s) x

private theorem timeCutoff_flat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {η : ℝ} {χ : ℝ → ℝ} (hχ : IsEndCutoff η χ) (n : ℕ) {p : ℝ × E} (hp : η ≤ p.1) :
    iteratedFDeriv ℝ n (fun p : ℝ × E => χ p.1) p = 0 := by
  let s := Ici η ×ˢ (univ : Set E)
  have hu : UniqueDiffOn ℝ s := (uniqueDiffOn_Ici _).prod uniqueDiffOn_univ
  have hp' : p ∈ s := ⟨hp,mem_univ _⟩
  have hc := hχ.contDiff.comp (contDiff_fst : ContDiff ℝ ∞ₛ (Prod.fst : ℝ × E → ℝ))
  have hz : EqOn (fun p : ℝ × E => χ p.1) (fun _ => 0) s := fun p hp => hχ.eq_zero _ hp.1
  have hh : ContDiff ℝ ∞ₛ (fun p : ℝ × E => χ p.1) := hc
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hu (hh.of_le (by simp)).contDiffAt hp',
    iteratedFDerivWithin_congr hz hp' n, time_iterated_zero]

private theorem timeCutoff_smooth {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {b η : ℝ} {χ : ℝ → ℝ} (hη : 0 < η) (hb : η ≤ b) (hχ : IsEndCutoff η χ)
    {f : ℝ × E → F} (hf : ContDiffOn ℝ ∞ₛ f (Icc 0 b ×ˢ univ)) :
    ContDiffOn ℝ ∞ₛ (fun p => χ p.1 • f p) (timeHalf E) := by
  let S := Icc (0:ℝ) η ×ˢ (univ : Set E)
  let T := Ici η ×ˢ (univ : Set E)
  let g (p : ℝ × E) := χ p.1 • f p
  let J (p : ℝ × E) : FormalMultilinearSeries ℝ (ℝ × E) F :=
    if p.1 ≤ η then ftaylorSeriesWithin ℝ g S p else 0
  have hs : IsClosed S := isClosed_Icc.prod isClosed_univ
  have ht : IsClosed T := isClosed_Ici.prod isClosed_univ
  have hu : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hη).prod uniqueDiffOn_univ
  have hg₀ : ContDiffOn ℝ ∞ₛ f S := hf.mono (fun _ hp => ⟨⟨hp.1.1,hp.1.2.trans hb⟩,hp.2⟩)
  have hx := hχ.contDiff.comp (contDiff_fst : ContDiff ℝ ∞ₛ (Prod.fst : ℝ × E → ℝ))
  have hg : ContDiffOn ℝ ∞ₛ g S := hx.contDiffOn.smul hg₀
  have hJ (p : ℝ × E) (hp : p ∈ S) : J p = ftaylorSeriesWithin ℝ g S p :=
    ite_eq_left hp.1.2
  have hzero (p : ℝ × E) (hp : p ∈ T) : J p = 0 := by
    by_cases hle : p.1 ≤ η
    · have hp' : p ∈ S := ⟨⟨hη.le.trans hp.1,hle⟩,mem_univ _⟩
      rw [hJ p hp']
      funext n
      apply norm_le_zero_iff.mp
      have H := norm_iteratedFDerivWithin_smul_le hx.contDiffOn hg₀ hu hp' (n := n) (by simp)
      refine H.trans_eq ?_
      apply Finset.sum_eq_zero
      intro i hi
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hu (hx.of_le (by simp)).contDiffAt hp',
        show iteratedFDeriv ℝ i (χ ∘ (Prod.fst : ℝ × E → ℝ)) p = 0 from timeCutoff_flat hχ i hp.1, norm_zero]
      ring
    · exact ite_eq_right hle
  have hS := (hg.ftaylorSeriesWithin hu).congr_series (fun n _ p hp => (congrFun (hJ p hp) n).symm)
  have hc : ContDiffOn ℝ ∞ₛ (fun _ : ℝ × E => (0:F)) T := contDiffOn_const
  have hT := (hc.ftaylorSeriesWithin
    ((uniqueDiffOn_Ici η).prod (uniqueDiffOn_univ : UniqueDiffOn ℝ (univ : Set E)))).congr
      (f₁ := g) (fun p hp => by
        change χ p.1 • f p = 0
        rw [hχ.eq_zero _ hp.1,zero_smul])
  have hT' : HasFTaylorSeriesUpToOn ∞ₛ g J T := hT.congr_series (fun n _ p hp => by
    change iteratedFDerivWithin ℝ n (fun _ : ℝ × E => (0:F)) T p = J p n
    rw [hzero p hp,time_iterated_zero]
    rfl)
  have hst : S ∪ T = timeHalf E := by
    ext p
    simp only [S,T,timeHalf,mem_union,mem_prod,mem_Icc,mem_Ici,mem_univ,and_true]
    constructor
    · exact fun h => h.elim And.left (fun h => hη.le.trans h)
    · intro h
      by_cases hh : p.1 ≤ η
      · exact Or.inl ⟨h,hh⟩
      · exact Or.inr (le_of_not_ge hh)
  rw [← hst]
  exact (timeTaylor_union hs ht hS hT').contDiffOn

end GPFilament.Prelim
