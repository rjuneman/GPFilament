/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Partial derivatives of smooth functions on a closed time slab -/

@[expose] public section

open Set Function

noncomputable section

namespace GPFilament.Prelim

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)
local notation "slab" T => (SProd.sprod (Icc (0 : ℝ) T) (univ : Set ℝ))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem slab_uniqueDiff {T : ℝ} (hT : 0 < T) : UniqueDiffOn ℝ (slab T) :=
  (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ

private theorem slice_snd_deriv {F : ℝ → ℝ → E} {T t s : ℝ}
    (ht : t ∈ Icc 0 T) (hF : DifferentiableOn ℝ (uncurry F) (slab T)) :
    HasDerivAt (F t) (fderivWithin ℝ (uncurry F) (slab T) (t, s) (0, 1)) s := by
  have hd := (hF (t, s) ⟨ht, mem_univ s⟩).hasFDerivWithinAt
  have hline := (hasDerivAt_const s t).prodMk (hasDerivAt_id s)
  exact hd.comp_hasDerivAt s hline (.of_forall fun x => ⟨ht, mem_univ x⟩)

private theorem slice_fst_deriv {F : ℝ → ℝ → E} {T t s : ℝ}
    (ht : t ∈ Icc 0 T) (hF : DifferentiableOn ℝ (uncurry F) (slab T)) :
    HasDerivWithinAt (fun x => F x s)
      (fderivWithin ℝ (uncurry F) (slab T) (t, s) (1, 0)) (Icc 0 T) t := by
  have hd := (hF (t, s) ⟨ht, mem_univ s⟩).hasFDerivWithinAt
  have hline := (hasDerivAt_id t).prodMk (hasDerivAt_const t s)
  have hm : MapsTo (fun x : ℝ => (x, s)) (Icc 0 T) (slab T) :=
    fun x hx => ⟨hx, mem_univ s⟩
  exact hd.comp_hasDerivWithinAt t hline.hasDerivWithinAt hm

private theorem slab_fderiv_smooth {F : ℝ → ℝ → E} {T : ℝ} (hT : 0 < T)
    (hF : ContDiffOn ℝ ∞ (uncurry F) (slab T)) :
    ContDiffOn ℝ ∞ (fderivWithin ℝ (uncurry F) (slab T)) (slab T) :=
  hF.fderivWithin (slab_uniqueDiff hT) (by simp)

/-- The spatial partial derivative is smooth on the closed slab. -/
theorem contDiffOn_deriv_snd {F : ℝ → ℝ → E} {T : ℝ} (hT : 0 < T)
    (hF : ContDiffOn ℝ ∞ (uncurry F) (Icc 0 T ×ˢ univ)) :
    ContDiffOn ℝ ∞ (uncurry fun t s => deriv (F t) s) (Icc 0 T ×ˢ univ) := by
  refine ((slab_fderiv_smooth hT hF).clm_apply (contDiffOn_const (c := (0, 1)))).congr ?_
  rintro ⟨t, s⟩ hp
  exact (slice_snd_deriv (s := s) hp.1 (hF.differentiableOn (by simp))).deriv

/-- The time partial derivative taken within the interval is smooth on the closed slab. -/
theorem contDiffOn_derivWithin_fst {F : ℝ → ℝ → E} {T : ℝ} (hT : 0 < T)
    (hF : ContDiffOn ℝ ∞ (uncurry F) (Icc 0 T ×ˢ univ)) :
    ContDiffOn ℝ ∞ (uncurry fun t s => derivWithin (fun τ => F τ s) (Icc 0 T) t)
      (Icc 0 T ×ˢ univ) := by
  refine ((slab_fderiv_smooth hT hF).clm_apply (contDiffOn_const (c := (1, 0)))).congr ?_
  rintro ⟨t, s⟩ hp
  exact (slice_fst_deriv (s := s) hp.1 (hF.differentiableOn (by simp))).derivWithin
    (uniqueDiffOn_Icc hT t hp.1)

/-- A spatial slice at a time in the slab is smooth on the whole line. -/
theorem contDiff_slice {F : ℝ → ℝ → E} {T t : ℝ} (ht : t ∈ Icc 0 T)
    (hF : ContDiffOn ℝ ∞ (uncurry F) (Icc 0 T ×ˢ univ)) : ContDiff ℝ ∞ (F t) := by
  rw [← contDiffOn_univ]
  exact hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun s _ => ⟨ht, mem_univ s⟩)

/-- The time and spatial partial derivatives commute, including at the time endpoints. -/
theorem derivWithin_deriv_comm {F : ℝ → ℝ → E} {T t s : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T)
    (hF : ContDiffOn ℝ ∞ (uncurry F) (Icc 0 T ×ˢ univ)) :
    derivWithin (fun τ => deriv (F τ) s) (Icc 0 T) t
      = deriv (fun σ => derivWithin (fun τ => F τ σ) (Icc 0 T) t) s := by
  let D := fderivWithin ℝ (uncurry F) (slab T)
  let D₂ := fderivWithin ℝ D (slab T) (t, s)
  have hD : DifferentiableOn ℝ (uncurry (curry D)) (slab T) :=
    (slab_fderiv_smooth hT hF).differentiableOn (by simp)
  have hfst := slice_fst_deriv (F := curry D) (s := s) ht hD
  have hsnd := slice_snd_deriv (F := curry D) (s := s) ht hD
  have h₁ : HasDerivWithinAt (fun x => deriv (F x) s) (D₂ (1, 0) (0, 1)) (Icc 0 T) t := by
    have hh := (ContinuousLinearMap.apply ℝ E (0, 1)).hasFDerivAt.comp_hasDerivWithinAt t hfst
    exact hh.congr_of_mem (fun x hx =>
      (slice_snd_deriv (s := s) hx (hF.differentiableOn (by simp))).deriv) ht
  have h₂ : HasDerivAt (fun y => derivWithin (fun x => F x y) (Icc 0 T) t)
      (D₂ (0, 1) (1, 0)) s := by
    have hh := (ContinuousLinearMap.apply ℝ E (1, 0)).hasFDerivAt.comp_hasDerivAt s hsnd
    exact hh.congr_of_eventuallyEq (.of_forall fun y =>
      (slice_fst_deriv (s := y) ht (hF.differentiableOn (by simp))).derivWithin
        (uniqueDiffOn_Icc hT t ht))
  rw [h₁.derivWithin (uniqueDiffOn_Icc hT t ht), h₂.deriv]
  have hp : (t, s) ∈ slab T := ⟨ht, mem_univ _⟩
  have hcl : (t, s) ∈ closure (interior (slab T)) := by
    rw [interior_prod_eq, closure_prod_eq, closure_interior_Icc hT.ne, interior_univ, closure_univ]
    exact hp
  exact ((hF (t, s) hp).isSymmSndFDerivWithinAt (by simp)
    (slab_uniqueDiff hT) hcl hp).eq (1, 0) (0, 1)

end GPFilament.Prelim
