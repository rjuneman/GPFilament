/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.ParamJetCalculus
public import GPFilament.Approximation.FarSourceData
import GPFilament.Phase.Derivatives
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Parameter jets of the spatial derivatives in the far source -/

@[expose] public noncomputable section

open Set Filter Function
open scoped ContDiff Topology

namespace GPFilament.FarSourceFamily

open PhaseKernel

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Set.Icc (0 : ℝ) T)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {V : Set P} {T : ℝ} {f : P → ℝ³ → ℝ → ℝ}

private def slabDirection (V : Set P) (T : ℝ) (f : P → ℝ³ → ℝ → ℝ)
    (w : P × ℝ³ × ℝ) (p : P) (x : ℝ³) (t : ℝ) : ℝ :=
  fderivWithin ℝ (fun z : P × ℝ³ × ℝ ↦ f z.1 z.2.1 z.2.2) (V ×ˢ slab T) (p,x,t) w

private theorem slabDirection_smooth (hf : IsSmoothSlabFamily V T f) (hV : UniqueDiffOn ℝ V)
    (hT : 0 < T) (w : P × ℝ³ × ℝ) : IsSmoothSlabFamily V T (slabDirection V T f w) := by
  have hS : UniqueDiffOn ℝ (V ×ˢ slab T) := hV.prod (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT))
  exact (hf.fderivWithin hS (by simp : (∞ : ℕ∞ω)+1 ≤ ∞)).clm_apply contDiffOn_const

private theorem parameterDirection_eq (hf : IsSmoothSlabFamily V T f) (hV : UniqueDiffOn ℝ V)
    (hT : 0 < T) {p : P} (hp : p ∈ V) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) (h : P) :
    fderivWithin ℝ (fun q ↦ f q x t) V p h = slabDirection V T f (h,0,0) p x t := by
  have hS : UniqueDiffOn ℝ (V ×ˢ slab T) := hV.prod (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT))
  have hJ := paramJet_eq_joint hf hV hT 1 ![h] hp x ht
  unfold paramJet at hJ
  rw [iteratedFDerivWithin_one_apply (hV p hp),
    iteratedFDerivWithin_one_apply (hS (p,x,t) ⟨hp,mem_univ _,ht⟩)] at hJ
  exact hJ

private theorem slabDirection_comm (hf : IsSmoothSlabFamily V T f) (hV : IsOpen V) (hT : 0 < T)
    (u w : P × ℝ³ × ℝ) {p : P} (hp : p ∈ V) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    slabDirection V T (slabDirection V T f w) u p x t =
      slabDirection V T (slabDirection V T f u) w p x t := by
  let S := V ×ˢ slab T
  let F (z : P × ℝ³ × ℝ) := f z.1 z.2.1 z.2.2
  let z : P × ℝ³ × ℝ := (p,x,t)
  have hz : z ∈ S := ⟨hp,mem_univ _,ht⟩
  have hS : UniqueDiffOn ℝ S := hV.uniqueDiffOn.prod (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT))
  have hz' : z ∈ closure (interior S) := by
    change z ∈ closure (interior (V ×ˢ (univ ×ˢ Icc 0 T : Set (ℝ³ × ℝ))))
    rw [interior_prod_eq,interior_prod_eq,hV.interior_eq,interior_univ,
      closure_prod_eq,closure_prod_eq,closure_univ,closure_interior_Icc hT.ne'.symm]
    exact ⟨subset_closure hp,mem_univ _,ht⟩
  have htaylor : ContDiffWithinAt ℝ ∞ F S z := hf z hz
  have hsymm := htaylor.isSymmSndFDerivWithinAt (by simp) hS hz' hz
  have hd := ((hf.fderivWithin hS (by simp : (∞ : ℕ∞ω)+1 ≤ ∞) z hz).differentiableWithinAt
    (by simp)).hasFDerivWithinAt
  change HasFDerivWithinAt (fderivWithin ℝ F S) (fderivWithin ℝ (fderivWithin ℝ F S) S z) S z at hd
  have he (v : P × ℝ³ × ℝ) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasFDerivWithinAt z hd).fderivWithin (hS z hz)
  change fderivWithin ℝ ((ContinuousLinearMap.apply ℝ ℝ w) ∘ fderivWithin ℝ F S) S z u =
    fderivWithin ℝ ((ContinuousLinearMap.apply ℝ ℝ u) ∘ fderivWithin ℝ F S) S z w
  rw [he w,he u]
  exact hsymm u w

private theorem slabDeriv_eq_direction (hf : IsSmoothSlabFamily V T f) (hV : UniqueDiffOn ℝ V)
    (hT : 0 < T) (i : Fin 3) {p : P} (hp : p ∈ V) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    slabDeriv (f p) i x t = slabDirection V T f (0,EuclideanSpace.single i 1,0) p x t := by
  let S := V ×ˢ slab T
  let F (z : P × ℝ³ × ℝ) := f z.1 z.2.1 z.2.2
  let L := (freezeLeft (J := ℝ³ × ℝ) p).comp (freezeRight (H := ℝ³) t)
  have hS : UniqueDiffOn ℝ S := hV.prod (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT))
  have h := affine_iterated (f := F) (n := 1) L hS uniqueDiffOn_univ
    (fun y _ ↦ ⟨hp,mem_univ y,ht⟩) (mem_univ x) (hf.of_le (by simp))
  have he := congrArg (fun A : ℝ³ [×1]→L[ℝ] ℝ ↦ A ![EuclideanSpace.single i 1]) h
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDerivWithin_one_apply (uniqueDiffOn_univ x (mem_univ x))] at he
  have hd : (fun k ↦ L.contLinear (![EuclideanSpace.single i 1] k)) =
      fun _ : Fin 1 ↦ (0,EuclideanSpace.single i 1,0) := by
    funext k
    fin_cases k
    rfl
  rw [hd,show L x = (p,x,t) from rfl,iteratedFDerivWithin_one_apply (hS (p,x,t) ⟨hp,mem_univ _,ht⟩)] at he
  change fderivWithin ℝ (f p · t) univ x (EuclideanSpace.single i 1) = _ at he
  simpa only [slabDeriv,slabDirection,fderivWithin_univ] using he

theorem smooth_slabDeriv (hf : IsSmoothSlabFamily V T f) (hV : UniqueDiffOn ℝ V)
    (hT : 0 < T) (i : Fin 3) : IsSmoothSlabFamily V T (fun p ↦ slabDeriv (f p) i) :=
  (slabDirection_smooth hf hV hT (0,EuclideanSpace.single i 1,0)).congr
    (fun z hz ↦ slabDeriv_eq_direction hf hV hT i hz.1 z.2.1 hz.2.2)

private theorem parameter_slabDeriv_comm (hf : IsSmoothSlabFamily V T f) (hV : IsOpen V) (hT : 0 < T)
    (i : Fin 3) {p : P} (hp : p ∈ V) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) (h : P) :
    fderivWithin ℝ (fun q ↦ slabDeriv (f q) i x t) V p h =
      slabDeriv (fun y s ↦ fderivWithin ℝ (fun q ↦ f q y s) V p h) i x t := by
  let Dx := slabDirection V T f (0,EuclideanSpace.single i 1,0)
  let Dp := slabDirection V T f (h,0,0)
  have hu : UniqueDiffOn ℝ V := hV.uniqueDiffOn
  have hSpace : EqOn (fun q ↦ slabDeriv (f q) i x t) (fun q ↦ Dx q x t) V :=
    fun q hq ↦ slabDeriv_eq_direction hf hu hT i hq x ht
  have hParam : (fun y ↦ fderivWithin ℝ (fun q ↦ f q y t) V p h) = (Dp p · t) :=
    funext fun y ↦ parameterDirection_eq hf hu hT hp y ht h
  rw [fderivWithin_congr hSpace (hSpace hp)]
  change _ = fderiv ℝ (fun y ↦ fderivWithin ℝ (fun q ↦ f q y t) V p h) x (EuclideanSpace.single i 1)
  rw [hParam]
  change _ = slabDeriv (Dp p) i x t
  rw [parameterDirection_eq (slabDirection_smooth hf hu hT (0,EuclideanSpace.single i 1,0)) hu hT hp x ht h,
    slabDeriv_eq_direction (slabDirection_smooth hf hu hT (h,0,0)) hu hT i hp x ht]
  exact slabDirection_comm hf hV hT (h,0,0) (0,EuclideanSpace.single i 1,0) hp x ht

theorem paramJet_slabDeriv (hf : IsSmoothSlabFamily V T f) (hV : IsOpen V) (hT : 0 < T)
    (i : Fin 3) (j : ℕ) (v : Fin j → P) {p : P} (hp : p ∈ V) (x : ℝ³)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    paramJet V (fun a ↦ slabDeriv (f a) i) j v p x t = slabDeriv (paramJet V f j v p) i x t := by
  have hu : UniqueDiffOn ℝ V := hV.uniqueDiffOn
  induction j generalizing p x with
  | zero =>
    unfold paramJet
    simp only [iteratedFDerivWithin_zero_apply]
  | succ j ih =>
    have hF := hf.paramJet hu hT j (Fin.tail v)
    rw [← Fin.cons_self_tail v,paramJet_succ (smooth_slabDeriv hf hu hT i) hu j (Fin.tail v) (v 0) hp x ht]
    have he : EqOn (fun q ↦ paramJet V (fun a ↦ slabDeriv (f a) i) j (Fin.tail v) q x t)
        (fun q ↦ slabDeriv (paramJet V f j (Fin.tail v) q) i x t) V :=
      fun q hq ↦ ih (Fin.tail v) hq x
    rw [fderivWithin_congr he (he hp),parameter_slabDeriv_comm hF hV hT i hp x ht]
    unfold slabDeriv
    congr 2
    funext y
    exact (paramJet_succ hf hu j (Fin.tail v) (v 0) hp y ht).symm

end GPFilament.FarSourceFamily

end
