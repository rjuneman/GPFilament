/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.ParamJet
public import GPFilament.Wave.Family
import GPFilament.Phase.Derivatives
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import all GPFilament.Wave.KirchhoffFormula

/-! # Parameter jets on a slab and their commutation with the wave operator -/

@[expose] public noncomputable section

open Set Filter Function
open scoped ContDiff Topology

namespace GPFilament

open PhaseKernel

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Set.Icc (0 : ℝ) T)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {V : Set P} {T : ℝ} {f : P → ℝ³ → ℝ → ℝ}

/-- Fixing the parameter in a smooth slab family gives a smooth field on the slab. -/
theorem IsSmoothSlabFamily.slice (hf : IsSmoothSlabFamily V T f) {p : P} (hp : p ∈ V) :
    ContDiffOn ℝ ∞ (uncurry (f p)) (slab T) :=
  hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hx ↦ ⟨hp,hx⟩)

/-- Fixing a space-time point in the slab gives a smooth function of the parameter. -/
theorem IsSmoothSlabFamily.parameter (hf : IsSmoothSlabFamily V T f) (x : ℝ³)
    {t : ℝ} (ht : t ∈ Icc 0 T) : ContDiffOn ℝ ∞ (fun p ↦ f p x t) V :=
  hf.comp (f := fun p : P ↦ (p,x,t))
    (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hp ↦ ⟨hp,mem_univ _,ht⟩)

/-- Parameter jets are the joint derivative tensor evaluated on the parameter directions. -/
theorem paramJet_eq_joint (hf : IsSmoothSlabFamily V T f) (hV : UniqueDiffOn ℝ V)
    (hT : 0 < T) (j : ℕ) (v : Fin j → P) {p : P} (hp : p ∈ V) (x : ℝ³)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    paramJet V f j v p x t =
      iteratedFDerivWithin ℝ j (fun z : P × ℝ³ × ℝ ↦ f z.1 z.2.1 z.2.2)
        (V ×ˢ slab T) (p,x,t) (fun i ↦ (v i,0,0)) := by
  have hS : UniqueDiffOn ℝ (V ×ˢ slab T) := hV.prod (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT))
  have h := affine_iterated (f := fun z : P × ℝ³ × ℝ ↦ f z.1 z.2.1 z.2.2)
    (n := j) (freezeRight (H := P) (x,t)) hS hV
    (fun q hq ↦ ⟨hq,mem_univ _,ht⟩) hp (hf.of_le (by simp))
  exact congrArg (fun A : P [×j]→L[ℝ] ℝ ↦ A v) h

/-- A fixed evaluation of the parameter jet is smooth jointly on the slab. -/
theorem IsSmoothSlabFamily.paramJet (hf : IsSmoothSlabFamily V T f) (hV : UniqueDiffOn ℝ V)
    (hT : 0 < T) (j : ℕ) (v : Fin j → P) :
    IsSmoothSlabFamily V T (GPFilament.paramJet V f j v) := by
  let S := V ×ˢ slab T
  let F (z : P × ℝ³ × ℝ) := f z.1 z.2.1 z.2.2
  let L : ((P × ℝ³ × ℝ) [×j]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ _ ℝ (fun i ↦ (v i,0,0))
  have hS : UniqueDiffOn ℝ S := hV.prod (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT))
  have h : ContDiffOn ℝ ∞ (iteratedFDerivWithin ℝ j F S) S :=
    iterated_smooth hS hf j
  exact (L.contDiff.comp_contDiffOn h).congr (fun z hz ↦ paramJet_eq_joint hf hV hT j v hz.1 z.2.1 hz.2.2)

/-- Differentiating a fixed parameter jet appends a direction at the front of the tuple. -/
theorem paramJet_succ (hf : IsSmoothSlabFamily V T f) (hV : UniqueDiffOn ℝ V)
    (j : ℕ) (v : Fin j → P) (h : P) {p : P} (hp : p ∈ V) (x : ℝ³)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    paramJet V f (j+1) (Fin.cons h v) p x t =
      fderivWithin ℝ (fun q ↦ paramJet V f j v q x t) V p h := by
  have hd := (hf.parameter x ht).differentiableOn_iteratedFDerivWithin
    (show (j : ℕ∞ω) < ∞ by simp) hV p hp
  unfold paramJet
  rw [iteratedFDerivWithin_succ_apply_left,Fin.cons_zero,Fin.tail_cons,
    fderivWithin_continuousMultilinear_apply_const_apply (hV p hp) hd]

/-- Parameter derivatives of all orders commute with the zero-data Kirchhoff solution. -/
theorem kirchhoff_paramJet (hV : Convex ℝ V) (hu : UniqueDiffOn ℝ V) (hT : 0 < T)
    (hf : IsSmoothSlabFamily V T f) (j : ℕ) (v : Fin j → P) {p : P} (hp : p ∈ V)
    (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    paramJet V (fun a ↦ kirchhoff (f a)) j v p x t = kirchhoff (paramJet V f j v p) x t := by
  have hWave : IsSmoothSlabFamily V T (fun a ↦ kirchhoff (f a)) := (kirchhoff_family hV hu hT hf).1
  induction j generalizing p x t with
  | zero =>
    unfold paramJet
    simp only [iteratedFDerivWithin_zero_apply]
  | succ j ih =>
    rw [← Fin.cons_self_tail v,paramJet_succ hWave hu j (Fin.tail v) (v 0) hp x ht]
    have hEq : EqOn (fun q ↦ paramJet V (fun a ↦ kirchhoff (f a)) j (Fin.tail v) q x t)
        (fun q ↦ kirchhoff (paramJet V f j (Fin.tail v) q) x t) V :=
      fun q hq ↦ ih (Fin.tail v) hq x ht
    rw [fderivWithin_congr hEq (hEq hp)]
    rw [(kirchhoff_family hV hu hT (hf.paramJet hu hT j (Fin.tail v))).2 p hp (v 0) x t ht]
    apply kirchhoff_congr _ x ht
    intro y s hs
    exact (paramJet_succ hf hu j (Fin.tail v) (v 0) hp y hs).symm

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

private theorem slabRate_eq_direction (hf : IsSmoothSlabFamily V T f) (hV : UniqueDiffOn ℝ V)
    (hT : 0 < T) {p : P} (hp : p ∈ V) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    slabRate T (f p) x t = slabDirection V T f (0,0,1) p x t := by
  let S := V ×ˢ slab T
  let F (z : P × ℝ³ × ℝ) := f z.1 z.2.1 z.2.2
  let L := (freezeLeft (J := ℝ³ × ℝ) p).comp (freezeLeft (J := ℝ) x)
  have hI := uniqueDiffOn_Icc hT
  have hS : UniqueDiffOn ℝ S := hV.prod (uniqueDiffOn_univ.prod hI)
  have h := affine_iterated (f := F) (n := 1) L hS hI (fun s hs ↦ ⟨hp,mem_univ _,hs⟩) ht
    (hf.of_le (by simp))
  have he := congrArg (fun A : ℝ [×1]→L[ℝ] ℝ ↦ A ![1]) h
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,iteratedFDerivWithin_one_apply (hI t ht)] at he
  have hdir : (fun i => L.contLinear (![1] i)) = fun _ : Fin 1 ↦ (0,0,1) := by
    funext i
    fin_cases i
    rfl
  rw [hdir] at he
  change fderivWithin ℝ (f p x) (Icc 0 T) t 1 =
    iteratedFDerivWithin ℝ 1 F S (p,x,t) (fun _ ↦ (0,0,1)) at he
  rw [iteratedFDerivWithin_one_apply (hS (p,x,t) ⟨hp,mem_univ _,ht⟩)] at he
  exact he

/-- Taking the time derivative of a smooth family preserves joint smoothness on the slab. -/
theorem IsSmoothSlabFamily.slabRate (hf : IsSmoothSlabFamily V T f) (hV : UniqueDiffOn ℝ V)
    (hT : 0 < T) : IsSmoothSlabFamily V T (fun p ↦ GPFilament.slabRate T (f p)) :=
  (slabDirection_smooth hf hV hT (0,0,1)).congr (fun z hz ↦ slabRate_eq_direction hf hV hT hz.1 z.2.1 hz.2.2)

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

private theorem parameter_slabRate_comm (hf : IsSmoothSlabFamily V T f) (hV : IsOpen V) (hT : 0 < T)
    {p : P} (hp : p ∈ V) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) (h : P) :
    fderivWithin ℝ (fun q ↦ slabRate T (f q) x t) V p h =
      slabRate T (fun x s ↦ fderivWithin ℝ (fun q ↦ f q x s) V p h) x t := by
  let Ft := slabDirection V T f (0,0,1)
  let Fp := slabDirection V T f (h,0,0)
  have hu : UniqueDiffOn ℝ V := hV.uniqueDiffOn
  have hTime : EqOn (fun q ↦ slabRate T (f q) x t) (fun q ↦ Ft q x t) V :=
    fun q hq ↦ slabRate_eq_direction hf hu hT hq x ht
  have hParam : EqOn (fun s ↦ fderivWithin ℝ (fun q ↦ f q x s) V p h) (Fp p x) (Icc 0 T) :=
    fun _ hs ↦ parameterDirection_eq hf hu hT hp x hs h
  rw [fderivWithin_congr hTime (hTime hp)]
  rw [show slabRate T (fun x s ↦ fderivWithin ℝ (fun q ↦ f q x s) V p h) x t =
    slabRate T (Fp p) x t from derivWithin_congr hParam (hParam ht)]
  rw [parameterDirection_eq (slabDirection_smooth hf hu hT (0,0,1)) hu hT hp x ht h,
    slabRate_eq_direction (slabDirection_smooth hf hu hT (h,0,0)) hu hT hp x ht]
  exact slabDirection_comm hf hV hT (h,0,0) (0,0,1) hp x ht

/-- Parameter jets commute with the within time derivative, including at the endpoints. -/
theorem paramJet_slabRate (hf : IsSmoothSlabFamily V T f) (hV : IsOpen V) (hT : 0 < T)
    (j : ℕ) (v : Fin j → P) {p : P} (hp : p ∈ V) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    paramJet V (fun a ↦ slabRate T (f a)) j v p x t = slabRate T (paramJet V f j v p) x t := by
  have hu : UniqueDiffOn ℝ V := hV.uniqueDiffOn
  induction j generalizing p x t with
  | zero =>
    unfold paramJet
    simp only [iteratedFDerivWithin_zero_apply]
  | succ j ih =>
    have hF := hf.paramJet hu hT j (Fin.tail v)
    rw [← Fin.cons_self_tail v,paramJet_succ (hf.slabRate hu hT) hu j (Fin.tail v) (v 0) hp x ht]
    have he : EqOn (fun q ↦ paramJet V (fun a ↦ slabRate T (f a)) j (Fin.tail v) q x t)
        (fun q ↦ slabRate T (paramJet V f j (Fin.tail v) q) x t) V :=
      fun q hq ↦ ih (Fin.tail v) hq x ht
    rw [fderivWithin_congr he (he hp),parameter_slabRate_comm hF hV hT hp x ht]
    apply derivWithin_congr _ _
    · intro s hs
      exact (paramJet_succ hf hu j (Fin.tail v) (v 0) hp x hs).symm
    · exact (paramJet_succ hf hu j (Fin.tail v) (v 0) hp x ht).symm

end GPFilament

end
