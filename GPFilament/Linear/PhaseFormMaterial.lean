/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.PhaseFormJets
import all GPFilament.Analysis.SchrodingerJets
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Material differentiation of the background coefficients -/

@[expose] public noncomputable section

open MeasureTheory Set Function Filter InnerProductSpace
open scoped ContDiff Laplacian Topology

namespace GPFilament.PhaseForm

open Moving

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e" => fun i : Fin 3 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ³)
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Icc (0 : ℝ) T)

abbrev Spacetime := ℝ³ × ℝ
local notation "P" => Spacetime

abbrev pd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : P) (f : P → E) (p : P) : E := fderiv ℝ f p v

abbrev sp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 3) (f : P → E) (p : P) : E := pd (e i,0) f p

abbrev tm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : P → E) (p : P) : E := pd (0,1) f p

abbrev mat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Y : P → ℝ³) (f : P → E) (p : P) : E := pd (Y p,1) f p

abbrev yc (Y : P → ℝ³) (i : Fin 3) (p : P) : ℝ := Y p i

abbrev strain (Y : P → ℝ³) (i j : Fin 3) (p : P) : ℝ := sp i (yc Y j) p

abbrev divY (Y : P → ℝ³) (p : P) : ℝ := ∑ i, strain Y i i p

theorem pd_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : P → E} {p v : P}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    pd v (fun x ↦ f x + g x) p = pd v f p + pd v g p := by simp [pd,fderiv_fun_add hf hg]

theorem pd_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : P → E} {p v : P}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    pd v (fun x ↦ f x - g x) p = pd v f p - pd v g p := by simp [pd,fderiv_fun_sub hf hg]

theorem pd_sum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ι → P → E} {p v : P}
    (s : Finset ι) (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) p) :
    pd v (fun x ↦ ∑ i ∈ s, f i x) p = ∑ i ∈ s, pd v (f i) p := by
  have hd := HasFDerivAt.fun_sum (u := s) (fun i hi ↦ (hf i hi).hasFDerivAt)
  unfold pd
  rw [hd.fderiv]
  exact map_sum (ContinuousLinearMap.apply ℝ E v) _ _

theorem pd_mul {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] {f g : P → E} {p v : P}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    pd v (fun x ↦ f x * g x) p = f p * pd v g p + pd v f p * g p := by
  have hd := hf.hasFDerivAt.mul' hg.hasFDerivAt
  change HasFDerivAt (fun x ↦ f x * g x) _ p at hd
  unfold pd
  rw [hd.fderiv]
  rfl

theorem pd_const_mul {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] {f : P → E} {p v : P}
    (hf : DifferentiableAt ℝ f p) (a : E) : pd v (fun x ↦ a * f x) p = a * pd v f p := by
  rw [pd_mul (differentiableAt_const _) hf]
  simp [pd]

theorem pd_map {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F) {f : P → E} {p v : P}
    (hf : DifferentiableAt ℝ f p) : pd v (fun x ↦ A (f x)) p = A (pd v f p) :=
  congrArg (fun B : P →L[ℝ] F ↦ B v) (A.hasFDerivAt.comp p hf.hasFDerivAt).fderiv

theorem pd_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : P → E} {p : P}
    (hf : ContDiffAt ℝ ∞ f p) (v : P) : ContDiffAt ℝ ∞ (pd v f) p :=
  (ContinuousLinearMap.apply ℝ E v).contDiff.contDiffAt.comp p (hf.fderiv_right (m := ∞) (by simp))

theorem mat_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : P → E}
    {Y : P → ℝ³} {p : P} (hf : ContDiffAt ℝ ∞ f p) (hY : ContDiffAt ℝ ∞ Y p) :
    ContDiffAt ℝ ∞ (mat Y f) p :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply (hY.prodMk contDiffAt_const)

theorem yc_smooth {Y : P → ℝ³} {p : P} (hY : ContDiffAt ℝ ∞ Y p) (i : Fin 3) :
    ContDiffAt ℝ ∞ (yc Y i) p := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).contDiff.contDiffAt.comp p hY

theorem pd_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : P → E} {p u v : P}
    (hf : ContDiffAt ℝ ∞ f p) : pd u (pd v f) p = pd v (pd u f) p := by
  have H (w : P) : fderiv ℝ (pd w f) p =
      (ContinuousLinearMap.apply ℝ E w).comp (fderiv ℝ (fderiv ℝ f) p) :=
    ((ContinuousLinearMap.apply ℝ E w).hasFDerivAt.comp p
      ((hf.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt).fderiv
  change fderiv ℝ (pd v f) p u = fderiv ℝ (pd u f) p v
  rw [H v,H u]
  exact (hf.isSymmSndFDerivAt (by simp)).eq u v

theorem pd_space_expand {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : P → E) (p : P) (w : ℝ³) : pd (w,0) f p = ∑ j, w j • sp j f p := by
  let L : ℝ³ →L[ℝ] P := (ContinuousLinearMap.id ℝ ℝ³).prod 0
  exact along_eq_sum ((fderiv ℝ f p).comp L) w

theorem mat_expand {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Y : P → ℝ³) (f : P → E) (p : P) : mat Y f p = tm f p + ∑ j, Y p j • sp j f p := by
  change fderiv ℝ f p (Y p,1) = _
  rw [show (Y p, (1 : ℝ)) = (0,1) + (Y p,0) by simp, map_add]
  rw [← pd_space_expand]

/-- The spatial derivative of a material derivative contains the strain commutator. -/
theorem sp_mat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : P → E}
    {Y : P → ℝ³} {p : P} (hf : ContDiffAt ℝ ∞ f p) (hY : ContDiffAt ℝ ∞ Y p) (i : Fin 3) :
    sp i (mat Y f) p = mat Y (sp i f) p + ∑ j, strain Y i j p • sp j f p := by
  have hL : DifferentiableAt ℝ (fun p ↦ (Y p,(1 : ℝ))) p :=
    (hY.differentiableAt (by simp)).prodMk (differentiableAt_const _)
  have hf₂ := (hf.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have h := fderiv_clm_apply hf₂ hL
  have hh (v : P) : fderiv ℝ (fun p ↦ (Y p,(1 : ℝ))) p v = (fderiv ℝ Y p v,0) :=
    congrArg (fun A : P →L[ℝ] P ↦ A v)
      (((hY.differentiableAt (by simp)).hasFDerivAt.prodMk (hasFDerivAt_const _ _)).fderiv)
  have hS (v : P) : (fderiv ℝ (fderiv ℝ f) p) (e i,0) v = pd v (sp i f) p := by
    have H := ((ContinuousLinearMap.apply ℝ E (e i,0)).hasFDerivAt.comp p hf₂.hasFDerivAt).fderiv
    exact ((hf.isSymmSndFDerivAt (by simp)).eq (e i,0) v).trans
      (congrArg (fun A : P →L[ℝ] E ↦ A v) H).symm
  have hR (j : Fin 3) := pd_map (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) j)
    (v := (e i,0)) (hY.differentiableAt (by simp))
  change fderiv ℝ (fun p ↦ fderiv ℝ f p (Y p,1)) p (e i,0) = _
  rw [h]
  change (fderiv ℝ f p) (fderiv ℝ (fun p ↦ (Y p,(1 : ℝ))) p (e i,0)) +
    (fderiv ℝ (fderiv ℝ f) p) (e i,0) (Y p,1) = _
  rw [hh,hS,add_comm]
  congr 1
  rw [show (fderiv ℝ f p) (fderiv ℝ Y p (e i,0),0) = _ from pd_space_expand f p _]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg (· • sp j f p) (hR j).symm

/-- A global spatially and temporally smooth representative of the slab data. -/
theorem extend_moving {T : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ} {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ}
    (H : IsMovingData T V Y θ) :
    ∃ (v : P → ℂ) (y : P → ℝ³) (ϑ : P → ℝ), ContDiff ℝ ∞ v ∧ ContDiff ℝ ∞ y ∧ ContDiff ℝ ∞ ϑ ∧
      EqOn (uncurry V) v (slab T) ∧ EqOn (uncurry Y) y (slab T) ∧ EqOn (uncurry θ) ϑ (slab T) := by
  obtain ⟨v,hv,hev⟩ := Schrodinger.extend_slab hT H.field.1
  choose y hy hey using fun i ↦ Schrodinger.extend_slab hT (H.velocity i).1
  obtain ⟨q,hq,heq⟩ := Schrodinger.extend_slab hT H.phase.1
  let B := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  refine ⟨v,fun p ↦ B.symm (fun i ↦ (y i p).re),fun p ↦ (q p).re,hv,?_,
    Complex.reCLM.contDiff.comp hq,hev,?_,?_⟩
  · exact B.symm.contDiff.comp (contDiff_pi.mpr fun i ↦ Complex.reCLM.contDiff.comp (hy i))
  · intro p hp
    apply B.injective
    funext i
    change Y p.1 p.2 i = (y i p).re
    exact congrArg Complex.re (hey i hp)
  · intro p hp
    exact congrArg Complex.re (heq hp)

theorem sp_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : P → E}
    {p : P} (hf : DifferentiableAt ℝ f p) (i : Fin 3) : sp i f p = dx i (fun x ↦ f (x,p.2)) p.1 := by
  let L := (ContinuousLinearMap.id ℝ ℝ³).prod (0 : ℝ³ →L[ℝ] ℝ)
  have hl : HasFDerivAt (fun x ↦ (x,p.2)) L p.1 :=
    (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
  exact (congrArg (fun A : ℝ³ →L[ℝ] E ↦ A (e i)) (hf.hasFDerivAt.comp p.1 hl).fderiv).symm

theorem tm_slice {T : ℝ} (hT : 0 < T) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ³ → ℝ → E} {g : P → E} (he : EqOn (uncurry f) g (slab T)) {p : P} (hp : p.2 ∈ Icc 0 T)
    (hg : DifferentiableAt ℝ g p) : tm g p = dt T f p.1 p.2 := by
  let L := (0 : ℝ →L[ℝ] ℝ³).prod (ContinuousLinearMap.id ℝ ℝ)
  have hs : HasFDerivAt (fun s : ℝ ↦ (p.1,s)) L p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  have ht := ((hg.hasFDerivAt.comp p.2 hs).hasDerivAt).hasDerivWithinAt (s := Icc 0 T)
  have hd := ht.congr (fun s hs ↦ he (x := (p.1,s)) ⟨mem_univ _,hs⟩)
    (he (x := p) ⟨mem_univ _,hp⟩)
  exact (hd.derivWithin (uniqueDiffOn_Icc hT p.2 hp)).symm

theorem mat_slice {T : ℝ} (hT : 0 < T) {f : ℝ³ → ℝ → ℝ} {Y : ℝ³ → ℝ → ℝ³}
    {g : P → ℝ} {y : P → ℝ³} (he : EqOn (uncurry f) g (slab T))
    (hy : EqOn (uncurry Y) y (slab T)) {p : P} (hp : p.2 ∈ Icc 0 T) (hg : DifferentiableAt ℝ g p) :
    mat y g p = scalarMotion T Y f p.1 p.2 := by
  have hel : (fun x ↦ g (x,p.2)) = (f · p.2) := funext fun x ↦ (he (x := (x,p.2)) ⟨mem_univ _,hp⟩).symm
  simp only [mat_expand,tm_slice hT he hp hg,← hy (x := p) ⟨mem_univ _,hp⟩,sp_slice hg,hel,scalarMotion]
  rw [along_eq_sum (fderiv ℝ (f · p.2) p.1) (Y p.1 p.2)]
  rfl

end GPFilament.PhaseForm
