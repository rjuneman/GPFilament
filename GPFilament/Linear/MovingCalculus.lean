/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.MovingDensity
import all GPFilament.Analysis.Calculus
import all GPFilament.Analysis.FreeEnergy
import all GPFilament.Analysis.SchrodingerJets
import all GPFilament.Analysis.SchrodingerEnergyIntegral
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.L2Space

/-! # Slab jets and the integrability of their pairings -/

@[expose] public noncomputable section

open MeasureTheory Set Function Filter InnerProductSpace
open scoped ContDiff ComplexConjugate Topology Laplacian Interval

namespace GPFilament.Moving

open Sobolev Schrodinger

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => ℝ³ × ℝ
local notation "e" => fun i : Fin 3 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ³)
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Icc (0 : ℝ) T)

/-- Spatial directional derivative in a coordinate direction. -/
def dx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 3) (f : ℝ³ → E) (x : ℝ³) : E := fderiv ℝ f x (e i)

/-- Derivatives on the slab in a spatial coordinate direction and in time. -/
abbrev direction (T : ℝ) (v : P) (f : ℝ³ → ℝ → ℂ) (x : ℝ³) (t : ℝ) :=
  fderivWithin ℝ (uncurry f) (slab T) (x,t) v

abbrev space (T : ℝ) (i : Fin 3) (f : ℝ³ → ℝ → ℂ) (x : ℝ³) (t : ℝ) :=
  fderivWithin ℝ (uncurry f) (slab T) (x,t) (e i,0)
abbrev time (T : ℝ) (f : ℝ³ → ℝ → ℂ) (x : ℝ³) (t : ℝ) :=
  fderivWithin ℝ (uncurry f) (slab T) (x,t) (0,1)

theorem space_eq {T : ℝ} (hT : 0 < T) {f : ℝ³ → ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (slab T)) (i : Fin 3) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (space T i f · t) = dx i (f · t) := by
  funext x
  have h := congrArg (fun A : ℝ³ →L[ℝ] ℂ ↦ A (e i)) (space_hasFDeriv hT hf x ht).fderiv
  change fderivWithin ℝ (uncurry f) (slab T) (x,t) (e i,0) = fderiv ℝ (f · t) x (e i)
  exact h.symm

theorem time_eq {T : ℝ} (hT : 0 < T) {f : ℝ³ → ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (slab T)) {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ³) :
    time T f x t = derivWithin (f x) (Icc 0 T) t :=
  ((time_hasDeriv hT hf x ht).derivWithin (uniqueDiffOn_Icc hT t ht)).symm

theorem time_deriv {T : ℝ} (hT : 0 < T) {f : ℝ³ → ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (slab T)) {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ³) :
    HasDerivWithinAt (f x) (time T f x t) (Icc 0 T) t :=
  time_hasDeriv hT hf x ht

theorem space_time {T : ℝ} (hT : 0 < T) {f : ℝ³ → ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (slab T)) (i : Fin 3) {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ³) :
    space T i (time T f) x t = time T (space T i f) x t :=
  by
    change dir T (e i,0) (dir T timeDir f) x t = dir T timeDir (dir T (e i,0) f) x t
    exact dir_comm hT _ _ hf x ht

theorem space_sobolev {T : ℝ} (hT : 0 < T) {f : ℝ³ → ℝ → ℂ}
    (hf : IsSlabSobolev T f) (i : Fin 3) : IsSlabSobolev T (space T i f) :=
  by
    change IsSlabSobolev T (dir T (e i,0) f)
    have hv : ‖(e i, (0 : ℝ))‖ ≤ 1 := by
      simpa only [spaceDir,spaceBasis,EuclideanSpace.basisFun_apply] using (spaceDir_norm i).le
    exact dir_sobolev hT _ hv hf

theorem time_sobolev {T : ℝ} (hT : 0 < T) {f : ℝ³ → ℝ → ℂ}
    (hf : IsSlabSobolev T f) : IsSlabSobolev T (time T f) :=
  dir_sobolev hT _ timeDir_norm.le hf

theorem dir_bounded {T : ℝ} (hT : 0 < T) {f : ℝ³ → ℝ → ℂ}
    (hf : IsSlabBounded T f) (v : P) : IsSlabBounded T (direction T v f) := by
  refine ⟨dir_smooth hT v hf.1, fun k ↦ ?_⟩
  obtain ⟨A,hA⟩ := hf.2 (k+1)
  exact ⟨‖v‖ * A, fun x t ht ↦ (jet_dir_bound hT v hf.1 k x ht).trans
    (mul_le_mul_of_nonneg_left (hA x t ht) (norm_nonneg _))⟩

theorem bounded_zero {T : ℝ} {a : ℝ³ → ℝ → ℂ} (ha : IsSlabBounded T a) :
    ∃ B, ∀ x t, t ∈ Icc 0 T → ‖a x t‖ ≤ B := by
  obtain ⟨B,hB⟩ := ha.2 0
  exact ⟨B, fun x t ht ↦ (norm_iteratedFDerivWithin_zero (f := uncurry a)).symm.le.trans (hB x t ht)⟩

theorem slab_smooth_slice {T : ℝ} (hT : 0 < T) {f : ℝ³ → ℝ → ℂ}
    (hf : IsSlabSobolev T f) {t : ℝ} (ht : t ∈ Icc 0 T) : IsSobolevSmooth (f · t) :=
  space_slice_smooth hT hf ht

theorem slab_sq_envelope {T : ℝ} (hT : 0 < T) {f : ℝ³ → ℝ → ℂ}
    (hf : IsSlabSobolev T f) : ∃ K : ℝ³ → ℝ, Integrable K ∧
      ∀ x t, t ∈ Icc 0 T → ‖f x t‖ ^ 2 ≤ K x :=
  square_envelope hT hf

theorem partial_sobolev {f : ℝ³ → ℂ} (hf : IsSobolevSmooth f) (i : Fin 3) :
    IsSobolevSmooth (dx i f) := by
  change IsSobolevSmooth (fun x ↦ fderiv ℝ f x (e i))
  simpa only [iteratedFDeriv_one_apply] using
    (evaluated_spatial_jet hf (fun _ : Fin 1 ↦ e i)).1

theorem l2 {f : ℝ³ → ℂ} (hf : IsSobolevSmooth f) : MemLp f 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm hf.1.continuous.aestronglyMeasurable]
  simpa only [norm_iteratedFDeriv_zero] using hf.2 0

theorem along_eq_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℝ³ →L[ℝ] E) (v : ℝ³) : A v = ∑ i, v i • A (e i) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v]
  simp only [map_sum,map_smul,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply]

theorem laplacian_eq_sum {f : ℝ³ → ℂ} (hf : ContDiff ℝ ∞ f) (x : ℝ³) :
    (Δ f) x = ∑ i, dx i (dx i f) x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin 3) ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  rw [EuclideanSpace.basisFun_apply, ← iteratedFDerivWithin_univ,
    iteratedFDerivWithin_two_apply _ uniqueDiffOn_univ (mem_univ _)]
  simp only [fderivWithin_univ,Matrix.cons_val_zero,Matrix.cons_val_one]
  have hh := ((ContinuousLinearMap.apply ℝ ℂ (e i)).hasFDerivAt.comp x
    (((hf.fderiv_right (m := 1) (by simp)).differentiable (by simp)) x).hasFDerivAt).fderiv
  exact (congrArg (fun A : ℝ³ →L[ℝ] ℂ ↦ A (e i)) hh).symm

theorem real_inner_complex (z w : ℂ) : ⟪z,w⟫_ℝ = z.re * w.re + z.im * w.im := by
  change (w * star z).re = _
  simp [Complex.mul_re,mul_comm]

/-- A continuous coefficient of bounded size. -/
def Bounded {E : Type*} [NormedAddCommGroup E] (a : ℝ³ → E) : Prop :=
  Continuous a ∧ ∃ M, ∀ x, ‖a x‖ ≤ M

namespace Bounded

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

theorem const (a : E) : Bounded (fun _ ↦ a) := ⟨continuous_const, ‖a‖, fun _ ↦ le_rfl⟩

theorem add {a b : ℝ³ → E} (ha : Bounded a) (hb : Bounded b) : Bounded (fun x ↦ a x + b x) := by
  obtain ⟨m,hm⟩ := ha.2
  obtain ⟨n,hn⟩ := hb.2
  exact ⟨ha.1.add hb.1, m+n, fun x ↦ (norm_add_le _ _).trans (add_le_add (hm x) (hn x))⟩

theorem neg {a : ℝ³ → E} (ha : Bounded a) : Bounded (fun x ↦ -a x) := by
  obtain ⟨m,hm⟩ := ha.2
  exact ⟨ha.1.neg, m, fun x ↦ (norm_neg _).le.trans (hm x)⟩

theorem sum {ι : Type*} (s : Finset ι) {a : ι → ℝ³ → E} (ha : ∀ i ∈ s, Bounded (a i)) :
    Bounded (fun x ↦ ∑ i ∈ s, a i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (0 : E)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (ha i (Finset.mem_insert_self _ _)).add (ih fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))

theorem map [NormedSpace ℝ E] [NormedSpace ℝ F] (L : E →L[ℝ] F) {a : ℝ³ → E} (ha : Bounded a) :
    Bounded (fun x ↦ L (a x)) := by
  obtain ⟨m,hm⟩ := ha.2
  exact ⟨L.continuous.comp ha.1, ‖L‖*m, fun x ↦ (L.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hm x) (norm_nonneg _))⟩

theorem norm_sq {a : ℝ³ → E} (ha : Bounded a) : Bounded (fun x ↦ ‖a x‖^2) := by
  obtain ⟨m,hm⟩ := ha.2
  exact ⟨ha.1.norm.pow 2, m^2, fun x ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hm x) 2⟩

theorem mulL2 {𝕜 : Type*} [NormedRing 𝕜] {a f : ℝ³ → 𝕜} (ha : Bounded a) (hf : MemLp f 2 volume) :
    MemLp (fun x ↦ a x * f x) 2 volume := by
  obtain ⟨m,hm⟩ := ha.2
  exact hf.of_le_mul (ha.1.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (.of_forall fun x ↦ (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hm x) (norm_nonneg _)))

theorem mulL1 {a f : ℝ³ → ℝ} (ha : Bounded a) (hf : Integrable f) :
    Integrable (fun x ↦ a x * f x) := by
  obtain ⟨m,hm⟩ := ha.2
  exact hf.bdd_mul ha.1.aestronglyMeasurable (.of_forall hm)

theorem innerL2 {a f : ℝ³ → ℂ} (ha : Bounded a) (hf : MemLp f 2 volume) :
    MemLp (fun x ↦ ⟪a x,f x⟫_ℝ) 2 volume := by
  obtain ⟨m,hm⟩ := ha.2
  exact hf.of_le_mul (ha.1.aestronglyMeasurable.inner hf.aestronglyMeasurable)
    (.of_forall fun x ↦ (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hm x) (norm_nonneg _)))

end Bounded

theorem bounded_slice {T : ℝ} {a : ℝ³ → ℝ → ℂ} (ha : IsSlabBounded T a)
    {t : ℝ} (ht : t ∈ Icc 0 T) : Bounded (a · t) := by
  obtain ⟨m,hm⟩ := bounded_zero ha
  exact ⟨ha.1.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
    (fun _ ↦ ⟨mem_univ _,ht⟩), m, fun x ↦ hm x t ht⟩

theorem partial_bounded_slice {T : ℝ} (hT : 0 < T) {a : ℝ³ → ℝ → ℂ} (ha : IsSlabBounded T a)
    (i : Fin 3) {t : ℝ} (ht : t ∈ Icc 0 T) : Bounded (dx i (a · t)) := by
  rw [← space_eq hT ha.1 i ht]
  simpa only [spaceDir,spaceBasis,EuclideanSpace.basisFun_apply] using
    bounded_slice (dir_bounded hT ha (spaceDir i)) ht

theorem l1_inner {f g : ℝ³ → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun x ↦ ⟪f x,g x⟫_ℝ) := by
  have h : MemLp (fun x ↦ ‖f x‖ * ‖g x‖) 1 volume := hf.norm.mul hg.norm
  rw [← memLp_one_iff_integrable]
  exact h.mono (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable) (.of_forall fun x ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact norm_inner_le_norm _ _)


theorem integral_partial_zero {f : ℝ³ → ℝ} (hf : Differentiable ℝ f) (i : Fin 3)
    (hi : Integrable f) (hd : Integrable (dx i f)) : ∫ x, dx i f x = 0 := by
  change Integrable (fun x ↦ fderiv ℝ f x (e i)) at hd
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := e i)
    (f := fun _ ↦ (1 : ℝ)) (g := f)
    (by simp) (by simpa only [one_mul,dx] using hd) (by simpa only [one_mul] using hi)
    (fun _ _ ↦ differentiableAt_const _) (fun x _ ↦ hf x)
  simpa [dx] using h

end GPFilament.Moving
