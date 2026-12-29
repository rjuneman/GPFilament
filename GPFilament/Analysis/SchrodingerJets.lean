/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.Calculus
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import GPFilament.Analysis.TimeExtension
import GPFilament.Analysis.TimeExtensionWeights

/-! # Differential operators on the closed slab -/

@[expose] public section

open MeasureTheory Set Function Filter InnerProductSpace
open scoped ContDiff Topology ComplexConjugate Laplacian

noncomputable section

namespace GPFilament

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => ℝ³ × ℝ
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Set.Icc (0 : ℝ) T)

/-- The classical Schrödinger equation on a closed time interval. -/
def IsSchrodingerSolution (c T : ℝ) (a b F Φ : ℝ³ → ℝ → ℂ) : Prop :=
  ∀ x, ∀ t ∈ Icc 0 T, Complex.I * c * derivWithin (Φ x) (Icc 0 T) t + (Δ (Φ · t)) x +
    a x t * Φ x t + b x t * conj (Φ x t) = F x t

namespace Schrodinger

open Sobolev

private theorem extend_slab {T : ℝ} (hT : 0 < T) {F : ℝ³ → ℝ → ℂ}
    (hF : ContDiffOn ℝ ∞ (uncurry F) (slab T)) :
    ∃ G : P → ℂ, ContDiff ℝ ∞ G ∧ EqOn (uncurry F) G (slab T) := by
  obtain ⟨a, ha⟩ := Prelim.exists_isExtensionWeight
  let η := T / 2
  have hη : 0 < η := half_pos hT
  let χ (x : ℝ) := 1 - Real.smoothTransition ((x - η / 2) / (η / 2))
  have hχ : Prelim.IsEndCutoff η χ := by
    refine ⟨contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _)), ?_, ?_⟩
    · intro x hx
      exact sub_eq_self.2 (Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (by linarith) (half_pos hη).le))
    · intro x hx
      exact sub_eq_zero.2 (Real.smoothTransition.one_of_one_le ((one_le_div (half_pos hη)).2 (by linarith))).symm
  have hf : ContDiffOn ℝ ∞ (uncurry fun t x ↦ F x t) (Icc 0 T ×ˢ univ) :=
    hF.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun _ hp ↦ ⟨mem_univ _, hp.1⟩
  let G (p : P) := Prelim.timeExtend a χ 0 T (F p.1) p.2
  refine ⟨G, (ha.contDiff_timeExtend hη (by dsimp [η]; linarith) hχ hf).comp
    (contDiff_snd.prodMk contDiff_fst), fun p hp ↦ ?_⟩
  exact ((Prelim.timeExtend_eq hη hχ (F p.1)).1 p.2 hp.2).symm

private theorem jet_of_extension {T : ℝ} (hT : 0 < T) {F G : P → ℂ}
    (hG : ContDiff ℝ ∞ G) (he : EqOn F G (slab T)) (k : ℕ) {p : P} (hp : p ∈ slab T) :
    iteratedFDerivWithin ℝ k F (slab T) p = iteratedFDeriv ℝ k G p := by
  rw [iteratedFDerivWithin_congr he hp, iteratedFDerivWithin_eq_iteratedFDeriv (slab_uniqueDiff hT)
    ((hG.of_le (by simp)).contDiffAt) hp]

private def dir (T : ℝ) (v : P) (F : ℝ³ → ℝ → ℂ) (x : ℝ³) (t : ℝ) : ℂ :=
  fderivWithin ℝ (uncurry F) (slab T) (x,t) v

private def timeDir : P := (0,1)

private def spaceBasis : OrthonormalBasis (Fin 3) ℝ ℝ³ :=
  EuclideanSpace.basisFun (Fin 3) ℝ

private def spaceDir (i : Fin 3) : P := (spaceBasis i,0)

private theorem timeDir_norm : ‖timeDir‖ = 1 := by simp [timeDir, Prod.norm_def]

private theorem spaceDir_norm (i : Fin 3) : ‖spaceDir i‖ = 1 := by
  simp [spaceDir, Prod.norm_def, spaceBasis.norm_eq_one]

private theorem dir_smooth {T : ℝ} (hT : 0 < T) (v : P) {F : ℝ³ → ℝ → ℂ}
    (hF : ContDiffOn ℝ ∞ (uncurry F) (slab T)) : ContDiffOn ℝ ∞ (uncurry (dir T v F)) (slab T) :=
  ((hF.fderivWithin (slab_uniqueDiff hT) (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiffOn_const)

private theorem jet_dir_bound {T : ℝ} (hT : 0 < T) (v : P) {F : ℝ³ → ℝ → ℂ}
    (hF : ContDiffOn ℝ ∞ (uncurry F) (slab T)) (k : ℕ) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖slabJet T k (dir T v F) x t‖ ≤ ‖v‖ * ‖slabJet T (k+1) F x t‖ := by
  let p := (x,t)
  have hp : p ∈ slab T := ⟨mem_univ _, ht⟩
  have h := norm_iteratedFDerivWithin_clm_apply_const
    ((hF.fderivWithin (slab_uniqueDiff hT) (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)) p hp)
    (slab_uniqueDiff hT) hp (by simp : (k : ℕ∞ω) ≤ ∞) (c := v)
  change ‖slabJet T k (dir T v F) x t‖ ≤ _
  refine h.trans_eq ?_
  have he := norm_jet_jet (slab_uniqueDiff hT) (uncurry F) hp 1 k
  let U := continuousMultilinearCurryFin1 ℝ P ℂ
  have heq : EqOn (fderivWithin ℝ (uncurry F) (slab T))
      (U ∘ iteratedFDerivWithin ℝ 1 (uncurry F) (slab T)) (slab T) := by
    intro q hq
    apply ContinuousLinearMap.ext
    intro y
    exact (iteratedFDerivWithin_one_apply (slab_uniqueDiff hT q hq) (fun _ ↦ y)).symm
  have hn := U.norm_iteratedFDerivWithin_comp_left (iteratedFDerivWithin ℝ 1 (uncurry F) (slab T))
    (slab_uniqueDiff hT) hp k
  rw [← iteratedFDerivWithin_congr heq hp] at hn
  change ‖v‖ * ‖iteratedFDerivWithin ℝ k (fderivWithin ℝ (uncurry F) (slab T)) (slab T) p‖ =
    ‖v‖ * ‖iteratedFDerivWithin ℝ (k+1) (uncurry F) (slab T) p‖
  rw [hn,he,Nat.add_comm 1 k]

private theorem dir_bound {T A : ℝ} (hT : 0 < T) {v : P} (hv : ‖v‖ ≤ 1) {F : ℝ³ → ℝ → ℂ}
    (hF : ContDiffOn ℝ ∞ (uncurry F) (slab T)) {k : ℕ} (hA : SlabBound T (k+1) A F) :
    SlabBound T k A (dir T v F) := by
  intro t ht
  have h (x : ℝ³) : ‖slabJet T k (dir T v F) x t‖^2 ≤ ‖slabJet T (k+1) F x t‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((jet_dir_bound hT v hF k x ht).trans
      (mul_le_of_le_one_left (norm_nonneg _) hv)) 2
  obtain ⟨hi,hb⟩ := square_integral_comparison (slice_continuous hT (dir_smooth hT v hF) k ht).aestronglyMeasurable
    (hA t ht).1 h
  exact ⟨hi,hb.trans (hA t ht).2⟩

private theorem dir_sobolev {T : ℝ} (hT : 0 < T) (v : P) (hv : ‖v‖ ≤ 1) {F : ℝ³ → ℝ → ℂ}
    (hF : IsSlabSobolev T F) : IsSlabSobolev T (dir T v F) :=
  ⟨dir_smooth hT v hF.1, fun k ↦ ⟨(hF.2 (k+1)).choose, dir_bound hT hv hF.1 (hF.2 (k+1)).choose_spec⟩⟩

private theorem dir_of_extension {T : ℝ} (hT : 0 < T) (v : P) {F : ℝ³ → ℝ → ℂ} {G : P → ℂ}
    (hG : ContDiff ℝ ∞ G) (he : EqOn (uncurry F) G (slab T)) {p : P} (hp : p ∈ slab T) :
    dir T v F p.1 p.2 = fderiv ℝ G p v := by
  change fderivWithin ℝ (uncurry F) (slab T) p v = _
  rw [fderivWithin_congr he (he hp)]
  exact congrArg (fun L : P →L[ℝ] ℂ ↦ L v)
    ((hG.differentiable (by simp) p).fderivWithin (slab_uniqueDiff hT p hp))

private theorem time_hasDeriv {T : ℝ} (hT : 0 < T) {F : ℝ³ → ℝ → ℂ}
    (hF : ContDiffOn ℝ ∞ (uncurry F) (slab T)) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (F x) (dir T timeDir F x t) (Icc 0 T) t := by
  obtain ⟨G,hG,he⟩ := extend_slab hT hF
  rw [dir_of_extension hT timeDir hG he (p := (x,t)) ⟨mem_univ _,ht⟩]
  have hx : HasFDerivAt (fun r : ℝ ↦ (x,r))
      ((0 : ℝ →L[ℝ] ℝ³).prod (ContinuousLinearMap.id ℝ ℝ)) t :=
    (hasFDerivAt_const x t).prodMk (hasFDerivAt_id t)
  have hh := ((hG.differentiable (by simp) (x,t)).hasFDerivAt.comp t hx).hasDerivAt
  exact hh.hasDerivWithinAt.congr (fun r hr ↦ he (x := (x,r)) ⟨mem_univ _,hr⟩)
    (he (x := (x,t)) ⟨mem_univ _,ht⟩)

private theorem space_hasFDeriv {T : ℝ} (_hT : 0 < T) {F : ℝ³ → ℝ → ℂ}
    (hF : ContDiffOn ℝ ∞ (uncurry F) (slab T)) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasFDerivAt (F · t) ((fderivWithin ℝ (uncurry F) (slab T) (x,t)).comp
      ((ContinuousLinearMap.id ℝ ℝ³).prod (0 : ℝ³ →L[ℝ] ℝ))) x := by
  let L := (ContinuousLinearMap.id ℝ ℝ³).prod (0 : ℝ³ →L[ℝ] ℝ)
  have hx : HasFDerivAt (fun y : ℝ³ ↦ (y,t)) L x := (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  exact ((hF (x,t) ⟨mem_univ _,ht⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt.comp_hasFDerivAt x hx
    (.of_forall fun y ↦ show (y,t) ∈ slab T from ⟨mem_univ y,ht⟩)

private theorem dir_comm {T : ℝ} (hT : 0 < T) (v w : P) {F : ℝ³ → ℝ → ℂ}
    (hF : ContDiffOn ℝ ∞ (uncurry F) (slab T)) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    dir T v (dir T w F) x t = dir T w (dir T v F) x t := by
  obtain ⟨G,hG,he⟩ := extend_slab hT hF
  let g (v : P) (p : P) := fderiv ℝ G p v
  have hg (v : P) : ContDiff ℝ ∞ (g v) := (hG.fderiv_right (by simp)).clm_apply contDiff_const
  have hj (v : P) : EqOn (uncurry (dir T v F)) (g v) (slab T) :=
    fun p hp ↦ dir_of_extension hT v hG he hp
  rw [dir_of_extension hT v (hg w) (hj w) (p := (x,t)) ⟨mem_univ _,ht⟩,
    dir_of_extension hT w (hg v) (hj v) (p := (x,t)) ⟨mem_univ _,ht⟩]
  have hD (v : P) : fderiv ℝ (g v) (x,t) =
      (ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ G) (x,t)) :=
    ((ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp (x,t)
      (((hG.fderiv_right (m := 1) (by simp)).differentiable (by simp)) (x,t)).hasFDerivAt).fderiv
  rw [hD w,hD v]
  exact (hG.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w

private theorem laplacian_slice {T : ℝ} (hT : 0 < T) {F : ℝ³ → ℝ → ℂ}
    (hF : ContDiffOn ℝ ∞ (uncurry F) (slab T)) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (Δ (F · t)) x = ∑ i, dir T (spaceDir i) (dir T (spaceDir i) F) x t := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ spaceBasis]
  change (∑ i, iteratedFDeriv ℝ 2 (F · t) x ![spaceBasis i, spaceBasis i]) = _
  apply Finset.sum_congr rfl
  intro i _
  rw [← iteratedFDerivWithin_univ, iteratedFDerivWithin_two_apply _ uniqueDiffOn_univ (mem_univ _)]
  simp only [fderivWithin_univ, Matrix.cons_val_zero, Matrix.cons_val_one]
  have he (y : ℝ³) : fderiv ℝ (F · t) y (spaceBasis i) = dir T (spaceDir i) F y t :=
    congrArg (fun A : ℝ³ →L[ℝ] ℂ ↦ A (spaceBasis i)) (space_hasFDeriv hT hF y ht).fderiv
  have hd : Differentiable ℝ (fderiv ℝ (F · t)) := by
    have hc : ContDiff ℝ ∞ (fun y : ℝ³ ↦ (y,t)) := contDiff_id.prodMk contDiff_const
    have hh : ContDiff ℝ ∞ (F · t) := contDiffOn_univ.mp (hF.comp hc.contDiffOn
      (fun y _ ↦ ⟨mem_univ y,ht⟩))
    exact (hh.fderiv_right (m := 1) (by simp)).differentiable (by simp)
  have hh := ((ContinuousLinearMap.apply ℝ ℂ (spaceBasis i)).hasFDerivAt.comp x (hd x).hasFDerivAt).fderiv
  change fderiv ℝ (fun y ↦ fderiv ℝ (F · t) y (spaceBasis i)) x = _ at hh
  simp_rw [he] at hh
  exact (congrArg (fun A : ℝ³ →L[ℝ] ℂ ↦ A (spaceBasis i)) hh).symm.trans
    (congrArg (fun A : ℝ³ →L[ℝ] ℂ ↦ A (spaceBasis i))
      (space_hasFDeriv hT (dir_smooth hT (spaceDir i) hF) x ht).fderiv)

end Schrodinger
end GPFilament

end
