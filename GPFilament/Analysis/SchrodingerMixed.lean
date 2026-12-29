/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.SchrodingerCutoff
import all GPFilament.Analysis.SchrodingerBandBounds
import all GPFilament.Analysis.SchrodingerJets
import all GPFilament.Analysis.FreeEnergy
import all GPFilament.Analysis.SchrodingerFourier
import all GPFilament.Analysis.SobolevJets
import all GPFilament.Analysis.Calculus
import all GPFilament.Wave.Energy

/-! # Control of mixed derivatives from the free equation -/

@[expose] public section

open MeasureTheory Set Function Filter
open scoped ContDiff Topology

noncomputable section

namespace GPFilament.Schrodinger

open Sobolev

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => ℝ³ × ℝ
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Set.Icc (0 : ℝ) T)

private def SpaceBound (T : ℝ) (k : ℕ) (A : ℝ) (W : ℝ³ → ℝ → ℂ) : Prop :=
  ∀ j ≤ k, ∀ t ∈ Icc 0 T, (∫ x, ‖iteratedFDeriv ℝ j (W · t) x‖^2) ≤ A^2

private theorem space_dir_jet {T : ℝ} (hT : 0 < T) {W : ℝ³ → ℝ → ℂ}
    (hW : IsSlabSobolev T W) (v : ℝ³) (j : ℕ) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖iteratedFDeriv ℝ j (dir T (v,0) W · t) x‖ ≤ ‖v‖ * ‖iteratedFDeriv ℝ (j+1) (W · t) x‖ := by
  let L := ContinuousLinearMap.apply ℝ ℂ v
  have he : (dir T (v,0) W · t) = L ∘ fderiv ℝ (W · t) :=
    funext fun y ↦ (congrArg (fun A : ℝ³ →L[ℝ] ℂ ↦ A v)
      (space_hasFDeriv hT hW.1 y ht).fderiv).symm
  have hs : ContDiff ℝ ∞ (fderiv ℝ (W · t)) := (space_slice_smooth hT hW ht).1.fderiv_right (by simp)
  rw [he]
  refine (L.norm_iteratedFDeriv_comp_left hs.contDiffAt (by simp)).trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  have hL : ‖L‖ ≤ ‖v‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    fun A ↦ (A.le_opNorm v).trans_eq (mul_comm _ _)
  exact mul_le_mul_of_nonneg_right hL (norm_nonneg _)

private theorem space_dir_bound {T A : ℝ} (hT : 0 < T) {W : ℝ³ → ℝ → ℂ} (hW : IsSlabSobolev T W)
    {v : ℝ³} (hv : ‖v‖ ≤ 1) {m : ℕ} (hB : SpaceBound T (m+1) A W) :
    SpaceBound T m A (dir T (v,0) W) := by
  intro k hk t ht
  have hvs : ‖(v,(0:ℝ))‖ ≤ 1 := by simpa [Prod.norm_def] using hv
  have hh := dir_sobolev hT (v,0) hvs hW
  exact (integral_mono ((space_slice_smooth hT hh ht).2 k) ((space_slice_smooth hT hW ht).2 (k+1))
    (fun x ↦ pow_le_pow_left₀ (norm_nonneg _) ((space_dir_jet hT hW v k x ht).trans
      (mul_le_of_le_one_left (norm_nonneg _) hv)) 2)).trans (hB _ (by omega) t ht)

private theorem time_dir_eq {c T : ℝ} (hc : 0 < c) (hT : 0 < T) {F W : ℝ³ → ℝ → ℂ}
    (hW : ContDiffOn ℝ ∞ (uncurry W) (slab T)) (he : IsSchrodingerSolution c T 0 0 F W)
    (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    dir T timeDir W x t = sourceFactor c *
      (F x t - ∑ i, dir T (spaceDir i) (dir T (spaceDir i) W) x t) := by
  have hh := (free_iff_dir hT hW).mp he x t ht
  have hh' : Complex.I * (c:ℂ) * dir T timeDir W x t =
      F x t - ∑ i, dir T (spaceDir i) (dir T (spaceDir i) W) x t := eq_sub_of_add_eq hh
  have H : sourceFactor c * (Complex.I * (c:ℂ)) = 1 := by
    have hnc : (c:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    unfold sourceFactor
    field_simp
    calc
      _ = -(Complex.I^2) := by ring
      _ = _ := by simp [Complex.I_sq]
  rw [← hh', ← mul_assoc, H, one_mul]

private theorem time_dir_bound {c T A : ℝ} (hc : 0 < c) (hT : 0 < T)
    {F W : ℝ³ → ℝ → ℂ} (hF : IsSlabSobolev T F) (hW : IsSlabSobolev T W)
    (he : IsSchrodingerSolution c T 0 0 F W) {m : ℕ}
    (hF' : SpaceBound T m A F) (hW' : SpaceBound T (m+2) A W) :
    SpaceBound T m (4*‖sourceFactor c‖*A) (dir T timeDir W) := by
  intro k hk t ht
  let V (i : Fin 3) := dir T (spaceDir i) (dir T (spaceDir i) W)
  have hVs (i : Fin 3) : IsSlabSobolev T (V i) :=
    dir_sobolev hT _ (spaceDir_norm i).le (dir_sobolev hT _ (spaceDir_norm i).le hW)
  have hV (i : Fin 3) : SpaceBound T m A (V i) := space_dir_bound hT
    (dir_sobolev hT _ (spaceDir_norm i).le hW) (spaceBasis.norm_eq_one i).le
    (space_dir_bound hT hW (spaceBasis.norm_eq_one i).le hW')
  let Pj (i : Fin 3) (x : ℝ³) := iteratedFDeriv ℝ k (V i · t) x
  let J := iteratedFDeriv ℝ k (F · t)
  let L := ContinuousLinearMap.mul ℝ ℂ (sourceFactor c)
  have hEq : (dir T timeDir W · t) = L ∘ ((F · t) - fun x ↦ ∑ i, V i x t) :=
    funext fun x ↦ time_dir_eq hc hT hW.1 he x ht
  have hfs := (space_slice_smooth hT hF ht).1
  have hvs (i : Fin 3) := (space_slice_smooth hT (hVs i) ht).1
  have hsum : ContDiff ℝ ∞ (fun x ↦ ∑ i, V i x t) := ContDiff.sum fun i _ ↦ hvs i
  have hfs' : ContDiff ℝ ∞ ((F · t) - fun x ↦ ∑ i, V i x t) := hfs.sub hsum
  have hD (x : ℝ³) : ‖iteratedFDeriv ℝ k (dir T timeDir W · t) x‖ ≤
      ‖sourceFactor c‖*(‖J x‖ + ∑ i, ‖Pj i x‖) := by
    rw [hEq, L.iteratedFDeriv_comp_left hfs'.contDiffAt (by simp),
      iteratedFDeriv_sub (hfs.of_le (by simp)) (hsum.of_le (by simp)),
      iteratedFDeriv_sum (fun i _ ↦ (hvs i).of_le (by simp))]
    refine (L.norm_compContinuousMultilinearMap_le _).trans ?_
    have hL : ‖L‖ ≤ ‖sourceFactor c‖ := ContinuousLinearMap.opNorm_mul_apply_le ℝ ℂ _
    change ‖L‖ * ‖J x - ∑ i, Pj i x‖ ≤ _
    exact mul_le_mul hL ((norm_sub_le _ _).trans (add_le_add_right (norm_sum_le _ _) _))
      (norm_nonneg _) (norm_nonneg _)
  let q (i : Fin 3 ⊕ Unit) (x : ℝ³) := ‖sourceFactor c‖ *
    (match i with | .inl j => ‖Pj j x‖ | .inr _ => ‖J x‖)
  have hq (i : Fin 3 ⊕ Unit) : Integrable (fun x ↦ q i x^2) ∧
      (∫ x, q i x^2) ≤ (‖sourceFactor c‖*A)^2 := by
    have hscaled {f : ℝ³ → ℂ} (hf : IsSobolevSmooth f)
        (hb : (∫ x, ‖iteratedFDeriv ℝ k f x‖^2) ≤ A^2) :
        Integrable (fun x ↦ (‖sourceFactor c‖ * ‖iteratedFDeriv ℝ k f x‖)^2) ∧
          (∫ x, (‖sourceFactor c‖ * ‖iteratedFDeriv ℝ k f x‖)^2) ≤ (‖sourceFactor c‖*A)^2 := by
      simp only [mul_pow,integral_const_mul]
      exact ⟨(hf.2 k).const_mul _,mul_le_mul_of_nonneg_left hb (sq_nonneg _)⟩
    cases i with
    | inl i => exact hscaled (space_slice_smooth hT (hVs i) ht) (hV i k hk t ht)
    | inr i => exact hscaled (space_slice_smooth hT hF ht) (hF' k hk t ht)
  let Z := dir T timeDir W
  have hz : IsSlabSobolev T Z := dir_sobolev hT _ timeDir_norm.le hW
  have hb (x : ℝ³) : ‖iteratedFDeriv ℝ k (Z · t) x‖ ≤ ∑ i, q i x := by
    refine (hD x).trans_eq ?_
    rw [Fintype.sum_sum_type]
    simp only [q, Fintype.sum_unique, ← Finset.mul_sum]
    ring
  refine (square_sum_bound Finset.univ
    (((space_slice_smooth hT hz ht).1.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable)
    (fun i _ ↦ hq i) hb).2.trans_eq ?_
  simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin,Fintype.card_unit,Nat.reduceAdd,Nat.cast_ofNat]
  ring

private theorem jet_dir_snoc {T : ℝ} (hT : 0 < T) {F : ℝ³ → ℝ → ℂ}
    (hF : ContDiffOn ℝ ∞ (uncurry F) (slab T)) {k : ℕ} (u : Fin (k+1) → P) (x : ℝ³)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    slabJet T (k+1) F x t u = slabJet T k (dir T (u (Fin.last k)) F) x t (Fin.init u) := by
  let p := (x,t)
  have hp : p ∈ slab T := ⟨mem_univ _,ht⟩
  let v := u (Fin.last k)
  let L := ContinuousLinearMap.apply ℝ ℂ v
  have hf := hF.fderivWithin (slab_uniqueDiff hT) (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)
  have he := L.iteratedFDerivWithin_comp_left (hf p hp) (slab_uniqueDiff hT) hp
    (by simp : (k : ℕ∞ω) ≤ ∞)
  have he' := congrArg (fun M : P [×k]→L[ℝ] ℂ ↦ M (Fin.init u)) he
  change slabJet T k (dir T v F) x t (Fin.init u) =
    (iteratedFDerivWithin ℝ k (fderivWithin ℝ (uncurry F) (slab T)) (slab T) p (Fin.init u)) v at he'
  exact (iteratedFDerivWithin_succ_apply_right (slab_uniqueDiff hT) hp u).trans he'.symm

private theorem space_of_slab {T A : ℝ} (hT : 0 < T) {F : ℝ³ → ℝ → ℂ}
    (hF : IsSlabSobolev T F) {m : ℕ} (hB : ∀ j ≤ m, SlabBound T j (A^2) F) :
    SpaceBound T m A F := by
  intro k hk t ht
  exact (integral_mono ((space_slice_smooth hT hF ht).2 k) (hB k hk t ht).1
    (fun x ↦ pow_le_pow_left₀ (norm_nonneg _) (Sobolev.norm_slice_jet hT ht hF.1 k x) 2)).trans
      (hB k hk t ht).2

set_option synthInstance.maxHeartbeats 80000 in
private theorem mixed_bound {c T : ℝ} (hc : 0 < c) (hT : 0 < T) (k : ℕ) :
    ∃ C ≥ 0, ∀ {A : ℝ}, 0 ≤ A → ∀ {F W : ℝ³ → ℝ → ℂ}, IsSlabSobolev T F → IsSlabSobolev T W →
      IsSchrodingerSolution c T 0 0 F W → (∀ j ≤ 2*k, SlabBound T j (A^2) F) →
      SpaceBound T (2*k) A W → SlabBound T k ((C*A)^2) W := by
  induction k with
  | zero =>
    refine ⟨1,zero_le_one,fun {A} hA {F W} hF hW he hF' hW' t ht ↦ ?_⟩
    have heq : (fun x ↦ ‖slabJet T 0 W x t‖^2) = (fun x ↦ ‖W x t‖^2) :=
      funext fun _ ↦ congrArg (fun z : ℝ ↦ z^2) norm_iteratedFDerivWithin_zero
    rw [heq,one_mul]
    refine ⟨energy_slice_integrable hW ht, ?_⟩
    simpa only [norm_iteratedFDeriv_zero] using hW' 0 (by simp) t ht
  | succ k ih =>
    obtain ⟨C,hC,h⟩ := ih
    let D := 1 + 4*‖sourceFactor c‖
    let N := (Fintype.card (Fin (k+1) → Fin 3 ⊕ Unit) : ℝ)
    have hD : 1 ≤ D := by dsimp [D]; linarith [norm_nonneg (sourceFactor c)]
    have hD₀ : 0 ≤ D := zero_le_one.trans hD
    refine ⟨N^2*C*D, by positivity, ?_⟩
    intro A hA F W hF hW he hF' hW' t ht
    have hA' : A ≤ D*A := by nlinarith
    have hA₂ : A^2 ≤ (D*A)^2 := pow_le_pow_left₀ hA hA' _
    have hj (i : Fin 3 ⊕ Unit) : SlabBound T k ((C*(D*A))^2) (dir T (GPFilament.energyCoordinates i) W) := by
      let v := GPFilament.energyCoordinates i
      have hv : ‖v‖ ≤ 1 := (GPFilament.coordinate_norm i).le
      apply h (mul_nonneg hD₀ hA) (dir_sobolev hT v hv hF) (dir_sobolev hT v hv hW) (free_dir hT v hW.1 he)
      · intro j hj
        have hB := dir_bound hT hv hF.1 (hF' (j+1) (by omega))
        exact fun s hs ↦ ⟨(hB s hs).1,(hB s hs).2.trans hA₂⟩
      · cases i with
        | inl i =>
          let w := EuclideanSpace.single i (1:ℝ)
          have hw : ‖w‖ ≤ 1 := by simp [w, EuclideanSpace.single, PiLp.norm_single]
          have hB := space_dir_bound hT hW hw (m := 2*k)
            (fun j hj s hs ↦ hW' j (by omega) s hs)
          exact fun j hj s hs ↦ (hB j hj s hs).trans hA₂
        | inr i =>
          have hB := time_dir_bound hc hT hF hW he (m := 2*k)
            (space_of_slab hT hF (fun j hj ↦ hF' j (by omega))) hW'
          intro j hj s hs
          exact (hB j hj s hs).trans (pow_le_pow_left₀ (by positivity) (by dsimp [D]; nlinarith) 2)
    let q (u : Fin (k+1) → Fin 3 ⊕ Unit) (x : ℝ³) :=
      ‖slabJet T (k+1) W x t (GPFilament.energyCoordinates ∘ u)‖^2
    have hq (u : Fin (k+1) → Fin 3 ⊕ Unit) : Integrable (q u) ∧
        (∫ x, q u x) ≤ (C*(D*A))^2 := by
      let v := GPFilament.energyCoordinates (u (Fin.last k))
      have heq : q u = (fun x ↦ ‖slabJet T k (dir T v W) x t (Fin.init (GPFilament.energyCoordinates ∘ u))‖^2) :=
        funext fun x ↦ congrArg (fun z : ℂ ↦ ‖z‖^2) (jet_dir_snoc hT hW.1 _ x ht)
      rw [heq]
      have hv : ‖v‖ ≤ 1 := (GPFilament.coordinate_norm _).le
      have hh := hj (u (Fin.last k)) t ht
      have hl (x : ℝ³) : ‖slabJet T k (dir T v W) x t (Fin.init (GPFilament.energyCoordinates ∘ u))‖^2 ≤
          ‖slabJet T k (dir T v W) x t‖^2 := by
        apply pow_le_pow_left₀ (norm_nonneg _)
        exact ((slabJet T k (dir T v W) x t).le_opNorm_mul_prod_of_le
          (b := fun _ ↦ 1) (fun _ ↦ (GPFilament.coordinate_norm _).le)).trans_eq (by simp)
      have hi := square_integral_comparison
        (((ContinuousMultilinearMap.apply ℝ _ ℂ _).continuous.comp
          (slice_continuous hT (dir_smooth hT v hW.1) k ht)).aestronglyMeasurable) hh.1 hl
      exact ⟨hi.1,hi.2.trans hh.2⟩
    have hI : Integrable (fun x ↦ N^2 * ∑ u, q u x) :=
      (integrable_finsetSum Finset.univ fun u _ ↦ (hq u).1).const_mul _
    have hcJ : Continuous (fun x ↦ ‖slabJet T (k+1) W x t‖) :=
      (slice_continuous hT hW.1 (k+1) ht).norm
    obtain ⟨hi,hb⟩ := square_integral_comparison hcJ.aestronglyMeasurable hI
      (fun x ↦ by simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
        norm_spacetime_jet_sq (slabJet T (k+1) W x t))
    simp only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hi hb
    refine ⟨hi,hb.trans ?_⟩
    rw [integral_const_mul, integral_finsetSum Finset.univ fun u _ ↦ (hq u).1]
    have hn : 1 ≤ N := by dsimp [N]; exact_mod_cast Fintype.card_pos
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ (hq u).2) (sq_nonneg N)).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change N^2 * (N * (C*(D*A))^2) ≤ (N^2*C*D*A)^2
    have hNN := mul_le_mul_of_nonneg_right hn (show 0 ≤ N^3*(C*(D*A))^2 by positivity)
    nlinarith only [hNN]

end GPFilament.Schrodinger

end
