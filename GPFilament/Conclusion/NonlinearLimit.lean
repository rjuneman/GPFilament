/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Conclusion.NonlinearIteration
import all GPFilament.Conclusion.NonlinearIteration
import all GPFilament.Conclusion.NonlinearBounds
import all GPFilament.Conclusion.NonlinearAlgebra
import all GPFilament.Conclusion.HigherCommutation
import all GPFilament.Analysis.Evolution
import all GPFilament.Analysis.FreeEnergy
import all GPFilament.Analysis.SchrodingerMixed
import all GPFilament.Analysis.SchrodingerPicard
import all GPFilament.Analysis.SchrodingerCauchy
import all GPFilament.Analysis.SchrodingerTimeCauchy

/-! # Time derivatives and the closed-slab limit of the nonlinear iteration -/

@[expose] public section

open MeasureTheory Set Function Filter
open scoped ContDiff Topology ComplexConjugate

noncomputable section

namespace GPFilament.Conclusion

open Sobolev Schrodinger

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "U" => ℝ³ → ℝ → ℂ

private theorem spatial_uniform {T : ℝ} (hT : 0 < T) {W : ℕ → U}
    (hW : SpatialCauchy T W) (m : ℕ) :
    ∃ B ≥ 0, ∀ n t, t ∈ Icc 0 T → hNorm m (W n · t) ≤ B := by
  obtain ⟨N,hN⟩ := hW.2 m 1 zero_lt_one
  have hh (n : ℕ) := isCompact_Icc.exists_bound_of_continuousOn (hNorm_continuous hT (hW.1 n) m)
  choose C hC using hh
  let B := ∑ j ∈ Finset.range (N+1), |C j|
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hb (n : ℕ) (hn : n ≤ N) (t : ℝ) (ht : t ∈ Icc 0 T) : hNorm m (W n · t) ≤ B :=
    (le_abs_self _).trans ((hC n t ht).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i ↦ |C i|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr (by omega)))))
  refine ⟨B+1,by positivity,fun n t ht ↦ ?_⟩
  by_cases hn : n ≤ N
  · exact (hb n hn t ht).trans (le_add_of_nonneg_right zero_le_one)
  have he : W n = (W n-W N)+W N := by abel
  have hu := add_at hT (slab_sub hT (hW.1 n) (hW.1 N)) (hW.1 N) m ht
  rw [← he] at hu
  exact (hu.trans (add_le_add (hN n (by omega) N le_rfl t ht) (hb N le_rfl t ht))).trans_eq (add_comm _ _)

private theorem spatial_mul {T : ℝ} (hT : 0 < T) {W Z : ℕ → U}
    (hW : SpatialCauchy T W) (hZ : SpatialCauchy T Z) : SpatialCauchy T (fun n ↦ W n*Z n) := by
  refine ⟨fun n ↦ slab_mul hT (hW.1 n) (hZ.1 n),fun m η hη ↦ ?_⟩
  let l := max m 3
  have hl : 3 ≤ l := le_max_right _ _
  let D := algebraConst l hl
  have hD₁ : 1 ≤ D := le_max_right _ _
  have hD : 0 ≤ D := zero_le_one.trans hD₁
  obtain ⟨B,hB,hb⟩ := spatial_uniform hT hW l
  obtain ⟨C,hC,hc⟩ := spatial_uniform hT hZ l
  let δ := η/(1+D*(B+C))
  have hd : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N,hN⟩ := hW.2 l δ hd
  obtain ⟨M,hM⟩ := hZ.2 l δ hd
  refine ⟨max N M,fun n hn n' hn' t ht ↦ ?_⟩
  have h₁ := hN n ((le_max_left _ _).trans hn) n' ((le_max_left _ _).trans hn') t ht
  have h₂ := hM n ((le_max_right _ _).trans hn) n' ((le_max_right _ _).trans hn') t ht
  refine ((norm_mono (le_max_left m 3) _).trans
    ((product_diff_at hT hl (hW.1 n) (hW.1 n') (hZ.1 n) (hZ.1 n') ht).trans ?_))
  have h₃ := mul_le_mul (hb n t ht) h₂ (hNorm_nonneg _ _) hB
  have h₄ := mul_le_mul h₁ (hc n' t ht) (hNorm_nonneg _ _) hd.le
  refine ((mul_le_mul_of_nonneg_left (add_le_add h₃ h₄) hD).trans_eq
    (show D*(B*δ+δ*C) = D*(B+C)*δ by ring)).trans ?_
  dsimp [δ]
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith only [hη]

private theorem through_mul {T : ℝ} (hT : 0 < T) {k : ℕ} {W Z : ℕ → U}
    (hW : Through T k W) (hZ : Through T k Z) : Through T k (fun n ↦ W n*Z n) := by
  induction k generalizing W Z with
  | zero =>
    intro j hj
    have hj' : j = 0 := by omega
    subst j
    exact spatial_mul hT (hW 0 le_rfl) (hZ 0 le_rfl)
  | succ k ih =>
    intro j hj
    cases j with
    | zero => exact spatial_mul hT (hW 0 (Nat.zero_le _)) (hZ 0 (Nat.zero_le _))
    | succ j =>
      have hw : Through T k W := fun j hj ↦ hW j (by omega)
      have hz : Through T k Z := fun j hj ↦ hZ j (by omega)
      have h := (ih hW.derivative hz).add hT (ih hw hZ.derivative)
      exact (h j (by omega)).congr (fun n ↦
        (dir_mul_eq hT timeDir ((hW 0 (Nat.zero_le _)).1 n).1 ((hZ 0 (Nat.zero_le _)).1 n).1).timeIter j)

private theorem through_source {T : ℝ} (hT : 0 < T) {V R : U}
    (hV : IsSlabBounded T V) (hR : IsSlabSobolev T R) {k : ℕ} {W : ℕ → U} (hW : Through T k W) :
    Through T k (fun n ↦ correctionSource V R (W n)) := by
  have hH := through_mul hT hW hW
  have hP := through_mul hT (hW.conjugate hT) hW
  have h₀ := (hH.mul_coeff hT (bounded_conj hT hV)).add hT
    (hP.mul_coeff hT (bounded_mul hT (scale_bounded T 2) hV))
  have h₁ := (h₀.add hT (through_mul hT hP hW)).scale hT (-1)
  have he : Through T k (fun n ↦ remainder V (W n)) := h₁.congr (fun n x t _ ↦ by
    change -_ = (-1:ℂ)*_
    ring)
  exact ((Through.const hT hR).add hT he |>.scale hT (-1)).congr (fun n x t _ ↦ by
    change -_ = (-1:ℂ)*_
    ring)

private theorem iterates_time_cauchy {c T : ℝ} (hc : 0 < c) (hT : 0 < T)
    {V R : U} (hV : IsSlabBounded T V) (hR : IsSlabSobolev T R)
    {W : ℕ → U} (hW : SpatialCauchy T W)
    (he : ∀ n, IsSchrodingerSolution c T (linearA V) (linearB V) (correctionSource V R (W n)) (W (n+1)))
    (k : ℕ) : Through T k W := by
  induction k with
  | zero =>
    intro j hj
    have hj' : j = 0 := by omega
    subst j
    exact hW
  | succ k ih =>
    have hab := linear_coeff_bounded hT hV
    have hs := ih.shift
    have hZ : Through T k (fun n ↦ zeroth (linearA V) (linearB V) (W (n+1))) :=
      (hs.mul_coeff hT hab.1).add hT ((hs.conjugate hT).mul_coeff hT hab.2)
    have hL : Through T k (fun n ↦ ∑ i : Fin 3, dir T (spaceDir i) (dir T (spaceDir i) (W (n+1)))) :=
      Through.sum hT Finset.univ fun i _ ↦ (hs.spaceDir hT i).spaceDir hT i
    have hR' := ((through_source hT hV hR ih).sub hT hZ).sub hT hL
    have hD : Through T k (fun n ↦ dir T timeDir (W (n+1))) :=
      (hR'.scale hT (sourceFactor c)).congr (fun n x t ht ↦
        time_dir_eq hc hT (hW.1 (n+1)).1 (as_free (he n)) x ht)
    have hD' := hD.tail hT (W := fun n ↦ dir T timeDir (W n))
      (dir_sobolev hT timeDir timeDir_norm.le (hW.1 0))
    intro j hj
    cases j with
    | zero => exact hW
    | succ j => exact hD' j (by omega)

private theorem limit_ball {T ρ : ℝ} (hT : 0 < T) (m : ℕ) {W : ℕ → U} {Z : U}
    (hW : ∀ n, IsSlabSobolev T (W n)) (hZ : IsSlabSobolev T Z)
    (hZj : ∀ k η, 0 < η → ∃ N, ∀ n ≥ N, SlabBound T k η (W n-Z))
    (hball : ∀ n t, t ∈ Icc 0 T → hNorm m (W n · t) ≤ ρ) :
    ∀ t ∈ Icc 0 T, hNorm m (Z · t) ≤ ρ := by
  intro t ht
  by_contra! h
  let δ := (hNorm m (Z · t)-ρ)/(2*((m:ℝ)+1))
  have hd : 0 < δ := by dsimp [δ]; positivity
  choose N hN using fun j : ℕ ↦ hZj j (δ^2) (by positivity)
  let n := ∑ j ∈ Finset.range (m+1), N j
  have hv := slab_sub hT (hW n) hZ
  have hV : hNorm m ((W n-Z) · t) ≤ ((m:ℝ)+1)*δ := by
    apply hNorm_le_of_jets hd.le
    intro k hk
    exact (space_of_slab hT hv (m := k) (fun l hl ↦
      hN l n (Finset.single_le_sum (f := N) (fun j _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))))) k le_rfl t ht
  have he : Z = W n-(W n-Z) := by abel
  have hh := sub_at hT (hW n) hv m ht
  rw [← he] at hh
  have hh' := hh.trans (add_le_add (hball n t ht) hV)
  have hd' : ((m:ℝ)+1)*δ = (hNorm m (Z · t)-ρ)/2 := by dsimp [δ]; field_simp
  rw [hd'] at hh'
  linarith

private theorem correction_tendsto (V R : U) {W : ℕ → U} {Z : U} (x : ℝ³) (t : ℝ)
    (hW : Tendsto (fun n ↦ W n x t) atTop (𝓝 (Z x t))) :
    Tendsto (fun n ↦ correctionSource V R (W n) x t) atTop (𝓝 (correctionSource V R Z x t)) := by
  let f (z : ℂ) := -(R x t + -(conj (V x t)*(z*z) + 2*V x t*(conj z*z) + (conj z*z)*z))
  have hc : Continuous f := by
    apply Continuous.neg
    apply continuous_const.add
    apply Continuous.neg
    exact (((continuous_const.mul (continuous_id.mul continuous_id)).add
      (continuous_const.mul (Complex.conjLIE.continuous.mul continuous_id))).add
      ((Complex.conjLIE.continuous.mul continuous_id).mul continuous_id))
  exact (hc.tendsto _).comp hW

end GPFilament.Conclusion

end
