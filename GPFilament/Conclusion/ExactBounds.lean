/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Conclusion.Construction
public import GPFilament.Analysis.SobolevJets
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import all GPFilament.Conclusion.NonlinearAlgebra
import all GPFilament.Analysis.FreeEnergy

@[expose] public noncomputable section

open Set Filter Function MeasureTheory
open scoped ContDiff Real Topology ComplexConjugate

namespace GPFilament.ExactBounds

open Schrodinger Sobolev Conclusion

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "U" => ℝ³ → ℝ → ℂ

theorem slice_smooth {T t : ℝ} {u : U}
    (hu : ContDiffOn ℝ ∞ (uncurry u) (univ ×ˢ Icc 0 T)) (ht : t ∈ Icc 0 T) :
    ContDiff ℝ ∞ (u · t) :=
  contDiffOn_univ.mp (hu.comp (contDiff_id.prodMk contDiff_const).contDiffOn
    (fun x _ ↦ ⟨mem_univ x,ht⟩))

theorem slice_sobolev {T t : ℝ} {u : U} (hT : 0 < T)
    (hu : IsSlabSobolev T u) (ht : t ∈ Icc 0 T) : IsSobolevSmooth (u · t) :=
  space_slice_smooth hT hu ht

theorem norm_mono {l m : ℕ} (h : l ≤ m) (f : ℝ³ → ℂ) : hNorm l f ≤ hNorm m f := by
  unfold hNorm
  apply Real.sqrt_le_sqrt
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ h)) (fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)

theorem linear_bound_mono {c T A B : ℝ} {a b : U} {m : ℕ} (hT : 0 < T)
    (h : HasLinearBound c T a b m A) (hAB : A ≤ B) :
    HasLinearBound c T a b m B := by
  intro F Φ D hF hΦ h0 he hD t ht
  have hD₀ := (hNorm_nonneg m (F · 0)).trans (hD 0 ⟨le_rfl,hT.le⟩)
  exact (h hF hΦ h0 he hD t ht).trans (mul_le_mul_of_nonneg_right hAB hD₀)

theorem scaled_field_bound {T ε G : ℝ} {N : ℕ} {u : U}
    (hε : 0 < ε) (hu : ContDiffOn ℝ ∞ (uncurry u) (univ ×ˢ Icc 0 T))
    (h : ∀ j ≤ N, ∀ t ∈ Icc 0 T, ∀ x, ‖iteratedFDeriv ℝ j (u · t) x‖ ≤ G/ε^j) :
    ∀ j ≤ N, ∀ t ∈ Icc 0 T, ∀ x,
      ‖iteratedFDeriv ℝ j (fun y ↦ u (ε • y) t) x‖ ≤ G := by
  intro j hj t ht x
  rw [iteratedFDeriv_comp_const_smul ε ((slice_smooth hu ht).of_le (by simp)),norm_smul,
    Real.norm_of_nonneg (pow_nonneg hε.le _)]
  exact (mul_le_mul_of_nonneg_left (h j hj t ht (ε • x)) (by positivity)).trans_eq (by
    rw [mul_comm,div_mul_cancel₀ _ (pow_ne_zero _ hε.ne')])

theorem scaled_correction_bound {d : ℝ} (hd : 0 < d) {f : ℝ³ → ℂ}
    (hf : ContDiff ℝ ∞ f) (j : ℕ) (x : ℝ³) :
    ‖iteratedFDeriv ℝ j (fun y ↦ f (d • y)) x‖ = d^j*‖iteratedFDeriv ℝ j f (d • x)‖ := by
  rw [iteratedFDeriv_comp_const_smul d (hf.of_le (by simp)),norm_smul,
    Real.norm_of_nonneg (pow_nonneg hd.le _)]

private theorem product_bound {m j : ℕ} (hj : j ≤ m) {K : ℝ} (hK : 0 ≤ K)
    {f g : ℝ³ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : ℝ³)
    (hfB : ∀ i ≤ m, ‖iteratedFDeriv ℝ i f x‖ ≤ K)
    (hgB : ∀ i ≤ m, ‖iteratedFDeriv ℝ i g x‖ ≤ K) :
    ‖iteratedFDeriv ℝ j (f*g) x‖ ≤ (2:ℝ)^m*K^2 := by
  have H := norm_iteratedFDeriv_mul_le hf hg x (by simp : (j:ℕ∞ω) ≤ ∞)
  refine H.trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i:ℝ)*K^2 := by
      apply Finset.sum_le_sum
      intro i hi
      rw [pow_two,← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hfB i (by
        have := Finset.mem_range.mp hi
        omega)) (Nat.cast_nonneg _)) (hgB (j-i) (by omega)) (norm_nonneg _) (by positivity)
    _ = (2:ℝ)^j*K^2 := by
      rw [← Finset.sum_mul]
      congr 1
      exact_mod_cast Nat.sum_range_choose j
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (sq_nonneg _)

theorem coefficient_bounds (m : ℕ) :
    ∃ D ≥ 1, ∀ {T K : ℝ} {V : U}, 0 < T → IsSlabBounded T V → 1 ≤ K →
      (∀ j ≤ m, ∀ t ∈ Icc 0 T, ∀ x, ‖iteratedFDeriv ℝ j (V · t) x‖ ≤ K) →
      IsSlabBounded T (fun x t ↦ 1 - 2*‖V x t‖^2) ∧ IsSlabBounded T (fun x t ↦ -V x t^2) ∧
      ∀ j ≤ m, ∀ t ∈ Icc 0 T, ∀ x,
        ‖iteratedFDeriv ℝ j (fun y ↦ (1:ℂ) - 2*‖V y t‖^2) x‖ ≤ D*K^2 ∧
        ‖iteratedFDeriv ℝ j (fun y ↦ -V y t^2) x‖ ≤ D*K^2 := by
  let D := 1 + 2*(2:ℝ)^m
  refine ⟨D,by dsimp [D]; exact le_add_of_nonneg_right (by positivity),?_⟩
  intro T K V hT hV hK h
  have hL := linear_coeff_bounded hT hV
  rw [linearA_eq,linearB_eq] at hL
  refine ⟨hL.1,hL.2,?_⟩
  intro j hj t ht x
  let f := (V · t)
  let g (x : ℝ³) := conj (f x)
  have hf : ContDiff ℝ ∞ f := slice_smooth hV.1 ht
  have hg : ContDiff ℝ ∞ g := Complex.conjLIE.toContinuousLinearEquiv.contDiff.comp hf
  have hgB (i : ℕ) (hi : i ≤ m) : ‖iteratedFDeriv ℝ i g x‖ ≤ K := by
    have H := Complex.conjLIE.norm_iteratedFDeriv_comp_left f x i
    exact H.trans_le (h i hi t ht x)
  have hP := product_bound hj (zero_le_one.trans hK) hf hg x (fun i hi ↦ h i hi t ht x) hgB
  have hQ := product_bound hj (zero_le_one.trans hK) hf hf x
    (fun i hi ↦ h i hi t ht x) (fun i hi ↦ h i hi t ht x)
  have hd : (fun y ↦ (1:ℂ) - 2*‖V y t‖^2) =
      (fun _ ↦ 1) - (2:ℝ) • (f*g) := by
    funext y
    change 1 - 2*(↑‖f y‖:ℂ)^2 = 1 - (2:ℝ) • (f y * conj (f y))
    rw [Complex.mul_conj',Complex.real_smul]
    norm_num
  have hc : ‖iteratedFDeriv ℝ j (fun _ : ℝ³ ↦ (1:ℂ)) x‖ ≤ 1 := by
    cases j with
    | zero => simp [norm_iteratedFDeriv_zero]
    | succ j => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]
  have hfg : ContDiff ℝ ∞ (f*g) := hf.mul hg
  have hs : iteratedFDeriv ℝ j ((2:ℝ) • (f*g)) x = (2:ℝ) • iteratedFDeriv ℝ j (f*g) x := by
    simpa only [iteratedFDerivWithin_univ] using
      (iteratedFDerivWithin_const_smul_apply (a := (2:ℝ))
        ((hfg.contDiffAt (x := x)).contDiffWithinAt.of_le (by simp : (j:ℕ∞ω) ≤ ∞))
        uniqueDiffOn_univ (mem_univ x))
  constructor
  · have hJ : ContDiffAt ℝ j ((2:ℝ) • (f*g)) x :=
      ((hfg.const_smul (2:ℝ)).contDiffAt.of_le (by simp))
    rw [hd,iteratedFDeriv_sub_apply (i := j) contDiffAt_const hJ,hs]
    change ‖iteratedFDeriv ℝ j (fun _ : ℝ³ ↦ (1:ℂ)) x -
      (2:ℝ) • iteratedFDeriv ℝ j (f*g) x‖ ≤ _
    have hK' : 1 ≤ K^2 := by nlinarith
    calc
      _ ≤ 1 + 2*((2:ℝ)^m*K^2) := (norm_sub_le _ _).trans
        (add_le_add hc (by
          rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
          exact mul_le_mul_of_nonneg_left hP (by norm_num)))
      _ ≤ _ := by dsimp [D]; nlinarith
  · change ‖iteratedFDeriv ℝ j (fun y ↦ -(f y)^2) x‖ ≤ _
    rw [show (fun y ↦ -(f y)^2) = -(f*f) by funext y; simp [pow_two],
      iteratedFDeriv_neg_apply,norm_neg]
    refine hQ.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    dsimp [D]
    nlinarith [show 0 ≤ (2:ℝ)^m by positivity]

theorem small_log (B : ℝ) (P : ℕ) : ∀ᶠ ε in 𝓝[>] (0:ℝ), B*|Real.log ε|^P ≤ ε⁻¹ := by
  have h := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (P:ℝ) (s := -1) (by norm_num)).bound
    (show 0 < (1+|B|)⁻¹ by positivity)
  filter_upwards [h,eventually_mem_nhdsWithin (s := Ioi (0:ℝ))] with ε hε hpos
  have hp : 0 < ε := hpos
  rw [Real.rpow_natCast,Real.rpow_neg_one,Real.norm_of_nonneg (by positivity : 0 ≤ |Real.log ε|^P),
    Real.norm_of_nonneg (by positivity : 0 ≤ ε⁻¹)] at hε
  calc
    _ ≤ |B| * ((1+|B|)⁻¹ * ε⁻¹) :=
      mul_le_mul (le_abs_self _) hε (by positivity) (abs_nonneg _)
    _ = (|B|/(1+|B|))*ε⁻¹ := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr (by linarith))

end GPFilament.ExactBounds
