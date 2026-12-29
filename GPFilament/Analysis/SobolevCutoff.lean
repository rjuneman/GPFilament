/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.SobolevBasic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Cutoff approximation and spatial Sobolev embedding -/

@[expose] public section

open MeasureTheory Set Metric Function Filter
open scoped ContDiff Topology

noncomputable section

namespace GPFilament

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

open Sobolev

private def bump : ContDiffBump (0 : ℝ³) :=
  ⟨1, 2, by norm_num, by norm_num⟩

private def dilation (n : ℕ) : ℝ³ →L[ℝ] ℝ³ :=
  ((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ³

private def cutoff (n : ℕ) : ℝ³ → ℂ :=
  Complex.ofRealCLM ∘ (bump : ℝ³ → ℝ) ∘ dilation n

private def weight (keep : Bool) (n : ℕ) : ℝ³ → ℂ :=
  if keep then cutoff n else 1 - cutoff n

private theorem cutoff_smooth (n : ℕ) : ContDiff ℝ ∞ (cutoff n) :=
  Complex.ofRealCLM.contDiff.comp (bump.contDiff.comp (dilation n).contDiff)

private theorem weight_smooth (keep : Bool) (n : ℕ) : ContDiff ℝ ∞ (weight keep n) := by
  cases keep
  · exact contDiff_const.sub (cutoff_smooth n)
  · exact cutoff_smooth n

private theorem cutoff_compact (n : ℕ) : HasCompactSupport (cutoff n) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ³) (2*((n:ℝ)+1)))
  intro x hx
  rw [mem_closedBall_zero_iff]
  apply le_of_not_gt
  intro hn
  have hn₀ : 0 < (n : ℝ)+1 := by positivity
  have hz : bump (dilation n x) = 0 := by
    apply bump.zero_of_le_dist
    rw [dist_zero_right]
    change 2 ≤ ‖((n : ℝ)+1)⁻¹ • x‖
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn₀.le)]
    exact (le_inv_mul_iff₀ hn₀).mpr (by linarith)
  exact hx (show Complex.ofRealCLM (bump (dilation n x)) = 0 by rw [hz, map_zero])

private theorem cutoff_one {n : ℕ} {x : ℝ³} (hx : ‖x‖ < (n:ℝ)+1) : cutoff n x = 1 := by
  have hn : 0 < (n : ℝ)+1 := by positivity
  have hb : bump (dilation n x) = 1 := by
    apply bump.one_of_mem_closedBall
    rw [mem_closedBall_zero_iff]
    change ‖((n : ℝ)+1)⁻¹ • x‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le)]
    exact (inv_mul_le_iff₀ hn).mpr (by simpa using hx.le)
  change Complex.ofRealCLM (bump (dilation n x)) = 1
  rw [hb]
  rfl

private theorem weight_bound (m : ℕ) : ∃ B ≥ 0, ∀ b n k, k ≤ m → ∀ x,
    ‖iteratedFDeriv ℝ k (weight b n) x‖ ≤ B := by
  obtain ⟨A,hA,h⟩ := (bump.hasCompactSupport.comp_left Complex.ofRealCLM.map_zero).exists_bound_iteratedFDeriv
    (Complex.ofRealCLM.contDiff.comp bump.contDiff) m
  have hd (n : ℕ) : ‖dilation n‖ ≤ 1 := by
    have hn : (1:ℝ) ≤ (n:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    rw [dilation, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hn))]
    exact mul_le_of_le_one_left (norm_nonneg _) ((inv_le_one₀ (zero_lt_one.trans_le hn)).mpr hn)
      |>.trans (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := ℝ³))
  have hc (n k : ℕ) (hk : k ≤ m) (x : ℝ³) : ‖iteratedFDeriv ℝ k (cutoff n) x‖ ≤ A := by
    let f : ℝ³ → ℂ := Complex.ofRealCLM ∘ (bump : ℝ³ → ℝ)
    have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp bump.contDiff
    change ‖iteratedFDeriv ℝ k (f ∘ dilation n) x‖ ≤ A
    rw [(dilation n).iteratedFDeriv_comp_right hf x (by simp)]
    have hb := (iteratedFDeriv ℝ k f (dilation n x)).norm_compContinuousLinearMap_le (fun _ ↦ dilation n)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hb
    exact hb.trans ((mul_le_mul (h k hk _) (pow_le_one₀ (norm_nonneg _) (hd n))
      (by positivity) hA).trans_eq (mul_one _))
  refine ⟨1+A, by positivity, fun b n k hk x ↦ ?_⟩
  cases b
  · change ‖iteratedFDeriv ℝ k ((fun _ : ℝ³ ↦ (1:ℂ)) - cutoff n) x‖ ≤ _
    rw [iteratedFDeriv_sub (i := k) contDiff_const ((cutoff_smooth n).of_le (by simp))]
    refine (norm_sub_le _ _).trans (add_le_add ?_ (hc n k hk x))
    cases k with
    | zero => simp
    | succ k => simp [iteratedFDeriv_succ_const]
  · exact (hc n k hk x).trans (by linarith)

private theorem cutoff_product_limit {f : ℝ³ → ℂ} (hf : IsSobolevSmooth f) (b : Bool) (k : ℕ) :
    Tendsto (fun n ↦ ∫ x, ‖iteratedFDeriv ℝ k (weight b n * f) x‖^2) atTop
      (𝓝 (if b then ∫ x, ‖iteratedFDeriv ℝ k f x‖^2 else 0)) := by
  obtain ⟨B,hB,h⟩ := weight_bound k
  let S (x : ℝ³) := ∑ j ∈ Finset.range (k+1), ‖iteratedFDeriv ℝ j f x‖^2
  have hS (x : ℝ³) : 0 ≤ S x := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  let D := (2:ℝ)^k * B
  let u := if b then f else 0
  have hlim (x : ℝ³) : ∀ᶠ n in atTop, iteratedFDeriv ℝ k (weight b n * f) x = iteratedFDeriv ℝ k u x := by
    obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
    filter_upwards [eventually_ge_atTop n] with j hj
    have hx : ‖x‖ < (j:ℝ)+1 := by
      have hh : (n : ℝ) ≤ j := by exact_mod_cast hj
      linarith
    have he : weight b j * f =ᶠ[𝓝 x] u := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
      have hy' : ‖y‖ < (j:ℝ)+1 := hy
      cases b <;> simp [u, weight, cutoff_one hy']
    rw [← iteratedFDerivWithin_univ, ← iteratedFDerivWithin_univ]
    rw [← nhdsWithin_univ] at he
    exact he.iteratedFDerivWithin_eq (he.eq_of_nhdsWithin (mem_univ _)) k
  have hi : Integrable (fun x ↦ D^2 * S x) :=
    (integrable_finsetSum (Finset.range (k+1)) fun j _ ↦ hf.2 j).const_mul _
  have hp (n : ℕ) (x : ℝ³) : ‖iteratedFDeriv ℝ k (weight b n * f) x‖ ≤ D * √(S x) := by
    refine (norm_iteratedFDeriv_mul_le (weight_smooth b n) hf.1 x (by simp)).trans ?_
    calc
      _ ≤ ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * (B * √(S x)) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' : j ≤ k := by simpa using Finset.mem_range.mp hj
        rw [← mul_assoc]
        gcongr
        · exact h b n j hj' x
        · apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
          rw [Real.sq_sqrt (hS x)]
          exact Finset.single_le_sum (f := fun l ↦ ‖iteratedFDeriv ℝ l f x‖^2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (by omega))
      _ = _ := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
        push_cast
        dsimp [D]
        ring
  have hh : Tendsto (fun n ↦ ∫ x, ‖iteratedFDeriv ℝ k (weight b n * f) x‖^2) atTop
      (𝓝 (∫ x, ‖iteratedFDeriv ℝ k u x‖^2)) := by
    refine tendsto_integral_filter_of_dominated_convergence (l := (atTop : Filter ℕ))
      (fun x ↦ D^2 * S x) ?_ ?_ hi ?_
    · exact .of_forall fun n ↦ ((((weight_smooth b n).mul hf.1).continuous_iteratedFDeriv
        (by simp)).norm.pow 2).aestronglyMeasurable
    · exact .of_forall fun n ↦ .of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact (pow_le_pow_left₀ (norm_nonneg _) (hp n x) 2).trans_eq (by rw [mul_pow, Real.sq_sqrt (hS x)])
    · exact .of_forall fun x ↦ tendsto_const_nhds.congr' ((hlim x).mono fun n hn ↦
        (congrArg (fun L ↦ ‖L‖^2) hn).symm)
  cases b <;> simpa [u] using hh

private theorem cutoff_norm_limit {f : ℝ³ → ℂ} (hf : IsSobolevSmooth f) (b : Bool) (m : ℕ) :
    Tendsto (fun n ↦ hNorm m (weight b n * f)) atTop (𝓝 (if b then hNorm m f else 0)) := by
  have hh := Filter.Tendsto.sqrt (tendsto_finsetSum (Finset.range (m+1))
    (fun k _ ↦ cutoff_product_limit hf b k))
  cases b <;> simpa [hNorm] using hh

/-- Smooth compactly supported functions approximate a smooth Sobolev function in each norm. -/
theorem sobolev_dense {f : ℝ³ → ℂ} (hf : IsSobolevSmooth f) (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ g : ℝ³ → ℂ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ hNorm m (f - g) ≤ η := by
  obtain ⟨n,hn⟩ := ((tendsto_order.mp (cutoff_norm_limit hf false m)).2 η hη).exists
  refine ⟨cutoff n * f, (cutoff_smooth n).mul hf.1, (cutoff_compact n).mul_right, ?_⟩
  have he : f - cutoff n * f = weight false n * f := by
    ext x
    change f x - cutoff n x * f x = ((1:ℂ) - cutoff n x) * f x
    ring
  exact he.symm ▸ hn.le

private theorem compact_complex_sup : ∃ C ≥ 0, ∀ {f : ℝ³ → ℂ}, ContDiff ℝ ∞ f →
    HasCompactSupport f → ∀ x, ‖f x‖ ≤ C * hNorm 2 f := by
  obtain ⟨K,hK⟩ := sup_le_energy
  let B := max K 0
  have hB : 0 ≤ B := le_max_right _ _
  refine ⟨4*B, by positivity, ?_⟩
  intro f hf hs x
  have hb (L : ℂ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) :
      |L (f x)| ≤ 2*B*hNorm 2 f := by
    let g := L ∘ f
    have hg : ContDiff ℝ ∞ g := L.contDiff.comp hf
    have hgs : HasCompactSupport g := hs.comp_left L.map_zero
    have hN (k : ℕ) (hk : k ≤ 2) :
        √(∫ y, ‖iteratedFDeriv ℝ k g y‖^2) ≤ hNorm 2 f := by
      have hdom (y : ℝ³) : ‖iteratedFDeriv ℝ k g y‖^2 ≤ ‖iteratedFDeriv ℝ k f y‖^2 := by
        apply pow_le_pow_left₀ (norm_nonneg _)
        change ‖iteratedFDeriv ℝ k (L ∘ f) y‖ ≤ _
        exact (L.norm_iteratedFDeriv_comp_left hf.contDiffAt (by simp)).trans
          (mul_le_of_le_one_left (norm_nonneg _) hL)
      have hsc : HasCompactSupport (fun y ↦ ‖iteratedFDeriv ℝ k f y‖^2) :=
        (hs.iteratedFDeriv k).comp_left (g := fun L : ℝ³ [×k]→L[ℝ] ℂ ↦ ‖L‖^2) (by simp)
      have hi : Integrable (fun y ↦ ‖iteratedFDeriv ℝ k f y‖^2) :=
        (((hf.continuous_iteratedFDeriv (by simp)).norm).pow 2).integrable_of_hasCompactSupport
          hsc
      have he := (square_integral_comparison (hg.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable hi hdom).2
      exact (Real.sqrt_le_sqrt (he.trans (jet_integral_le_hNorm_sq hk f))).trans_eq
        (Real.sqrt_sq (hNorm_nonneg _ _))
    have h₁ := hN 1 (by decide)
    simp_rw [norm_iteratedFDeriv_one] at h₁
    exact (hK hg hgs x).trans (((mul_le_mul_of_nonneg_right (le_max_left K 0) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (add_le_add h₁ (hN 2 le_rfl)) hB)).trans_eq (by ring))
  exact ((Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add
    (hb Complex.reCLM Complex.reCLM_norm.le) (hb Complex.imCLM Complex.imCLM_norm.le))).trans_eq (by ring)

/-- The embedding of the smooth class into bounded functions with the `H²` norm. -/
theorem sobolev_sup : ∃ C : ℝ, ∀ {f : ℝ³ → ℂ}, IsSobolevSmooth f → ∀ x, ‖f x‖ ≤ C * hNorm 2 f := by
  obtain ⟨C,_,h⟩ := compact_complex_sup
  refine ⟨C, fun {f} hf x ↦ ?_⟩
  refine le_of_tendsto_of_tendsto tendsto_const_nhds
    (tendsto_const_nhds.mul (cutoff_norm_limit hf true 2)) ?_
  obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
  filter_upwards [eventually_ge_atTop n] with j hj
  have hx : ‖x‖ < (j:ℝ)+1 := by
    have hh : (n:ℝ) ≤ j := by exact_mod_cast hj
    linarith
  have hc : ContDiff ℝ ∞ (cutoff j * f) := (cutoff_smooth j).mul hf.1
  have hj' := h hc (cutoff_compact j).mul_right x
  change ‖cutoff j x * f x‖ ≤ C * hNorm 2 (cutoff j * f) at hj'
  rw [cutoff_one hx, one_mul] at hj'
  exact hj'

end GPFilament

end
