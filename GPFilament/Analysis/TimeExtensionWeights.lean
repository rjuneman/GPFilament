/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.TimeExtensionDefs
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.MonotoneConvergence

open Set Filter Finset Polynomial
open scoped Topology BigOperators

noncomputable section

namespace GPFilament.Prelim

private def extensionFactor (j l : ℕ) : ℝ := (1+2^l)/(2^l-2^j)

private def extensionFinite (L j : ℕ) : ℝ :=
  if j < L then ∏ l ∈ (range L).erase j, extensionFactor j l else 0

private def extensionLow (j : ℕ) : ℝ := ∏ l ∈ range j, (4:ℝ)*2^l/2^j

private def extensionHigh (j n : ℕ) : ℝ := ∏ l ∈ range n, extensionFactor j (j+1+l)

private theorem extensionFinite_split {j L : ℕ} (hj : j < L) :
    extensionFinite L j = (∏ l ∈ range j, extensionFactor j l) * extensionHigh j (L-(j+1)) := by
  let f (l : ℕ) := if l = j then (1:ℝ) else extensionFactor j l
  have he : extensionFinite L j = ∏ l ∈ range L, f l := by
    rw [extensionFinite, ite_eq_left hj, ← Finset.prod_erase_mul _ _ (mem_range.mpr hj)]
    simp only [f, ite_eq_left rfl, mul_one]
    exact Finset.prod_congr rfl fun l hl => (ite_eq_right (mem_erase.mp hl).1).symm
  rw [he, show L = (j+1)+(L-(j+1)) by omega, Finset.prod_range_add, Finset.prod_range_succ]
  simp only [f, ite_eq_left rfl, mul_one, extensionHigh]
  congr 1
  · exact Finset.prod_congr rfl (fun l hl => ite_eq_right (ne_of_lt (mem_range.mp hl)))
  · apply Finset.prod_congr (by congr 1; omega)
    intro l _
    exact ite_eq_right (by omega)

private theorem extensionHigh_factor (j l : ℕ) :
    1 ≤ extensionFactor j (j+1+l) ∧ extensionFactor j (j+1+l) ≤ 1 + 4*(1/2:ℝ)^(l+1) := by
  let x : ℝ := (2:ℝ)^j
  let y : ℝ := (2:ℝ)^(l+1)
  have hx : 1 ≤ x := one_le_pow₀ (by norm_num)
  have hy : 2 ≤ y := by dsimp [y]; rw [pow_succ']; exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))
  have hd : 0 < x*y-x := by nlinarith
  have he : extensionFactor j (j+1+l) = (1+x*y)/(x*y-x) := by
    unfold extensionFactor
    rw [show j+1+l = j+(l+1) by omega,pow_add]
  have hy' : (1/2:ℝ)^(l+1) = y⁻¹ := by rw [one_div, inv_pow]
  rw [he,hy']
  refine ⟨(le_div_iff₀ hd).2 (by linarith), (div_le_iff₀ hd).2 ?_⟩
  have hyp : 0 < y := by linarith
  field_simp [hyp.ne']
  nlinarith [mul_nonneg (show 0 ≤ x-1 by linarith) hyp.le,
    mul_nonneg (show 0 ≤ x by linarith) (show 0 ≤ y-2 by linarith)]

private theorem extensionHigh_mono (j : ℕ) : Monotone (extensionHigh j) := by
  apply monotone_nat_of_le_succ
  intro n
  unfold extensionHigh
  rw [prod_range_succ]
  exact le_mul_of_one_le_right
    (Finset.prod_nonneg (fun l _ => zero_le_one.trans (extensionHigh_factor j l).1))
    (extensionHigh_factor j n).1

private theorem extensionHigh_bound (j n : ℕ) : extensionHigh j n ≤ Real.exp 4 := by
  unfold extensionHigh
  calc
    _ ≤ ∏ l ∈ range n, Real.exp (4*(1/2:ℝ)^(l+1)) := Finset.prod_le_prod₀
      (fun l _ => zero_le_one.trans (extensionHigh_factor j l).1)
      (fun l _ => (extensionHigh_factor j l).2.trans (by linarith [Real.add_one_le_exp (4*(1/2:ℝ)^(l+1))]))
    _ ≤ _ := by
      rw [← Real.exp_sum]
      apply Real.exp_le_exp.mpr
      rw [← Finset.mul_sum]
      have hsum (d : ℕ) : ∑ l ∈ range d, (1/2:ℝ)^(l+1) = 1-(1/2:ℝ)^d := by
        induction d with
        | zero => simp
        | succ d ih =>
          rw [sum_range_succ, ih, pow_succ (1/2:ℝ) d]
          ring
      rw [hsum]

      linarith [pow_nonneg (show 0 ≤ (1/2:ℝ) by norm_num) n]

private theorem extensionLow_bound (j : ℕ) :
    |∏ l ∈ range j, extensionFactor j l| ≤ extensionLow j := by
  rw [Finset.abs_prod]
  apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
  intro l hl
  have hlj := mem_range.mp hl
  have h₂ : (2:ℝ) * 2^l ≤ 2^j := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) hlj
  have h₁ : 1 ≤ (2:ℝ)^l := one_le_pow₀ (by norm_num)
  have hden : 0 < (2:ℝ)^j-2^l := by linarith
  unfold extensionFactor
  rw [abs_div, abs_of_nonneg (by positivity), abs_of_neg (by linarith)]
  change (1+2^l) / (-(2^l-2^j)) ≤ _
  apply (div_le_div_iff₀ (by linarith) (by positivity)).2
  nlinarith [mul_nonneg (show 0 ≤ (2:ℝ)^l-1 by linarith)
    (show 0 ≤ (2:ℝ)^j by positivity), mul_nonneg (show 0 ≤ (2:ℝ)^j-2*2^l by linarith)
    (show 0 ≤ (2:ℝ)^l by positivity)]

private theorem extensionLow_succ (j : ℕ) :
    extensionLow (j+1) = extensionLow j * (2*(1/2:ℝ)^j) := by
  unfold extensionLow
  rw [Finset.prod_range_succ']
  have he (l : ℕ) : (4:ℝ)*2^(l+1)/2^(j+1) = 4*2^l/2^j := by
    rw [pow_succ,pow_succ (2:ℝ) j]
    ring
  simp_rw [he]
  congr 1
  rw [pow_zero,pow_succ (2:ℝ) j,one_div,inv_pow]
  ring

private theorem extensionMajorant_summable (k : ℕ) :
    Summable fun j => (Real.exp 4 * extensionLow j) * ((2:ℝ)^j)^k := by
  apply summable_of_ratio_norm_eventually_le (r := (1/2:ℝ)) (by norm_num)
  filter_upwards [eventually_ge_atTop (k+2)] with j hj
  have hL (i : ℕ) : 0 ≤ extensionLow i := Finset.prod_nonneg (fun _ _ => by positivity)
  rw [Real.norm_of_nonneg (by positivity [hL (j+1)]), Real.norm_of_nonneg (by positivity [hL j]),
    extensionLow_succ, pow_succ (2:ℝ) j, mul_pow]

  calc
    _ = (2 * (1/2:ℝ)^j * 2^k) * (Real.exp 4 * extensionLow j * ((2:ℝ)^j)^k) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity [hL j])
      have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1) hj
      calc
        _ ≤ 2*(1/2:ℝ)^(k+2)*2^k := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num)) (by positivity)
        _ = _ := by rw [pow_add,div_pow,one_pow]; field_simp

private theorem extensionFinite_bound (L j : ℕ) :
    |extensionFinite L j| ≤ Real.exp 4 * extensionLow j := by
  by_cases hj : j < L
  · have hh : 0 ≤ extensionHigh j (L-(j+1)) :=
      Finset.prod_nonneg (fun l _ => zero_le_one.trans (extensionHigh_factor j l).1)
    rw [extensionFinite_split hj,abs_mul,abs_of_nonneg hh,mul_comm (Real.exp 4)]
    exact mul_le_mul (extensionLow_bound j) (extensionHigh_bound ..) hh
      (Finset.prod_nonneg (fun _ _ => by positivity))
  · simp only [extensionFinite,ite_eq_right hj,abs_zero]
    exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg (fun _ _ => by positivity))

private def extensionLimit (j : ℕ) : ℝ :=
  (∏ l ∈ range j, extensionFactor j l) * ⨆ n, extensionHigh j n

private theorem extensionFinite_tendsto (j : ℕ) :
    Tendsto (fun L => extensionFinite L j) atTop (𝓝 (extensionLimit j)) := by
  have H := tendsto_atTop_ciSup (extensionHigh_mono j)
    (show BddAbove (Set.range (extensionHigh j)) from ⟨Real.exp 4, fun _ ⟨n,hn⟩ => hn ▸ extensionHigh_bound j n⟩)
  apply (tendsto_const_nhds.mul (H.comp (tendsto_sub_atTop_nat (j+1)))).congr'
  filter_upwards [eventually_gt_atTop j] with L hL using (extensionFinite_split hL).symm

private theorem extensionFinite_moment {L k : ℕ} (hk : k < L) :
    ∑ j ∈ range L, extensionFinite L j * ((-(2:ℝ)^j))^k = 1 := by
  let v (i : ℕ) := -(2:ℝ)^i
  have hv : Function.Injective v := fun i j h => (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective
    (neg_injective h)
  have he := Lagrange.eq_interpolate (s := range L) (v := v) (f := X^k) hv.injOn
    (by simpa [degree_X_pow] using hk)
  have H := congrArg (eval (1:ℝ)) he
  rw [eval_pow,eval_X,one_pow,Lagrange.interpolate_apply,show eval 1 (∑ i ∈ range L, C (eval (v i) (X^k)) * Lagrange.basis (range L) v i) = _ from map_sum (evalRingHom 1) _ _] at H
  rw [H]
  apply Finset.sum_congr rfl
  intro j hj
  change extensionFinite L j * (-(2:ℝ)^j)^k = eval 1 (C (eval (v j) (X^k)) * Lagrange.basis (range L) v j)
  rw [extensionFinite,ite_eq_left (mem_range.mp hj),eval_mul,eval_C,eval_pow,eval_X,mul_comm]
  congr 1
  unfold Lagrange.basis
  rw [eval_prod]
  apply Finset.prod_congr rfl
  intro l _
  simp [extensionFactor,Lagrange.basisDivisor,v,div_eq_mul_inv,mul_comm,sub_eq_add_neg,add_comm]

public theorem exists_isExtensionWeight : ∃ a, IsExtensionWeight a := by
  refine ⟨extensionLimit,⟨?_,?_⟩⟩
  · intro k
    apply (extensionMajorant_summable k).of_nonneg_of_le (fun _ => by positivity)
    intro j
    have hh := le_of_tendsto ((extensionFinite_tendsto j).abs)
      (Filter.Eventually.of_forall (fun L => extensionFinite_bound L j))
    exact mul_le_mul_of_nonneg_right hh (by positivity)
  · intro k
    have H := tendsto_tsum_of_dominated_convergence (extensionMajorant_summable k)
      (fun j => (extensionFinite_tendsto j).mul (tendsto_const_nhds (x := (-(2:ℝ)^j)^k)))
      (Filter.Eventually.of_forall (fun L j => by
        rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_neg,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^j)]
        exact mul_le_mul_of_nonneg_right (extensionFinite_bound L j) (by positivity)))
    apply tendsto_nhds_unique H
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop k] with L hL
    rw [tsum_eq_sum (s := range L) (fun j hj => by simp [extensionFinite,show ¬j < L from fun h => hj (mem_range.mpr h)])]
    exact (extensionFinite_moment hL).symm

end GPFilament.Prelim
