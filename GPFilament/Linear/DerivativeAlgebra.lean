/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.DerivativeData
public import GPFilament.Linear.RegionalBasis

/-! # Contractions of the coefficient tensors with spatial derivatives -/

@[expose] public noncomputable section

open InnerProductSpace
open scoped InnerProductSpace

namespace GPFilament.Derivative

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e" => fun i : Fin 3 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ³)

abbrev dual (P : ℝ³ →L[ℝ] ℝ) : ℝ³ := (toDual ℝ ℝ³).symm P

theorem dual_inner (P : ℝ³ →L[ℝ] ℝ) (u : ℝ³) : ⟪dual P,u⟫_ℝ = P u :=
  toDual_symm_apply

theorem dual_component (P : ℝ³ →L[ℝ] ℝ) (i : Fin 3) : dual P i = P (e i) := by
  rw [← dual_inner,EuclideanSpace.inner_single_right]
  simp

theorem dual_expand (P : ℝ³ →L[ℝ] ℝ) : ∑ i, P (e i) • e i = dual P := by
  have h := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (dual P)
  simpa only [EuclideanSpace.basisFun_repr,dual_component,EuclideanSpace.basisFun_apply] using h

theorem dual_norm (P : ℝ³ →L[ℝ] ℝ) : ‖dual P‖ = ‖P‖ := (toDual ℝ ℝ³).symm.norm_map _

theorem dual_norm_sq (P : ℝ³ →L[ℝ] ℝ) : ‖dual P‖^2 = ∑ i, (P (e i))^2 := by
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
  simp only [RCLike.inner_apply,conj_trivial,dual_component,pow_two]

theorem dual_pair (P Q : ℝ³ →L[ℝ] ℝ) : (∑ i, P (e i)*Q (e i)) = P (dual Q) := by
  rw [← dual_expand Q,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,mul_comm]

theorem strain_contract (D : ℝ³ →L[ℝ] ℝ³) (P Q : ℝ³ →L[ℝ] ℝ) :
    ∑ i, ∑ j, D (e i) j * P (e i) * Q (e j) = ⟪D (dual P),dual Q⟫_ℝ := by
  rw [real_inner_comm,dual_inner,← dual_expand P,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul,smul_eq_mul]
  have he (j : Fin 3) : D (e i) j = ((innerSL ℝ (D (e i))) (e j)) := by
    rw [innerSL_apply_apply,EuclideanSpace.inner_single_right]
    simp
  calc
    _ = P (e i) * ∑ j, (innerSL ℝ (D (e i))) (e j) * Q (e j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [he]; ring
    _ = _ := by rw [dual_pair,innerSL_apply_apply,real_inner_comm,dual_inner]

def strainEnergy (D : ℝ³ →L[ℝ] ℝ³) (A : ℝ³ →L[ℝ] ℂ) : ℝ :=
  ∑ i, ∑ j, D (e i) j * ⟪A (e i),A (e j)⟫_ℝ

theorem strainEnergy_eq (D : ℝ³ →L[ℝ] ℝ³) (A : ℝ³ →L[ℝ] ℂ) :
    strainEnergy D A = ⟪D (dual (Complex.reCLM.comp A)),dual (Complex.reCLM.comp A)⟫_ℝ +
      ⟪D (dual (Complex.imCLM.comp A)),dual (Complex.imCLM.comp A)⟫_ℝ := by
  rw [← strain_contract,← strain_contract,← Finset.sum_add_distrib]
  unfold strainEnergy
  congr 1
  ext i
  rw [← Finset.sum_add_distrib]
  congr 1
  ext j
  simp only [ContinuousLinearMap.comp_apply,Complex.reCLM_apply,Complex.imCLM_apply,
    Moving.real_inner_complex]
  ring

theorem strainEnergy_bound (D : ℝ³ →L[ℝ] ℝ³) (A : ℝ³ →L[ℝ] ℂ) (v : ℝ³) {K δ : ℝ}
    (h : ∀ u, |⟪D u,u⟫_ℝ| ≤ K*⟪u,v⟫_ℝ^2+δ*‖u‖^2) :
    |strainEnergy D A| ≤ K*‖A v‖^2+δ*(∑ i, ‖A (e i)‖^2) := by
  rw [strainEnergy_eq]
  refine (abs_add_le _ _).trans ((add_le_add (h _) (h _)).trans_eq ?_)
  simp only [dual_inner,dual_norm_sq,ContinuousLinearMap.comp_apply,Complex.reCLM_apply,
    Complex.imCLM_apply,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,mul_add,Finset.sum_add_distrib]
  ring_nf

theorem strainEnergy_global (D : ℝ³ →L[ℝ] ℝ³) (A : ℝ³ →L[ℝ] ℂ) {K : ℝ}
    (h : ∀ u, |⟪D u,u⟫_ℝ| ≤ K*‖u‖^2) :
    |strainEnergy D A| ≤ K*(∑ i, ‖A (e i)‖^2) := by
  have h' := strainEnergy_bound D A 0 (K := 0) (δ := K) (by simpa using h)
  simpa using h'

theorem abs_linear_sum (P : ℝ³ →L[ℝ] ℝ) (A : ℝ³ →L[ℝ] ℂ) (z : ℂ) :
    |∑ i, P (e i)*⟪z,A (e i)⟫_ℝ| ≤ ‖P‖*‖A‖*‖z‖ := by
  change |∑ i, P (e i)*((innerSL ℝ z).comp A) (e i)| ≤ _
  rw [dual_pair,← Real.norm_eq_abs]
  have h : ‖dual ((innerSL ℝ z).comp A)‖ ≤ ‖z‖*‖A‖ := by
    rw [dual_norm,← innerSL_apply_norm (𝕜 := ℝ) z]
    exact ContinuousLinearMap.opNorm_comp_le _ _
  exact (P.le_opNorm _).trans ((mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (by ring))

theorem sum_jet_le (A : ℝ³ →L[ℝ] ℂ) : (∑ i, ‖A (e i)‖^2) ≤ 3*‖A‖^2 := by
  have h (i : Fin 3) : ‖A (e i)‖ ≤ ‖A‖ := by
    have he : ‖e i‖ = 1 := by
      simpa only [EuclideanSpace.basisFun_apply] using (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one i
    simpa only [he,mul_one] using A.le_opNorm (e i)
  exact (Finset.sum_le_sum (fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (h i) 2)).trans_eq (by simp)

end GPFilament.Derivative

end
