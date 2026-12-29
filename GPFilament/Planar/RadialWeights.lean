/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.RadialDerivatives
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Geometry.Euclidean.Sphere.Basic

/-! # Conversion of radial derivative bounds to Cartesian bounds -/

@[expose] public section

open Set Metric Function
open scoped ContDiff

set_option autoImplicit false

noncomputable section

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem norm_iteratedFDeriv_comp_linear_le
    {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G] {U : Set F} (hU : IsOpen U)
    {g : F → G} {j : ℕ} (hg : ContDiffOn ℝ j g U) (L : E →L[ℝ] F) {x : E} (hx : L x ∈ U) :
    ‖iteratedFDeriv ℝ j (g ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ j g (L x)‖ * ‖L‖ ^ j := by
  have hp := hU.preimage L.continuous
  rw [← iteratedFDerivWithin_of_isOpen j hp (show x ∈ L ⁻¹' U from hx),
    L.iteratedFDerivWithin_comp_right hg hU.uniqueDiffOn hp.uniqueDiffOn hx le_rfl,
    iteratedFDerivWithin_of_isOpen j hU hx]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (iteratedFDeriv ℝ j g (L x)).norm_compContinuousLinearMap_le (fun _ => L)

private theorem exists_norm_jet_bound (n : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ j ≤ n, ∀ x : ℝ², ‖x‖ = 1 →
      ‖iteratedFDeriv ℝ j (fun y : ℝ² => ‖y‖) x‖ ≤ B := by
  have hc : ContDiffOn ℝ ∞ (fun y : ℝ² => ‖y‖) {0}ᶜ := fun x hx =>
    (contDiffAt_norm ℝ (mem_compl_singleton_iff.mp hx)).contDiffWithinAt
  have ho : IsOpen ({0}ᶜ : Set ℝ²) := isClosed_singleton.isOpen_compl
  have hs : sphere (0 : ℝ²) 1 ⊆ {0}ᶜ := fun x hx => by
    rw [mem_sphere_zero_iff_norm] at hx
    exact mem_compl_singleton_iff.mpr (norm_pos_iff.mp (show 0 < ‖x‖ by rw [hx]; exact one_pos))
  have h (j : Fin (n + 1)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ², ‖x‖ = 1 →
      ‖iteratedFDeriv ℝ (j : ℕ) (fun y : ℝ² => ‖y‖) x‖ ≤ C := by
    have hg : ContinuousOn (iteratedFDeriv ℝ (j : ℕ) (fun y : ℝ² => ‖y‖)) {0}ᶜ := by
      intro x hx
      exact ((hc.contDiffAt (ho.mem_nhds hx)).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
    obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℝ²) 1).exists_bound_of_continuousOn (hg.mono hs)
    exact ⟨max C 0, le_max_right .., fun x hx =>
      (hC x (mem_sphere_zero_iff_norm.mpr hx)).trans (le_max_left ..)⟩
  choose C hC h using h
  refine ⟨max 1 (∑ i, C i), le_max_left .., fun j hj x hx => ?_⟩
  let i : Fin (n + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  exact (h i x hx).trans ((Finset.single_le_sum (fun i _ => hC i) (Finset.mem_univ i)).trans (le_max_right ..))

/-- Cartesian derivatives of a radial function inherit the gains of its radial derivatives. -/
theorem exists_radial_to_cartesian_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {g : ℝ → ℝ} {A a : ℝ}, ContDiffOn ℝ ∞ g (Ioi 0) →
      HasRadialOrder n A a g → ∀ x : ℝ², 1 ≤ ‖x‖ →
        ‖iteratedFDeriv ℝ n (fun y => g ‖y‖) x‖ ≤ C * A * ‖x‖ ^ (a - n) := by
  obtain ⟨B, hB, hjet⟩ := exists_norm_jet_bound n
  refine ⟨n.factorial * B ^ n, by positivity, fun {g A a} hg hbound x hx => ?_⟩
  let r := ‖x‖
  have hr : 0 < r := zero_lt_one.trans_le hx
  let S : ℝ² →L[ℝ] ℝ² := r⁻¹ • ContinuousLinearMap.id ℝ ℝ²
  let T : ℝ →L[ℝ] ℝ := r • ContinuousLinearMap.id ℝ ℝ
  let f := (fun y : ℝ² => ‖y‖) ∘ S
  let v := g ∘ T
  have hS y : S y = r⁻¹ • y := rfl
  have hT t : T t = r * t := by simp [T, smul_eq_mul]
  have hSx : ‖S x‖ = 1 := by rw [hS, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
  have hgf : v ∘ f = fun y => g ‖y‖ := by
    funext y
    change g (T ‖S y‖) = _
    rw [hT, hS, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  have hS' : ‖S‖ ≤ r⁻¹ := by
    unfold S
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hr.le) ContinuousLinearMap.norm_id_le
  have hT' : ‖T‖ ≤ r := by
    unfold T
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le ContinuousLinearMap.norm_id_le
  let U : Set ℝ² := S ⁻¹' {0}ᶜ
  let V : Set ℝ := T ⁻¹' Ioi 0
  have hU₀ : IsOpen ({0}ᶜ : Set ℝ²) := isClosed_singleton.isOpen_compl
  have hU : IsOpen U := hU₀.preimage S.continuous
  have hV : IsOpen V := isOpen_Ioi.preimage T.continuous
  have hs : S x ∈ ({0}ᶜ : Set ℝ²) :=
    mem_compl_singleton_iff.mpr (norm_pos_iff.mp (show 0 < ‖S x‖ by rw [hSx]; exact one_pos))
  have hmap : MapsTo f U V := by
    intro y hy
    change 0 < T ‖S y‖
    rw [hT]
    exact mul_pos hr (norm_pos_iff.mpr (mem_compl_singleton_iff.mp hy))
  have hnorm : ContDiffOn ℝ ∞ (fun y : ℝ² => ‖y‖) {0}ᶜ := fun y hy =>
    (contDiffAt_norm ℝ (mem_compl_singleton_iff.mp hy)).contDiffWithinAt
  have hfc := hnorm.comp_continuousLinearMap S
  have hvc := hg.comp_continuousLinearMap T
  have hxU : x ∈ U := hs
  have hTfx : T (f x) = r := by change T ‖S x‖ = _; rw [hSx, hT, mul_one]
  have houter j (hj : j ≤ n) : ‖iteratedFDerivWithin ℝ j v V (f x)‖ ≤ A * r ^ a := by
    have hh := norm_iteratedFDeriv_comp_linear_le isOpen_Ioi (hg.of_le (by simp : (j : ℕ∞ω) ≤ ∞)) T
      (show T (f x) ∈ Ioi 0 by rw [hTfx]; exact hr)
    rw [iteratedFDerivWithin_of_isOpen _ hV (hmap hxU)]
    rw [hTfx] at hh
    simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at hh ⊢
    refine hh.trans ((mul_le_mul (hbound j hj r hx) (pow_le_pow_left₀ (norm_nonneg _) hT' j)
      (pow_nonneg (norm_nonneg _) _) ((abs_nonneg _).trans (hbound j hj r hx))).trans_eq ?_)
    rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hr, sub_add_cancel]
  have hinner j (hj : 1 ≤ j) (hjn : j ≤ n) : ‖iteratedFDerivWithin ℝ j f U x‖ ≤ (B / r) ^ j := by
    rw [iteratedFDerivWithin_of_isOpen _ hU hxU]
    refine (norm_iteratedFDeriv_comp_linear_le hU₀ (hnorm.of_le (by simp : (j : ℕ∞ω) ≤ ∞)) S hs).trans ?_
    have hBp : B ≤ B ^ j := by simpa only [pow_one] using (pow_le_pow_right₀ hB hj)
    exact (mul_le_mul ((hjet j hjn _ hSx).trans hBp) (pow_le_pow_left₀ (norm_nonneg _) hS' j)
      (pow_nonneg (norm_nonneg _) _) (by positivity)).trans_eq (by rw [div_eq_mul_inv, mul_pow])
  have hh := norm_iteratedFDerivWithin_comp_le hvc hfc (by simp : (n : ℕ∞ω) ≤ ∞)
    hV.uniqueDiffOn hU.uniqueDiffOn hmap hxU houter hinner
  rw [iteratedFDerivWithin_of_isOpen _ hU hxU, hgf] at hh
  refine hh.trans_eq ?_
  calc
    _ = n.factorial * B ^ n * A * (r ^ a * r ^ (-(n : ℝ))) := by
      rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast r n, ← Real.rpow_neg hr.le]
      ring
    _ = _ := by rw [← Real.rpow_add hr, sub_eq_add_neg]

end GPFilament
