/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Conclusion.Volterra
import all GPFilament.Conclusion.Volterra
import all GPFilament.Conclusion.NonlinearBounds
import all GPFilament.Conclusion.NonlinearAlgebra
import all GPFilament.Conclusion.HigherCommutation
import all GPFilament.Analysis.Evolution
import all GPFilament.Analysis.FreeEnergy
import all GPFilament.Analysis.SchrodingerPicard
import all GPFilament.Analysis.SchrodingerCauchy

/-! # The smooth nonlinear iterates and convergence of their spatial jets -/

@[expose] public section

open MeasureTheory Set Function Filter
open scoped ContDiff Topology

noncomputable section

namespace GPFilament.Conclusion

open Sobolev Schrodinger

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "U" => ℝ³ → ℝ → ℂ

private def correctionSource (V R W : U) : U := -(R + remainder V W)

private theorem correction_sobolev {T : ℝ} (hT : 0 < T) {V R W : U}
    (hV : IsSlabBounded T V) (hR : IsSlabSobolev T R) (hW : IsSlabSobolev T W) :
    IsSlabSobolev T (correctionSource V R W) :=
  slab_neg hT (slab_add hT hR (remainder_sobolev hT hV hW))

private theorem correction_bound {T : ℝ} (hT : 0 < T) {V R W : U}
    (hV : IsSlabBounded T V) (hR : IsSlabSobolev T R) (hW : IsSlabSobolev T W) (m : ℕ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    hNorm m (correctionSource V R W · t) ≤ hNorm m (R · t) + hNorm m (remainder V W · t) := by
  change hNorm m (-((R+remainder V W) · t)) ≤ _
  rw [hNorm_neg]
  exact add_at hT hR (remainder_sobolev hT hV hW) m ht

private theorem correction_diff_norm (V R W Z : U) (m : ℕ) (t : ℝ) :
    hNorm m ((correctionSource V R W - correctionSource V R Z) · t) =
      hNorm m ((remainder V W-remainder V Z) · t) := by
  have he : correctionSource V R W - correctionSource V R Z = -(remainder V W-remainder V Z) := by
    unfold correctionSource
    abel
  rw [he]
  exact hNorm_neg m _

private theorem nonlinear_iterates {c T : ℝ} (hc : 0 < c) (hT : 0 < T)
    {V R : U} (hV : IsSlabBounded T V) (hR : IsSlabSobolev T R) :
    ∃ W : ℕ → U, W 0 = 0 ∧ (∀ n, IsSlabSobolev T (W n)) ∧ (∀ n x, W n x 0 = 0) ∧
      ∀ n, IsSchrodingerSolution c T (linearA V) (linearB V) (correctionSource V R (W n)) (W (n+1)) := by
  let S := {W : U // IsSlabSobolev T W}
  have hab := linear_coeff_bounded hT hV
  have hzero : IsSobolevSmooth (0 : ℝ³ → ℂ) := ⟨contDiff_const,by intro k; simp⟩
  have hstep (W : S) : ∃ U' : S, (∀ x, U'.1 x 0 = 0) ∧
      IsSchrodingerSolution c T (linearA V) (linearB V) (correctionSource V R W.1) U'.1 := by
    obtain ⟨U',hU,hin,he,_⟩ := schrodinger_evolution hc hT hab.1 hab.2
      (correction_sobolev hT hV hR W.2) hzero
    exact ⟨⟨U',hU⟩,hin,he⟩
  choose step hS using hstep
  let W : ℕ → S := Nat.rec ⟨0,zero_sobolev T⟩ (fun _ Z ↦ step Z)
  refine ⟨fun n ↦ (W n).1,rfl,fun n ↦ (W n).2,?_ ,fun n ↦ (hS (W n)).2⟩
  intro n
  cases n with
  | zero => exact fun _ ↦ rfl
  | succ n => exact (hS (W n)).1

private theorem iterates_ball {c T K A r ρ D : ℝ} {m : ℕ} (hT : 0 < T) (hD : 0 ≤ D)
    {V R : U} (hV : IsSlabBounded T V) (hR : IsSlabSobolev T R)
    (hK : 1 ≤ K)
    (hr : ∀ t ∈ Icc 0 T, hNorm m (R · t) ≤ r)
    (hA : 1 ≤ A) (hL : HasLinearBound c T (linearA V) (linearB V) m A)
    (hρ : ρ ≤ 1) (hrad : 2*A*r ≤ ρ) (hsmall : (4*D)*K*A*ρ ≤ 1)
    (hD' : ∀ {W Z : U}, IsSlabSobolev T W → IsSlabSobolev T Z → ∀ t ∈ Icc 0 T,
      hNorm m (W · t) ≤ ρ → hNorm m (Z · t) ≤ ρ →
      hNorm m ((remainder V W-remainder V Z) · t) ≤ D*K*(ρ+ρ^2)*hNorm m ((W-Z) · t))
    {W : ℕ → U} (hW₀ : W 0 = 0) (hW : ∀ n, IsSlabSobolev T (W n)) (hin : ∀ n x, W n x 0 = 0)
    (he : ∀ n, IsSchrodingerSolution c T (linearA V) (linearB V) (correctionSource V R (W n)) (W (n+1))) :
    (∀ n t, t ∈ Icc 0 T → hNorm m (W n · t) ≤ ρ) ∧
      ∀ n t, t ∈ Icc 0 T → hNorm m ((W (n+1)-W n) · t) ≤ ρ*(1/2:ℝ)^n := by
  have hr₀ := (hNorm_nonneg _ _).trans (hr 0 ⟨le_rfl,hT.le⟩)
  have hA₀ := zero_le_one.trans hA
  have hK₀ := zero_le_one.trans hK
  have hρ₀ : 0 ≤ ρ := (show 0 ≤ 2*A*r by positivity).trans hrad
  let Q := D*K*(ρ+ρ^2)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hAQ : A*Q ≤ 1/2 := by
    have hh := mul_nonneg hρ₀ (sub_nonneg.mpr hρ)
    have hh' := mul_le_mul_of_nonneg_left (show ρ+ρ^2 ≤ 2*ρ by nlinarith only [hh])
      (show 0 ≤ A*D*K by positivity)
    dsimp [Q]
    nlinarith only [hh',hsmall]
  have hball (n t) (ht : t ∈ Icc 0 T) : hNorm m (W n · t) ≤ ρ := by
    induction n generalizing t with
    | zero => rw [hW₀]; simpa [hNorm] using hρ₀
    | succ n ih =>
      have hsource (s : ℝ) (hs : s ∈ Icc 0 T) : hNorm m (correctionSource V R (W n) · s) ≤ r+Q*ρ := by
        have hR' := hD' (hW n) (zero_sobolev T) s hs (ih s hs)
          (by simpa [hNorm] using hρ₀)
        rw [remainder_zero,sub_zero,sub_zero] at hR'
        exact (correction_bound hT hV hR (hW n) m hs).trans
          (add_le_add (hr s hs) (hR'.trans (mul_le_mul_of_nonneg_left (ih s hs) hQ)))
      refine (hL (correction_sobolev hT hV hR (hW n)) (hW (n+1)) (hin _) (he n) hsource t ht).trans ?_
      nlinarith only [hrad,mul_le_mul_of_nonneg_right hAQ hρ₀]
  refine ⟨hball,fun n ↦ ?_⟩
  induction n with
  | zero =>
    intro t ht
    simpa only [hW₀,sub_zero,pow_zero,mul_one] using hball 1 t ht
  | succ n ih =>
    intro t ht
    have hdiff := linear_sub hT (hW (n+2)) (hW (n+1)) (he (n+1)) (he n)
    have hforce (s : ℝ) (hs : s ∈ Icc 0 T) :
        hNorm m ((correctionSource V R (W (n+1))-correctionSource V R (W n)) · s) ≤
          Q*(ρ*(1/2:ℝ)^n) := by
      rw [correction_diff_norm]
      exact (hD' (hW (n+1)) (hW n) s hs (hball _ s hs) (hball _ s hs)).trans
        (mul_le_mul_of_nonneg_left (ih s hs) hQ)
    have hs₀ : ∀ x, (W (n+2)-W (n+1)) x 0 = 0 := by
      intro x
      change W (n+2) x 0-W (n+1) x 0 = 0
      rw [hin,hin,sub_zero]
    have hh := hL (slab_sub hT (correction_sobolev hT hV hR (hW _))
        (correction_sobolev hT hV hR (hW _))) (slab_sub hT (hW _) (hW _)) hs₀ hdiff hforce t ht
    have hb' : A*(Q*(ρ*(1/2:ℝ)^n)) ≤ (1/2:ℝ)*(ρ*(1/2:ℝ)^n) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hAQ (by positivity)
    exact (hh.trans hb').trans_eq (by rw [pow_succ]; ring)

private theorem iterates_uniform {c T : ℝ} (hc : 0 < c) (hT : 0 < T)
    {m : ℕ} (hm : 4 ≤ m) {V R : U} (hV : IsSlabBounded T V) (hR : IsSlabSobolev T R)
    {W : ℕ → U} (hW₀ : W 0 = 0) (hW : ∀ n, IsSlabSobolev T (W n)) (hin : ∀ n x, W n x 0 = 0)
    (he : ∀ n, IsSchrodingerSolution c T (linearA V) (linearB V) (correctionSource V R (W n)) (W (n+1)))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hball : ∀ n t, t ∈ Icc 0 T → hNorm m (W n · t) ≤ ρ) :
    ∀ s ≥ m, ∃ B ≥ 0, ∀ n t, t ∈ Icc 0 T → hNorm s (W n · t) ≤ B := by
  intro s hs
  induction s,hs using Nat.le_induction with
  | base => exact ⟨ρ,hρ,hball⟩
  | succ s hs ih =>
    obtain ⟨B,hB,h⟩ := ih
    obtain ⟨K,hK,hKb⟩ := coefficient_size hT hV (s+1)
    obtain ⟨C,hC,hCb⟩ := remainder_tame (m := s+1) (by omega)
    have hab := linear_coeff_bounded hT hV
    obtain ⟨E,hE,hEb⟩ := linear_volterra hc hT hab.1 hab.2 (s+1)
    obtain ⟨P₀,hP₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hNorm_continuous hT hR (s+1))
    let P := max P₀ 0
    have hP : 0 ≤ P := le_max_right _ _
    let Q := C*K*(B+B^2)
    have hQ : 0 ≤ Q := by dsimp [Q]; positivity
    let J := 1+Q
    have hJ : 0 ≤ J := by dsimp [J]; positivity
    let L := E*J
    have hL : 0 ≤ L := mul_nonneg hE hJ
    let y (n : ℕ) (t : ℝ) := hNorm (s+1) (W n · t)
    have hy (n : ℕ) : ContinuousOn (y n) (Icc 0 T) := hNorm_continuous hT (hW n) (s+1)
    have hy₀ (n : ℕ) (t : ℝ) : 0 ≤ y n t := hNorm_nonneg _ _
    have hseq (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
        y (n+1) t ≤ L * ∫ s in 0..t, (P+y n s+y (n+1) s) := by
      have hF := correction_sobolev hT hV hR (hW n)
      have hh := hEb hF (hW _) (hin _) (he n)
      apply volterra_majorize hT hE hJ (hNorm_continuous hT hF _) (hy n) (hy (n+1)) _ hh t ht
      intro t ht
      have hN := hCb hT hK hV (hW n) t ht (fun k hk x ↦ hKb k hk t ht x)
        (by simpa only [Nat.add_sub_cancel] using h n t ht)
      have hrB : hNorm (s+1) (R · t) ≤ P :=
        (le_abs_self _).trans ((hP₀ t ht).trans (le_max_left P₀ 0))
      have hb' : hNorm (s+1) (correctionSource V R (W n) · t) ≤ P+Q*y n t :=
        (correction_bound hT hV hR (hW n) (s+1) ht).trans (add_le_add hrB hN)
      refine (add_le_add hb' (le_rfl (a := y (n+1) t))).trans ?_
      dsimp [J]
      nlinarith only [mul_nonneg hQ hP,mul_nonneg hQ (hy₀ (n+1) t),hy₀ n t]
    have hiter (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) : y n t ≤ P*Real.exp ((3*L+1)*t) := by
      induction n generalizing t with
      | zero =>
        dsimp [y]
        rw [hW₀]
        simpa [hNorm] using mul_nonneg hP (Real.exp_pos ((3*L+1)*t)).le
      | succ n ih =>
        exact (volterra_weighted hT hL hP hP (hy n) (hy (n+1)) (fun t _ ↦ hy₀ _ t) ih
          (hseq n) t ht).trans_eq (by ring)
    refine ⟨P*Real.exp ((3*L+1)*T),by positivity,fun n t ht ↦ (hiter n t ht).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by positivity))) hP

private theorem iterates_spatial_cauchy {c T : ℝ} (hc : 0 < c) (hT : 0 < T)
    {m : ℕ} (hm : 4 ≤ m) {V R : U} (hV : IsSlabBounded T V) (hR : IsSlabSobolev T R)
    {W : ℕ → U} (hW : ∀ n, IsSlabSobolev T (W n)) (hin : ∀ n x, W n x 0 = 0)
    (he : ∀ n, IsSchrodingerSolution c T (linearA V) (linearB V) (correctionSource V R (W n)) (W (n+1)))
    {ρ : ℝ} (hbase : ∀ n t, t ∈ Icc 0 T → hNorm m ((W (n+1)-W n) · t) ≤ ρ*(1/2:ℝ)^n)
    (hunif : ∀ s ≥ m, ∃ B ≥ 0, ∀ n t, t ∈ Icc 0 T → hNorm s (W n · t) ≤ B) :
    SpatialCauchy T W := by
  refine ⟨hW,fun s ↦ ?_⟩
  by_cases hs : s ≤ m
  · exact spatial_cauchy_of_geometric hT hW s (fun n t ht ↦ (norm_mono hs _).trans (hbase n t ht))
  have hs' : m ≤ s := by omega
  obtain ⟨B,hB,hBs⟩ := hunif s hs'
  obtain ⟨K,hK,hKb⟩ := coefficient_size hT hV s
  obtain ⟨D,hD,hDb⟩ := remainder_diff_norm (m := s) (by omega)
  have hab := linear_coeff_bounded hT hV
  obtain ⟨E,hE,hEb⟩ := linear_volterra hc hT hab.1 hab.2 s
  let Q := D*K*(B+B^2)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  let J := 1+Q
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  let L := E*J
  have hL : 0 ≤ L := mul_nonneg hE hJ
  let Vdiff (n : ℕ) := W (n+1)-W n
  let y (n : ℕ) (t : ℝ) := hNorm s (Vdiff n · t)
  have hVdiff (n : ℕ) := slab_sub hT (hW (n+1)) (hW n)
  have hy (n : ℕ) : ContinuousOn (y n) (Icc 0 T) := hNorm_continuous hT (hVdiff n) s
  have hy₀ (n : ℕ) (t : ℝ) : 0 ≤ y n t := hNorm_nonneg _ _
  have hseq (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      y (n+1) t ≤ L * ∫ u in 0..t, (0+y n u+y (n+1) u) := by
    let G := correctionSource V R (W (n+1))-correctionSource V R (W n)
    have hG := slab_sub hT (correction_sobolev hT hV hR (hW (n+1))) (correction_sobolev hT hV hR (hW n))
    have hz : ∀ x, Vdiff (n+1) x 0 = 0 := by
      intro x
      change W (n+2) x 0-W (n+1) x 0 = 0
      rw [hin,hin,sub_zero]
    have hh := hEb hG (hVdiff (n+1)) hz (linear_sub hT (hW (n+2)) (hW (n+1)) (he (n+1)) (he n))
    apply volterra_majorize hT hE hJ (hNorm_continuous hT hG s) (hy n) (hy (n+1)) _ hh t ht
    intro t ht
    have hb' : hNorm s (G · t) ≤ Q*y n t := by
      change hNorm s ((correctionSource V R (W (n+1))-correctionSource V R (W n)) · t) ≤ _
      rw [correction_diff_norm]
      exact hDb hT hK hV (hW _) (hW _) t ht (fun k hk x ↦ hKb k hk t ht x) (hBs _ t ht) (hBs _ t ht)
    refine (add_le_add hb' (le_rfl (a := y (n+1) t))).trans ?_
    dsimp [J]
    nlinarith only [hy₀ n t,mul_nonneg hQ (hy₀ (n+1) t)]
  obtain ⟨M₀,hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hy 0)
  let M := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hiter (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      y n t ≤ M*(1/2:ℝ)^n*Real.exp ((3*L+1)*t) := by
    induction n generalizing t with
    | zero =>
      have hh := (le_abs_self _).trans ((hM₀ t ht).trans (le_max_left M₀ 0))
      refine hh.trans ?_
      rw [pow_zero,mul_one]
      exact le_mul_of_one_le_right hM (Real.one_le_exp (mul_nonneg (by positivity) ht.1))
    | succ n ih =>
      exact (volterra_weighted hT hL (show 0 ≤ (0:ℝ) by norm_num) (by positivity) (hy n) (hy (n+1))
        (fun t _ ↦ hy₀ _ t) ih (hseq n) t ht).trans_eq (by rw [pow_succ]; ring)
  apply spatial_cauchy_of_geometric hT hW s (B := M*Real.exp ((3*L+1)*T))
  intro n t ht
  refine (hiter n t ht).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by positivity))) hM) (by positivity)

end GPFilament.Conclusion

end
