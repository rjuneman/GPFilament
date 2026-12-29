/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CurveMapMain

/-! # Tame estimates for the curve map on the graph ball -/

@[expose] public noncomputable section

open Set Filter Function BigOperators
open scoped Topology ContDiff InnerProductSpace Matrix

namespace GPFilament.CurveMap

variable {L T : ℝ} [Fact (0 < L)] {hT : 0 < T}

namespace Setup

variable (S : Setup (L := L) hT)

local notation "N" => graphSeminorm (L := L) Fact.out hT
local notation "M" => dataSeminorm (L := L) Fact.out hT

set_option maxHeartbeats 3000000 in
/-- The nondecreasing constants can be chosen before the correction parameters. -/
theorem tame :
    ∃ C : ℕ → ℝ, ∀ δ (hδ : δ ∈ Icc (0:ℝ) 1) 𝔠 (h𝔠 : |𝔠| ≤ S.c₀),
      NashMoser.IsTameMap C S.r N M (S.residual hδ h𝔠)
        (S.firstDerivative hδ h𝔠) (S.secondDerivative hδ h𝔠) := by
  choose B hB hL using fun n ↦ linearData_bound (L := L) Fact.out hT n
  choose C₁ hC₁ H₁ using fun n ↦ S.segment_scaled (q := 1) n
    (show ContDiff ℝ ∞ (fun _ : ℝ ↦ (1:ℝ)) from contDiff_const)
  choose C₂ hC₂ H₂ using fun n ↦ S.segment_scaled (q := 2) n
    (show ContDiff ℝ ∞ (fun t : ℝ ↦ 1-t) from contDiff_const.sub contDiff_id)
  choose C₃ hC₃ H₃ using fun n ↦ S.segment_scaled (q := 2) n
    (show ContDiff ℝ ∞ (fun _ : ℝ ↦ (1:ℝ)) from contDiff_const)
  choose C₄ hC₄ H₄ using fun n ↦ S.segment_scaled (q := 3) n
    (show ContDiff ℝ ∞ (fun _ : ℝ ↦ (1:ℝ)) from contDiff_const)
  choose C₅ hC₅ H₅ using fun n ↦ S.segment_scaled (q := 3) n
    (show ContDiff ℝ ∞ (fun t : ℝ ↦ 1-t) from contDiff_const.sub contDiff_id)
  let A (n : ℕ) := 1 + B n + 2*C₁ n + 2*C₂ n + 3*C₃ n + 4*C₄ n + 4*C₅ n
  have hA (n : ℕ) : 0 ≤ A n := by
    dsimp only [A]
    linarith only [hB n,hC₁ n,hC₂ n,hC₃ n,hC₄ n,hC₅ n]
  let C (n : ℕ) := ∑ j ∈ Finset.range (n+1), A j
  have hCA (n : ℕ) : A n ≤ C n :=
    Finset.single_le_sum (fun j _ ↦ hA j) (Finset.mem_range.mpr (Nat.lt_succ_self _))
  have hC₀ (n : ℕ) : 0 ≤ C n := (hA n).trans (hCA n)
  have hzero (n : ℕ) : M n (0 : Data L T) = 0 := (M n).map_zero'
  have hneg (n : ℕ) (y : pathSpace L T StateValue) :
      M n (-fieldData y) = N n (graphProject y) :=
    ((M n).toAddGroupSeminorm.neg' (fieldData y)).trans (fieldData_norm Fact.out hT n y)
  have hg := graph_graded (L := L) Fact.out hT
  have hlevel (n : ℕ) (u : graphSpace L T) : N 0 u ≤ N (n+1) u := hg.mono (Nat.zero_le _) u
  refine ⟨C,fun δ hδ 𝔠 h𝔠 ↦ {
    one_le := fun n ↦ (show 1 ≤ A n by dsimp [A]; linarith [hB n,hC₁ n,hC₂ n,hC₃ n,hC₄ n,hC₅ n]).trans (hCA n)
    mono := fun a b hab ↦ Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr (Nat.succ_le_succ hab)) (fun j _ _ ↦ hA j)
    deriv_linear := fun _ hz ↦ S.firstDerivative_linear hδ h𝔠 hz
    quad_linear_left := fun _ w hz ↦ S.secondDerivative_linear_left hδ h𝔠 hz w
    quad_linear_right := fun _ w hz ↦ S.secondDerivative_linear_right hδ h𝔠 hz w
    first := ?_
    second := ?_
    quad_le := ?_
    quad_first := ?_
    deriv_second := ?_ }⟩
  · intro n u w hu hw
    let ℓ := N 0 w
    have hℓ : 0 ≤ ℓ := apply_nonneg (N 0) w
    by_cases hw₀ : ℓ = 0
    · have h : w = 0 := hg.separated w hw₀
      rw [h,add_zero,sub_self,hzero]
      exact mul_nonneg (hC₀ n) (by positivity)
    let W := N (n+1) w
    let G := 1 + N (n+1) u + W
    obtain ⟨y,hy,hyb⟩ := H₁ n δ hδ 𝔠 h𝔠 u (u+w) hu hw ![w] ![ℓ] (by
      intro i; fin_cases i; exact le_rfl)
    have hY := S.first_increment hδ h𝔠 hu hw (Fin.elim0 : Fin 0 → graphSpace L T) hy
    have e : S.residual hδ h𝔠 (u+w) - S.residual hδ h𝔠 u = linearData hT w - fieldData y := by
      simp only [residual,dite_eq_left hu,dite_eq_left hw,hY,map_add,map_sub]
      abel
    have hb : N n (graphProject y) ≤ 2*C₁ n * (W+G*ℓ) := by
      simp only [Fin.prod_univ_one,Fin.sum_univ_one,Matrix.cons_val_zero] at hyb
      have hh := map_add_le_add (N (n+1)) u w
      refine hyb.trans ?_
      calc
        _ ≤ C₁ n * (ℓ * (2*G+ℓ⁻¹*W)) := by
          apply mul_le_mul_of_nonneg_left _ (hC₁ n)
          apply mul_le_mul_of_nonneg_left _ hℓ
          dsimp only [G,W]
          linarith only [hh,apply_nonneg (N (n+1)) w]
        _ ≤ _ := by
          rw [mul_add,← mul_assoc ℓ ℓ⁻¹,mul_inv_cancel₀ hw₀,one_mul]
          nlinarith only [mul_nonneg (hC₁ n) (apply_nonneg (N (n+1)) w)]
    rw [e]
    have hG : 0 ≤ G*ℓ := by dsimp [G,W]; positivity
    calc
      _ ≤ M n (linearData hT w) + M n (fieldData y) := map_sub_le_add _ _ _
      _ ≤ B n * W + 2*C₁ n*(W+G*ℓ) := add_le_add (hL n w) (by rwa [fieldData_norm])
      _ ≤ C n * (W+G*ℓ) := by
        have h := (show B n + 2*C₁ n ≤ A n by dsimp [A]; linarith [hC₂ n,hC₃ n,hC₄ n,hC₅ n]).trans (hCA n)
        nlinarith only [mul_nonneg (hB n) hG,
          mul_le_mul_of_nonneg_right h (add_nonneg (apply_nonneg (N (n+1)) w) hG)]
  · intro n u w hu hw
    let ℓ := N 0 w
    have hℓ : 0 ≤ ℓ := apply_nonneg (N 0) w
    by_cases hw₀ : ℓ = 0
    · have h : w = 0 := hg.separated w hw₀
      rw [h,add_zero,sub_self,(S.firstDerivative_linear hδ h𝔠 hu).map_zero,sub_self (0 : Data L T),hzero]
      exact mul_nonneg (hC₀ n) (by positivity)
    let W := N (n+1) w
    let G := 1 + N (n+1) u + W
    obtain ⟨y,hy,hyb⟩ := H₂ n δ hδ 𝔠 h𝔠 u (u+w) hu hw ![w,w] ![ℓ,ℓ] (by
      intro i; fin_cases i <;> exact le_rfl)
    have hY := S.second_increment hδ h𝔠 hu hw (Fin.elim0 : Fin 0 → graphSpace L T) hy
    have e : S.residual hδ h𝔠 (u+w) - S.residual hδ h𝔠 u - S.firstDerivative hδ h𝔠 u w =
        -fieldData y := by
      simp only [residual,firstDerivative,dite_eq_left hu,dite_eq_left hw,hY,map_add,map_sub]
      abel
    rw [e,hneg]
    have hZ : 0 ≤ W*ℓ+G*ℓ^2 := by dsimp [W,G]; positivity
    have hh := map_add_le_add (N (n+1)) u w
    simp only [Fin.prod_univ_succ,Fin.sum_univ_succ,Fin.prod_univ_zero,Fin.sum_univ_zero,
      Matrix.cons_val_zero,Matrix.cons_val_succ,mul_one,add_zero] at hyb
    refine hyb.trans ?_
    calc
      _ ≤ C₂ n * (ℓ^2*(2*G+2*(ℓ⁻¹*W))) := by
        rw [pow_two]
        apply mul_le_mul_of_nonneg_left _ (hC₂ n)
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hℓ hℓ)
        dsimp only [W,G]
        linarith only [hh,apply_nonneg (N (n+1)) w]
      _ = 2*C₂ n*(W*ℓ+G*ℓ^2) := by field_simp [hw₀]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((show 2*C₂ n ≤ A n by dsimp [A]; linarith [hB n,hC₁ n,hC₃ n,hC₄ n,hC₅ n]).trans (hCA n)) hZ
  · intro n u w h hu
    let W := N (n+1) w
    let V := N (n+1) h
    obtain ⟨y,hy,hyb⟩ := H₃ n δ hδ 𝔠 h𝔠 u u hu hu ![w,h] ![W,V] (by
      intro i; fin_cases i
      · exact hlevel n w
      · exact hlevel n h)
    have hY := S.constant_segment hδ h𝔠 hu ![w,h] hy
    rw [secondDerivative,dite_eq_left hu,← hY,hneg]
    have hWV : 0 ≤ W*V := mul_nonneg (apply_nonneg (N (n+1)) w) (apply_nonneg (N (n+1)) h)
    have hh₁ : W⁻¹ * W ≤ 1 := inv_mul_le_one (a := W)
    have hh₂ : V⁻¹ * V ≤ 1 := inv_mul_le_one (a := V)
    simp only [Fin.prod_univ_succ,Fin.sum_univ_succ,Fin.prod_univ_zero,Fin.sum_univ_zero,
      Matrix.cons_val_zero,Matrix.cons_val_succ,mul_one,add_zero] at hyb
    refine hyb.trans ?_
    calc
      _ ≤ C₃ n * ((W*V)*(3*(1+N (n+1) u))) := by
        apply mul_le_mul_of_nonneg_left _ (hC₃ n)
        apply mul_le_mul_of_nonneg_left _ hWV
        linarith only [hh₁,hh₂,apply_nonneg (N (n+1)) u]
      _ = (3*C₃ n)*((1+N (n+1) u)*(W*V)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((show 3*C₃ n ≤ A n by dsimp [A]; linarith [hB n,hC₁ n,hC₂ n,hC₄ n,hC₅ n]).trans (hCA n))
        (by positivity)
  · intro n u w h k hu hw
    let W := N (n+1) w
    let V := N (n+1) h
    let K := N (n+1) k
    let G := 1 + N (n+1) u + W
    obtain ⟨y,hy,hyb⟩ := H₄ n δ hδ 𝔠 h𝔠 u (u+w) hu hw ![w,h,k] ![W,V,K] (by
      intro i; fin_cases i
      · exact hlevel n w
      · exact hlevel n h
      · exact hlevel n k)
    have hY := S.first_increment hδ h𝔠 hu hw ![h,k] hy
    have e : S.secondDerivative hδ h𝔠 (u+w) h k - S.secondDerivative hδ h𝔠 u h k = -fieldData y := by
      simp only [secondDerivative,dite_eq_left hu,dite_eq_left hw,hY,map_sub]
      abel
    rw [e,hneg]
    simp only [Fin.prod_univ_succ,Fin.sum_univ_succ,Fin.prod_univ_zero,Fin.sum_univ_zero,
      Matrix.cons_val_zero,Matrix.cons_val_succ,mul_one,add_zero] at hyb
    have hh := map_add_le_add (N (n+1)) u w
    refine hyb.trans ?_
    calc
      _ ≤ C₄ n * ((W*(V*K))*(4*G)) := by
        apply mul_le_mul_of_nonneg_left _ (hC₄ n)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith only [hh,inv_mul_le_one (a := W),inv_mul_le_one (a := V),inv_mul_le_one (a := K),
          apply_nonneg (N (n+1)) u,apply_nonneg (N (n+1)) w]
      _ = (4*C₄ n)*(G*(W*(V*K))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((show 4*C₄ n ≤ A n by dsimp [A]; linarith [hB n,hC₁ n,hC₂ n,hC₃ n,hC₅ n]).trans (hCA n))
        (by positivity)
  · intro n u w h hu hw
    let W := N (n+1) w
    let V := N (n+1) h
    let G := 1 + N (n+1) u + W
    obtain ⟨y,hy,hyb⟩ := H₅ n δ hδ 𝔠 h𝔠 u (u+w) hu hw ![w,w,h] ![W,W,V] (by
      intro i; fin_cases i
      · exact hlevel n w
      · exact hlevel n w
      · exact hlevel n h)
    have hY := S.second_increment hδ h𝔠 hu hw ![h] hy
    have e : S.firstDerivative hδ h𝔠 (u+w) h - S.firstDerivative hδ h𝔠 u h -
        S.secondDerivative hδ h𝔠 u w h = -fieldData y := by
      simp only [firstDerivative,secondDerivative,dite_eq_left hu,dite_eq_left hw,hY,map_sub]
      abel
    rw [e,hneg]
    simp only [Fin.prod_univ_succ,Fin.sum_univ_succ,Fin.prod_univ_zero,Fin.sum_univ_zero,
      Matrix.cons_val_zero,Matrix.cons_val_succ,mul_one,add_zero] at hyb
    have hh := map_add_le_add (N (n+1)) u w
    refine hyb.trans ?_
    calc
      _ ≤ C₅ n * ((W*(W*V))*(4*G)) := by
        apply mul_le_mul_of_nonneg_left _ (hC₅ n)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith only [hh,inv_mul_le_one (a := W),inv_mul_le_one (a := V),
          apply_nonneg (N (n+1)) u,apply_nonneg (N (n+1)) w]
      _ = (4*C₅ n)*(G*(W^2*V)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((show 4*C₅ n ≤ A n by dsimp [A]; linarith [hB n,hC₁ n,hC₂ n,hC₃ n,hC₄ n]).trans (hCA n))
        (by positivity)

end Setup

end GPFilament.CurveMap

end
