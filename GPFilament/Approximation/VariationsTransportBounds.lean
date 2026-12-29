/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.VariationsTransportCalc
public import GPFilament.Analysis.SobolevBasic
import GPFilament.Linear.ResidualReserveJets

/-! # Spatial square-integrable bounds for fixed parameter jets -/

@[expose] public noncomputable section

open Set Function MeasureTheory
open scoped ContDiff

namespace GPFilament.Variations

open StageResidualFamily

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Field" => ℝ³ → ℝ → ℂ

/-- Spatial derivatives through order `n` share a square-integrable majorant at each time. -/
def SpatialSquare (T : ℝ) (n : ℕ) (B : ℝ) (f : Field) : Prop :=
  0 ≤ B ∧ ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (f · t) ∧
    ∃ a : ℝ³ → ℝ, Integrable (fun x ↦ a x ^ 2) ∧ (∫ x, a x ^ 2) ≤ B ^ 2 ∧
      ∀ k ≤ n, ∀ x, ‖iteratedFDeriv ℝ k (f · t) x‖ ≤ a x

/-- Spatial derivatives through order `n` of a coefficient are bounded at each time. -/
def SpatialSup (T : ℝ) (n : ℕ) (B : ℝ) (f : Field) : Prop :=
  ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (f · t) ∧ ∀ k ≤ n, ∀ x, ‖iteratedFDeriv ℝ k (f · t) x‖ ≤ B

variable {T A B : ℝ} {n m : ℕ} {f g : Field}

theorem SpatialSquare.congr (hf : SpatialSquare T n B f)
    (h : ∀ x t, t ∈ Icc 0 T → g x t = f x t) : SpatialSquare T n B g := by
  refine ⟨hf.1,fun t ht ↦ ?_⟩
  rw [show (g · t) = (f · t) from funext (fun x ↦ h x t ht)]
  exact hf.2 t ht

theorem SpatialSup.congr (hf : SpatialSup T n B f)
    (h : ∀ x t, t ∈ Icc 0 T → g x t = f x t) : SpatialSup T n B g := by
  intro t ht
  rw [show (g · t) = (f · t) from funext (fun x ↦ h x t ht)]
  exact hf t ht

theorem SpatialSquare.mono (hf : SpatialSquare T n A f) (hAB : A ≤ B) (hm : m ≤ n) :
    SpatialSquare T m B f := by
  refine ⟨hf.1.trans hAB,fun t ht ↦ ?_⟩
  obtain ⟨hs,a,ha,hA,hj⟩ := hf.2 t ht
  exact ⟨hs,a,ha,hA.trans (pow_le_pow_left₀ hf.1 hAB _),fun k hk ↦ hj k (hk.trans hm)⟩

theorem SpatialSquare.of_hNorm (hB : 0 ≤ B)
    (h : ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (f · t) ∧ hNorm n (f · t) ≤ B ∧
      ∀ k ≤ n, Integrable fun x ↦ ‖iteratedFDeriv ℝ k (f · t) x‖ ^ 2) :
    SpatialSquare T n B f := by
  refine ⟨hB,?_⟩
  intro t ht
  obtain ⟨hs,hnorm,hint⟩ := h t ht
  let a (x : ℝ³) := ∑ k ∈ Finset.range (n+1), ‖iteratedFDeriv ℝ k (f · t) x‖ ^ 2
  have ha (x) : 0 ≤ a x := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsquare (x) : (√(a x))^2 = a x := Real.sq_sqrt (ha x)
  have ha' : Integrable a := integrable_finsetSum _ (fun k hk ↦ hint k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  refine ⟨hs,fun x ↦ √(a x),?_,?_,?_⟩
  · simpa only [hsquare] using ha'
  · simp only [hsquare]
    have hh := pow_le_pow_left₀ (Sobolev.hNorm_nonneg n (f · t)) hnorm 2
    rw [hNorm,Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)] at hh
    rwa [show (∫ x, a x) = ∑ k ∈ Finset.range (n+1), ∫ x, ‖iteratedFDeriv ℝ k (f · t) x‖ ^ 2
      from integral_finsetSum _ (fun k hk ↦ hint k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))]
  · intro k hk x
    have H := Finset.single_le_sum (f := fun j ↦ ‖iteratedFDeriv ℝ j (f · t) x‖ ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_range.mpr (by omega) : k ∈ Finset.range (n+1))
    simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt H

theorem SpatialSquare.hNorm_le (hf : SpatialSquare T n B f) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContDiff ℝ ∞ (f · t) ∧ (∀ k ≤ n, Integrable fun x ↦ ‖iteratedFDeriv ℝ k (f · t) x‖ ^ 2) ∧
      hNorm n (f · t) ≤ (n+1)*B := by
  obtain ⟨hs,a,ha,hA,hj⟩ := hf.2 t ht
  have hb (k) (hk : k ≤ n) :=
    Sobolev.square_integral_comparison
      (hs.continuous_iteratedFDeriv (m := k) (by simp)).aestronglyMeasurable ha
      (fun x ↦ pow_le_pow_left₀ (norm_nonneg _) (hj k hk x) 2)
  exact ⟨hs,fun k hk ↦ (hb k hk).1,
    Sobolev.hNorm_le_of_jets hf.1 (fun k hk ↦ (hb k hk).2.trans hA)⟩

theorem SpatialSquare.add (hf : SpatialSquare T n A f) (hg : SpatialSquare T n B g) :
    SpatialSquare T n (2*(A+B)) (f+g) := by
  refine ⟨by positivity [hf.1,hg.1],?_⟩
  intro t ht
  obtain ⟨hs,a,ha,hA,hj⟩ := hf.2 t ht
  obtain ⟨hs',b,hb,hB,hj'⟩ := hg.2 t ht
  have ha₀ (x) := (norm_nonneg _).trans (hj 0 (Nat.zero_le n) x)
  have hb₀ (x) := (norm_nonneg _).trans (hj' 0 (Nat.zero_le n) x)
  have hma : AEStronglyMeasurable a :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable ha.aestronglyMeasurable).congr
      (.of_forall fun x ↦ Real.sqrt_sq (ha₀ x))
  have hmb : AEStronglyMeasurable b :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable hb.aestronglyMeasurable).congr
      (.of_forall fun x ↦ Real.sqrt_sq (hb₀ x))
  have hmaj (x : ℝ³) : (a x+b x)^2 ≤ 2*(a x^2+b x^2) := by nlinarith only [sq_nonneg (a x-b x)]
  have hi := (ha.add hb).const_mul 2
  have hab := hi.mono' ((hma.add hmb).pow 2) (.of_forall fun x ↦
    (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hmaj x))
  refine ⟨hs.add hs',fun x ↦ a x+b x,hab,?_,?_⟩
  · have H := integral_mono hab hi hmaj
    rw [integral_const_mul] at H
    change _ ≤ 2*∫ x, a x^2+b x^2 at H
    rw [integral_add ha hb] at H
    exact H.trans (by nlinarith only [hA,hB,sq_nonneg A,sq_nonneg B,mul_nonneg hf.1 hg.1])
  · intro k hk x
    change ‖iteratedFDeriv ℝ k ((f · t)+(g · t)) x‖ ≤ _
    rw [iteratedFDeriv_add_apply ((hs.of_le (by simp : (k : ℕ∞ω) ≤ ∞)).contDiffAt)
      ((hs'.of_le (by simp : (k : ℕ∞ω) ≤ ∞)).contDiffAt)]
    exact (norm_add_le ..).trans (add_le_add (hj k hk x) (hj' k hk x))

theorem SpatialSquare.mul (hA : 0 ≤ A) (hf : SpatialSup T n A f) (hg : SpatialSquare T n B g) :
    SpatialSquare T n ((2:ℝ)^n*A*B) (f*g) := by
  refine ⟨by positivity [hg.1],?_⟩
  intro t ht
  obtain ⟨hs,hj⟩ := hf t ht
  obtain ⟨hs',a,ha,hB,hj'⟩ := hg.2 t ht
  let K := (2:ℝ)^n*A
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hka (x) : (K*a x)^2 = K^2*(a x)^2 := mul_pow _ _ _
  refine ⟨hs.mul hs',fun x ↦ K*a x,?_,?_,?_⟩
  · simp only [hka]
    exact ha.const_mul _
  · simp only [hka,integral_const_mul]
    change K ^ 2 * (∫ x, a x ^ 2) ≤ (K * B) ^ 2
    exact (mul_le_mul_of_nonneg_left hB (sq_nonneg K)).trans_eq (mul_pow K B 2).symm
  · intro k hk x
    change ‖iteratedFDeriv ℝ k ((f · t)*(g · t)) x‖ ≤ _
    have hax := (norm_nonneg _).trans (hj' 0 (Nat.zero_le n) x)
    refine (norm_iteratedFDeriv_mul_le hs hs' x (n := k) (by simp)).trans ?_
    have hb (i : ℕ) (hi : i ∈ Finset.range (k+1)) :
        ‖iteratedFDeriv ℝ i (f · t) x‖ * ‖iteratedFDeriv ℝ (k-i) (g · t) x‖ ≤ A*a x := by
      have hi' := Finset.mem_range.mp hi
      exact mul_le_mul (hj i (by omega) x) (hj' (k-i) (by omega) x) (norm_nonneg _) hA
    calc
      _ ≤ ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ)*(A*a x) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hb i hi) (Nat.cast_nonneg _)
      _ = (2:ℝ)^k*A*a x := by rw [← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat,mul_assoc]
      _ ≤ K*a x := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) hA) hax

theorem SpatialSquare.spaceDir (hf : SpatialSquare T (n+1) B f) {w : ℝ³} (hw : ‖w‖ ≤ 1) :
    SpatialSquare T n B (spaceDir w (fun _ : ℝ ↦ f) 0) := by
  refine ⟨hf.1,?_⟩
  intro t ht
  obtain ⟨hs,a,ha,hB,hj⟩ := hf.2 t ht
  refine ⟨(ContinuousLinearMap.apply ℝ ℂ w).contDiff.comp (hs.fderiv_right (by simp)),
    a,ha,hB,fun k hk x ↦ ?_⟩
  have hL : ‖ContinuousLinearMap.apply ℝ ℂ w‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun D ↦ ?_
    simpa only [one_mul,ContinuousLinearMap.apply_apply] using
      (D.le_opNorm w).trans (mul_le_of_le_one_right (norm_nonneg _) hw)
  have hf' : ContDiff ℝ ∞ (fderiv ℝ (f · t)) := hs.fderiv_right (by simp)
  have H := (ContinuousLinearMap.apply ℝ ℂ w).norm_iteratedFDeriv_comp_left (x := x) hf'.contDiffAt
    (by simp : (k : ℕ∞ω) ≤ ∞)
  have hJ := norm_iteratedFDerivWithin_fderivWithin (𝕜 := ℝ) (s := (univ : Set ℝ³)) (n := k)
    uniqueDiffOn_univ (mem_univ x) (f := (f · t))
  simp only [iteratedFDerivWithin_univ,fderivWithin_univ] at hJ
  refine H.trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans ?_)
  rw [hJ]
  exact hj (k+1) (by omega) x

end GPFilament.Variations
