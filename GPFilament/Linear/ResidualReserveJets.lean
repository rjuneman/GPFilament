/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.ResidualReserveCalculus
import all GPFilament.Analysis.SobolevJets
import GPFilament.Approximation.StageRegularSlab
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Data.Nat.Choose.Sum

/-! # Spatial bounds for jets of the material derivatives -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap MeasureTheory
open scoped ContDiff

namespace GPFilament.ResidualReserve

open Sobolev StageRegular

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => ℝ³ × ℝ
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Icc (0 : ℝ) T)

theorem application_jet_le {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ³ → E →L[ℝ] G} {g : ℝ³ → E}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {x : ℝ³} {n : ℕ} {a b : ℝ}
    (ha : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ ≤ a) (hb : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g x‖ ≤ b) :
    ‖iteratedFDeriv ℝ n (fun y ↦ f y (g y)) x‖ ≤ (2:ℝ)^n * a * b := by
  have ha₀ := (norm_nonneg _).trans (ha 0 (Nat.zero_le _))
  refine (norm_iteratedFDeriv_clm_apply hf hg x (by simp : (n : ℕ∞ω) ≤ ∞)).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * a * b := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (ha i hi') (Nat.cast_nonneg _))
        (hb (n-i) (Nat.sub_le _ _)) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ha₀)
    _ = _ := by
      simp only [← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]

theorem embed_jet_le {f : ℝ³ → ℝ³} (hf : ContDiff ℝ ∞ f) {x : ℝ³}
    (k : ℕ) {M c : ℝ} (hc : |c| ≤ M) (h : ‖iteratedFDeriv ℝ k f x‖ ≤ M) :
    ‖iteratedFDeriv ℝ k (fun y ↦ (f y,c)) x‖ ≤ M := by
  cases k with
  | zero =>
    simp only [norm_iteratedFDeriv_zero] at h ⊢
    rw [Prod.norm_def,Real.norm_eq_abs]
    exact max_le h hc
  | succ k =>
    let L : ℝ³ →L[ℝ] P := ContinuousLinearMap.inl ℝ ℝ³ ℝ
    have hg : (fun y ↦ (f y,c)) = fun y ↦ (L ∘ f) y + ((0:ℝ³),c) := by
      funext y
      simp [L]
    rw [hg,iteratedFDeriv_add_const_apply (Nat.succ_pos k) ((0:ℝ³),c)]
    have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
      change ‖(y,(0:ℝ))‖ ≤ 1*‖y‖
      simp
    exact (L.norm_iteratedFDeriv_comp_left hf.contDiffAt (by simp : (k.succ : ℕ∞ω) ≤ ∞)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hL).trans h)

theorem smooth_slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {T t : ℝ}
    (ht : t ∈ Icc 0 T) {F : P → E} (hF : ContDiffOn ℝ ∞ F (slab T)) :
    ContDiff ℝ ∞ (fun x ↦ F (x,t)) := by
  let A (x : ℝ³) : P := (x,t)
  have hc : ContDiff ℝ ∞ A := contDiff_id.prodMk contDiff_const
  have hm : MapsTo A univ (slab T) := fun x _ ↦ ⟨mem_univ x,ht⟩
  have hs := contDiffOn_univ.mp (hF.comp hc.contDiffOn hm)
  exact hs

theorem velocity_jet_bounds {T κ : ℝ} (hT : 0 < T)
    {Y : ℝ³ → ℝ → ℝ³} (hY : ContDiffOn ℝ ∞ (uncurry Y) (slab T)) {t : ℝ} (ht : t ∈ Icc 0 T)
    (n : ℕ) (hYb : ∀ i ≤ n+1, ∀ x, ‖iteratedFDeriv ℝ i (Y · t) x‖ ≤ κ ∧
      ‖iteratedFDeriv ℝ i (fun x ↦ derivWithin (Y x) (Icc 0 T) t) x‖ ≤ κ) :
    let M := 1 + max κ 0
    let W (x : ℝ³) := transportDirection Y (x,t)
    let Acc (x : ℝ³) := (derivWithin (Y x) (Icc 0 T) t + fderiv ℝ (Y · t) x (Y x t), (0:ℝ))
    ContDiff ℝ ∞ W ∧ ContDiff ℝ ∞ Acc ∧ ∀ k ≤ n, ∀ x,
      ‖iteratedFDeriv ℝ k W x‖ ≤ M ∧ ‖iteratedFDeriv ℝ k Acc x‖ ≤ M + (2:ℝ)^n*M^2 := by
  intro M W Acc
  let Y₀ := (Y · t)
  let Yt (x : ℝ³) := derivWithin (Y x) (Icc 0 T) t
  let S (x : ℝ³) := fderiv ℝ Y₀ x (Y₀ x)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hMκ : κ ≤ M := (le_max_left _ _).trans (le_add_of_nonneg_left zero_le_one)
  have hM₁ : 1 ≤ M := le_add_of_nonneg_right (le_max_right _ _)
  have hYs : ContDiff ℝ ∞ Y₀ := smooth_slice ht hY
  have hYts : ContDiff ℝ ∞ Yt := by
    let H := direction (E := ℝ³) univ T timeDir (uncurry Y)
    have hHs : ContDiffOn ℝ ∞ H (slab T) :=
      (ContinuousLinearMap.apply ℝ ℝ³ timeDir).contDiff.comp_contDiffOn
        (hY.fderivWithin (slab_uniqueDiff hT) (by simp))
    have he : Yt = fun x ↦ H (x,t) := funext fun x ↦
      (time_direction hT (W := univ) (p := (x,t)) ⟨mem_univ _,ht⟩ hY).symm
    rw [he]
    exact smooth_slice ht hHs
  have hS : ContDiff ℝ ∞ S := (hYs.fderiv_right (m := ∞) (by simp)).clm_apply hYs
  have hAcc : ContDiff ℝ ∞ Acc := (hYts.add hS).prodMk contDiff_const
  refine ⟨hYs.prodMk contDiff_const,hAcc,?_⟩
  intro k hk x
  constructor
  · exact embed_jet_le hYs k (by simpa using hM₁) ((hYb k (by omega) x).1.trans hMκ)
  · have hs : ‖iteratedFDeriv ℝ k S x‖ ≤ (2:ℝ)^n*M^2 := by
      refine (application_jet_le (f := fderiv ℝ Y₀) (g := Y₀)
        (hYs.fderiv_right (m := ∞) (by simp)) hYs (a := M) (b := M) ?_ ?_).trans ?_
      · intro i hi
        have h := norm_iteratedFDerivWithin_fderivWithin
          (𝕜 := ℝ) (f := Y₀) (n := i) uniqueDiffOn_univ (mem_univ x)
        simp only [iteratedFDerivWithin_univ,fderivWithin_univ] at h
        rw [h]
        exact ((hYb (i+1) (by omega) x).1.trans hMκ)
      · intro i hi
        exact (hYb i (by omega) x).1.trans hMκ
      · rw [mul_assoc ((2:ℝ)^k),← pow_two]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (sq_nonneg _)
    apply embed_jet_le (hYts.add hS) k (by simp; positivity)
    change ‖iteratedFDeriv ℝ k (Yt + S) x‖ ≤ _
    rw [iteratedFDeriv_add_apply ((hYts.of_le (by simp : (k : ℕ∞ω) ≤ ∞)).contDiffAt)
      ((hS.of_le (by simp : (k : ℕ∞ω) ≤ ∞)).contDiffAt)]
    exact (norm_add_le ..).trans (add_le_add ((hYb k (by omega) x).2.trans hMκ) hs)

theorem material_jet_reserve {T κ : ℝ} (hT : 0 < T)
    {Y : ℝ³ → ℝ → ℝ³} (hY : ContDiffOn ℝ ∞ (uncurry Y) (slab T)) {t : ℝ} (ht : t ∈ Icc 0 T)
    {F : ℝ³ → ℝ → ℂ} (hF : ContDiffOn ℝ ∞ (uncurry F) (slab T)) {a : ℝ³ → ℝ}
    {B : ℝ} (hB : 0 ≤ B) (ha : Integrable fun x ↦ a x ^ 2) (haB : ∫ x, a x ^ 2 ≤ B ^ 2)
    (n : ℕ) (hYb : ∀ i ≤ n+1, ∀ x, ‖iteratedFDeriv ℝ i (Y · t) x‖ ≤ κ ∧
      ‖iteratedFDeriv ℝ i (fun x ↦ derivWithin (Y x) (Icc 0 T) t) x‖ ≤ κ)
    (hAj : ∀ k ≤ n+2, ∀ x, ‖iteratedFDerivWithin ℝ k (uncurry F) (slab T) (x,t)‖ ≤ |a x|) :
    let M := 1 + max κ 0
    let C := 1 + (2:ℝ)^n*M + (2:ℝ)^n*(M+(2:ℝ)^n*M^2) + (2:ℝ)^(n+n)*M^2
    ∀ j ≤ 2, hNorm n ((backgroundDefect T · Y 0)^[j] F · t) ≤ (n+1) * C * B := by
  intro M C j hj
  let W (x : ℝ³) := transportDirection Y (x,t)
  let Acc (x : ℝ³) := (derivWithin (Y x) (Icc 0 T) t + fderiv ℝ (Y · t) x (Y x t), (0:ℝ))
  let L := fderivWithin ℝ (uncurry F) (slab T)
  let L₂ := fderivWithin ℝ L (slab T)
  let g (x : ℝ³) := L (x,t)
  let h (x : ℝ³) := L₂ (x,t)
  let G := fun x ↦ ((material T Y)^[j] F) x t
  have hu := slab_uniqueDiff hT
  have hp (x : ℝ³) : (x,t) ∈ slab T := ⟨mem_univ _,ht⟩
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hLs : ContDiffOn ℝ ∞ L (slab T) := hF.fderivWithin hu (by simp)
  have hL₂s : ContDiffOn ℝ ∞ L₂ (slab T) := hLs.fderivWithin hu (by simp)
  have hg : ContDiff ℝ ∞ g := smooth_slice ht hLs
  have hh : ContDiff ℝ ∞ h := smooth_slice ht hL₂s
  obtain ⟨hW,hAcc,hbound⟩ := velocity_jet_bounds hT hY ht n hYb
  have hWs k hk x : ‖iteratedFDeriv ℝ k W x‖ ≤ M := (hbound k hk x).1
  have hAs k hk x : ‖iteratedFDeriv ℝ k Acc x‖ ≤ M+(2:ℝ)^n*M^2 := (hbound k hk x).2
  have hgB k (hk : k ≤ n) x : ‖iteratedFDeriv ℝ k g x‖ ≤ |a x| := by
    refine (norm_slice_jet hT ht hLs k x).trans ?_
    dsimp only [L]
    rw [norm_iteratedFDerivWithin_fderivWithin hu (hp x)]
    exact hAj (k+1) (by omega) x
  have hhB k (hk : k ≤ n) x : ‖iteratedFDeriv ℝ k h x‖ ≤ |a x| := by
    refine (norm_slice_jet hT ht hL₂s k x).trans ?_
    dsimp only [L₂,L]
    rw [norm_iteratedFDerivWithin_fderivWithin hu (hp x),norm_iteratedFDerivWithin_fderivWithin hu (hp x)]
    exact hAj (k+1+1) (by omega) x
  have hG : ContDiff ℝ ∞ G := by
    have H (r : ℕ) : ContDiffOn ℝ ∞ (uncurry ((material T Y)^[r] F)) (slab T) := by
      induction r with
      | zero => exact hF
      | succ r ih => rw [Function.iterate_succ_apply']; exact material_smooth hT hY ih
    exact smooth_slice ht (H j)
  have hb (k : ℕ) (hk : k ≤ n) (x : ℝ³) : ‖iteratedFDeriv ℝ k G x‖ ≤ C * |a x| := by
    have hpow : (2:ℝ)^k ≤ 2^n := pow_le_pow_right₀ (by norm_num) hk
    have hCa : 1 ≤ C := by dsimp only [C]; linarith only [
      show 0 ≤ (2:ℝ)^n*M by positivity,show 0 ≤ (2:ℝ)^n*(M+(2:ℝ)^n*M^2) by positivity,
      show 0 ≤ (2:ℝ)^(n+n)*M^2 by positivity]
    dsimp only [G]
    interval_cases j
    · simp only [Function.iterate_zero,id_eq]
      exact (norm_slice_jet hT ht hF k x).trans ((hAj k (by omega) x).trans
        (le_mul_of_one_le_left (abs_nonneg _) hCa))
    · change ‖iteratedFDeriv ℝ k (fun y ↦ g y (W y)) x‖ ≤ _
      refine (application_jet_le hg hW (fun i hi ↦ hgB i (hi.trans hk) x)
        (fun i hi ↦ hWs i (hi.trans hk) x)).trans ?_
      dsimp only [C]
      nlinarith only [mul_le_mul_of_nonneg_right hpow (show 0 ≤ |a x| *M by positivity),
        abs_nonneg (a x),show 0 ≤ (2:ℝ)^n*(M+(2:ℝ)^n*M^2)* |a x| by positivity,
        show 0 ≤ (2:ℝ)^(n+n)*M^2* |a x| by positivity]
    · have hEq : (fun y ↦ ((material T Y)^[2] F) y t) = fun y ↦ g y (Acc y) + h y (W y) (W y) :=
        funext fun y ↦ material_twice hT hY hF ht y
      rw [hEq]
      change ‖iteratedFDeriv ℝ k ((fun y ↦ g y (Acc y)) + fun y ↦ h y (W y) (W y)) x‖ ≤ _
      rw [iteratedFDeriv_add_apply (((hg.clm_apply hAcc).of_le (by simp : (k : ℕ∞ω) ≤ ∞)).contDiffAt)
        ((((hh.clm_apply hW).clm_apply hW).of_le (by simp : (k : ℕ∞ω) ≤ ∞)).contDiffAt)]
      have h₁ := application_jet_le hg hAcc (fun i hi ↦ hgB i (hi.trans hk) x)
        (fun i hi ↦ hAs i (hi.trans hk) x)
      have h₂ := application_jet_le (hh.clm_apply hW) hW (fun i hi ↦
        (application_jet_le hh hW (fun r hr ↦ hhB r (hr.trans (hi.trans hk)) x)
          (fun r hr ↦ hWs r (hr.trans (hi.trans hk)) x)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) (hi.trans hk)) (abs_nonneg _)) hM))
        (fun i hi ↦ hWs i (hi.trans hk) x)
      refine ((norm_add_le ..).trans (add_le_add h₁ h₂)).trans ?_
      dsimp only [C]
      rw [pow_add]
      nlinarith only [mul_le_mul_of_nonneg_right hpow
        (show 0 ≤ |a x| * (M+(2:ℝ)^n*M^2) by positivity),
        mul_le_mul_of_nonneg_right hpow (show 0 ≤ ((2:ℝ)^n* |a x| *M)*M by positivity),
        abs_nonneg (a x),show 0 ≤ (2:ℝ)^n*M* |a x| by positivity]
  have hmain : hNorm n G ≤ (n+1) * (C * B) := by
    apply hNorm_le_of_jets (mul_nonneg hC hB)
    intro k hk
    have hc (x : ℝ³) : ‖iteratedFDeriv ℝ k G x‖ ^ 2 ≤ C^2 * a x^2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (hb k hk x) 2).trans_eq (by rw [mul_pow,sq_abs])
    have h := (square_integral_comparison
      (hG.continuous_iteratedFDeriv (m := k) (by simp)).aestronglyMeasurable
      (ha.const_mul (C^2)) hc).2
    rw [integral_const_mul] at h
    exact h.trans ((mul_le_mul_of_nonneg_left haB (sq_nonneg C)).trans_eq (by ring))
  rw [show (fun x ↦ (backgroundDefect T · Y 0)^[j] F x t) = G from
    funext (material_iter_eq hT hY hF j t ht)]
  exact hmain.trans_eq (by ring)

end GPFilament.ResidualReserve

end
