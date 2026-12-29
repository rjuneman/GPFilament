/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TerminalTubePhaseRemainder
import GPFilament.Approximation.ChartMotionModel
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Phase jets of the axis, relative phase, and outer phase combined -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.TerminalTube

open PhaseKernel ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

private theorem axis_zero_norm {T s t : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T)
    {a : ℝ → ℝ → ℝ} (y : ℝ²) (k q : ℕ) :
    ‖tubeJet T (fun s _ t ↦ a s t) 0 k q s y t‖ =
      |iteratedDerivWithin q (fun t ↦ iteratedDeriv k (a · t) s) (Icc 0 T) t| := by
  let L := (continuousMultilinearCurryFin0 ℝ ℝ² ℝ).symm
  have he (u : ℝ) (hu : u ∈ Icc 0 T) :
      iteratedDeriv k (fun v ↦ iteratedFDeriv ℝ 0 (fun _ : ℝ² ↦ a v u) y) s =
        L (iteratedDeriv k (a · u) s) := by
    rw [iteratedDeriv_eq_equiv_comp, iteratedDeriv_eq_equiv_comp]
    have h := L.toContinuousLinearEquiv.iteratedFDerivWithin_comp_left
      (a · u) uniqueDiffOn_univ (mem_univ s) k
    simp only [iteratedFDerivWithin_univ] at h
    change (iteratedFDeriv ℝ k (L ∘ (a · u)) s) (fun _ ↦ 1) =
      L ((iteratedFDeriv ℝ k (a · u) s) (fun _ ↦ 1))
    exact congrArg (fun A : ℝ [×k]→L[ℝ] (ℝ² [×0]→L[ℝ] ℝ) ↦ A (fun _ ↦ 1)) h
  unfold tubeJet
  rw [iteratedDerivWithin_congr he ht]
  rw [← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
  change ‖iteratedFDerivWithin ℝ q (L ∘ fun t ↦ iteratedDeriv k (a · t) s) (Icc 0 T) t‖ = _
  rw [L.norm_iteratedFDerivWithin_comp_left _ (uniqueDiffOn_Icc hT) ht,
    norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, Real.norm_eq_abs]

private theorem axis_positive_zero {T s t : ℝ} {a : ℝ → ℝ → ℝ} {i : ℕ} (hi : 1 ≤ i)
    (y : ℝ²) (k q : ℕ) : tubeJet T (fun s _ t ↦ a s t) i k q s y t = 0 := by
  simp [tubeJet, iteratedFDeriv_const_of_ne (by omega : i ≠ 0)]

private theorem normal_scale_le {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (her : ε*r ≤ 1) {i : ℕ} (hi : 1 ≤ i) :
    ε^i ≤ ε * r ^ (1 - i : ℝ) := by
  rw [← Real.rpow_natCast]
  rw [show (i:ℝ) = 1 + ((i:ℝ)-1) by ring, Real.rpow_add hε, Real.rpow_one]
  apply mul_le_mul_of_nonneg_left _ hε.le
  have e : (0:ℝ) ≤ (i:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hi)
  have hc : ε ≤ r⁻¹ := by rw [← one_div]; exact (le_div_iff₀ hr).mpr her
  calc
    _ ≤ r⁻¹ ^ ((i:ℝ)-1) := Real.rpow_le_rpow hε.le hc e
    _ = _ := by rw [Real.inv_rpow hr.le, ← Real.rpow_neg hr.le]; congr 1; ring

theorem phase_jet_bounds {T ρ ε M B : ℝ}
    (hT : 0 < T) (_hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hε : 0 < ε) (he₁ : ε ≤ 1)
    (hlog : 1 ≤ |Real.log ε|) (hM : 0 ≤ M) (hB : 1 ≤ B)
    {D : Set ℝ²} (hD : IsOpen D) (hDρ : ∀ y ∈ D, ε * ‖y‖ < ρ)
    {a : ℝ → ℝ → ℝ} {f g : (ℝ × ℝ) → ℝ² → ℝ}
    (ha : ContDiffOn ℝ ∞ (uncurry a) (uSet (Icc 0 T)))
    (hf : ContDiffOn ℝ ∞ (uncurry f) (uSet (Icc 0 T) ×ˢ D))
    (hg : ContDiffOn ℝ ∞ (uncurry g) (uSet (Icc 0 T) ×ˢ D))
    (h_axis : ∀ k q, k ≤ 3 → q ≤ 2 → 1 ≤ k+q → ∀ s t, t ∈ Icc 0 T →
      |iteratedDerivWithin q (fun t ↦ iteratedDeriv k (a · t) s) (Icc 0 T) t| ≤ M)
    (h_f₀ : ∀ k q, k ≤ 3 → q ≤ 2 → ∀ s t, t ∈ Icc 0 T → ∀ y ∈ D,
      ‖tubeJet T (fun s y t ↦ f (s,t) y) 0 k q s y t‖ ≤ M)
    (h_f₁ : ∀ i k q, 1 ≤ i → i+k ≤ 3 → q ≤ 2 → ∀ s t, t ∈ Icc 0 T →
      ∀ y ∈ D, ‖y‖ ≤ 8 →
      ‖tubeJet T (fun s y t ↦ f (s,t) y) i k q s y t‖ ≤ B*M*ε*|Real.log ε|)
    (h_f₂ : ∀ i k q, 1 ≤ i → i+k ≤ 3 → q ≤ 2 → ∀ s t, t ∈ Icc 0 T →
      ∀ y ∈ D, 4 ≤ ‖y‖ → ‖tubeJet T (fun s y t ↦ f (s,t) y) i k q s y t‖ ≤
        M*ε*(if i = 1 then 1+|Real.log (ε*‖y‖)| else ‖y‖^(1-i:ℝ)))
    (h_g : ∀ i k q, i+k ≤ 3 → q ≤ 2 → 1 ≤ i+k+q → ∀ s t, t ∈ Icc 0 T →
      ∀ y ∈ D, ‖tubeJet T (fun s y t ↦ g (s,t) y) i k q s y t‖ ≤
        ε^i * (if q ≤ 1 then 1 else ε^(-7/8:ℝ)/2))
    (hs : 2*B*M*ε*|Real.log ε| ≤ ε^(1/8:ℝ)/2) (hs' : 2*M ≤ ε^(-7/8:ℝ)/2) :
    let F (s : ℝ) (y : ℝ²) (t : ℝ) := (a s t + f (s,t) y) + g (s,t) y
    (∀ i k q, 1 ≤ i → i+k ≤ 3 → q ≤ 2 → ∀ s t, t ∈ Icc 0 T → ∀ y ∈ D, ‖y‖ ≤ 8 →
      ‖tubeJet T F i k q s y t‖ ≤ if q ≤ 1 then (B*M+1)*ε*|Real.log ε| else ε^(1/8:ℝ)) ∧
    (∀ i k q, 1 ≤ i → i+k ≤ 3 → q ≤ 2 → ∀ s t, t ∈ Icc 0 T → ∀ y ∈ D, 4 ≤ ‖y‖ →
      ‖tubeJet T F i k q s y t‖ ≤ if q ≤ 1 then
        (M+1)*ε*(if i = 1 then 1+|Real.log (ε*‖y‖)| else ‖y‖^(1-i:ℝ)) else ε^(1/8:ℝ)) ∧
    ∀ k q, k ≤ 3 → q ≤ 2 → 1 ≤ k+q → ∀ s t, t ∈ Icc 0 T → ∀ y ∈ D,
      ‖tubeJet T F 0 k q s y t‖ ≤ if q ≤ 1 then 2*M+1 else ε^(-7/8:ℝ) := by
  intro F
  have ha' : ContDiffOn ℝ ∞ (uncurry (fun p (_ : ℝ²) ↦ a p.1 p.2)) (uSet (Icc 0 T) ×ˢ D) :=
    ha.comp contDiff_fst.contDiffOn (fun _ hp ↦ hp.1)
  have h_triangle (i k q : ℕ) (s t : ℝ) (ht : t ∈ Icc 0 T) (y : ℝ²) (hy : y ∈ D) :
      ‖tubeJet T F i k q s y t‖ ≤
      ‖tubeJet T (fun s _ t ↦ a s t) i k q s y t‖ +
      ‖tubeJet T (fun s y t ↦ f (s,t) y) i k q s y t‖ +
      ‖tubeJet T (fun s y t ↦ g (s,t) y) i k q s y t‖ := by
    change ‖tubeJet T (fun s y t ↦ (a s t + f (s,t) y) + g (s,t) y) i k q s y t‖ ≤ _
    have hh : ContDiffOn ℝ ∞ (uncurry (fun p y ↦ a p.1 p.2 + f p y)) (uSet (Icc 0 T) ×ˢ D) :=
      ha'.add hf
    rw [tubeJet_add hT hD hh hg ht hy, tubeJet_add hT hD ha' hf ht hy]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have h_g₁ (i k q : ℕ) (hi : 1 ≤ i) (hik : i+k ≤ 3) (hq : q ≤ 2)
      (s t : ℝ) (ht : t ∈ Icc 0 T) (y : ℝ²) (hy : y ∈ D) :
      ‖tubeJet T (fun s y t ↦ g (s,t) y) i k q s y t‖ ≤
        ε * (if q ≤ 1 then 1 else ε^(-7/8:ℝ)/2) := by
    refine (h_g i k q hik hq (by omega) s t ht y hy).trans ?_
    have he := pow_le_pow_of_le_one hε.le he₁ hi
    rw [pow_one] at he
    exact mul_le_mul_of_nonneg_right he (by split <;> positivity)
  have hE : ε * (ε^(-7/8:ℝ)/2) = ε^(1/8:ℝ)/2 := by
    rw [← mul_div_assoc, mul_comm, ← Real.rpow_add_one hε.ne', show (-7/8:ℝ)+1 = 1/8 by norm_num]
  have hsmall : B*M*ε*|Real.log ε| ≤ ε^(1/8:ℝ)/2 := by nlinarith only [hs,show 0 ≤ B*M*ε*|Real.log ε| by positivity]
  refine ⟨?_,?_,?_⟩
  · intro i k q hi hik hq s t ht y hy hy₈
    have H := h_triangle i k q s t ht y hy
    rw [axis_positive_zero hi, norm_zero, zero_add] at H
    refine H.trans ((add_le_add (h_f₁ i k q hi hik hq s t ht y hy hy₈)
      (h_g₁ i k q hi hik hq s t ht y hy)).trans ?_)
    split_ifs with h
    · nlinarith only [mul_le_mul_of_nonneg_left hlog hε.le]
    · rw [hE]
      linarith
  · intro i k q hi hik hq s t ht y hy hy₄
    have H := h_triangle i k q s t ht y hy
    rw [axis_positive_zero hi, norm_zero, zero_add] at H
    have hr : 0 < ‖y‖ := by linarith
    have her := (hDρ y hy).le.trans hρ₁
    let W := if i=1 then 1+|Real.log (ε*‖y‖)| else ‖y‖^(1-i:ℝ)
    have hW : ‖y‖^(1-i:ℝ) ≤ W := by
      unfold W
      split_ifs with h
      · subst i
        simp
      · rfl
    by_cases h : q ≤ 1
    · rw [ite_eq_left h]
      have h₂ : ‖tubeJet T (fun s y t ↦ g (s,t) y) i k q s y t‖ ≤ ε*W := by
        have hg' := h_g i k q hik hq (by omega) s t ht y hy
        rw [ite_eq_left h, mul_one] at hg'
        exact hg'.trans ((normal_scale_le hε hr her hi).trans (mul_le_mul_of_nonneg_left hW hε.le))
      exact H.trans ((add_le_add (h_f₂ i k q hi hik hq s t ht y hy hy₄) h₂).trans_eq (by
        change M*ε*W + ε*W = (M+1)*ε*W
        ring))
    · rw [ite_eq_right h]
      have hW' : W ≤ 2*|Real.log ε| := by
        unfold W
        split_ifs
        · have e := abs_log_mul_le hε (by linarith : 1 ≤ ‖y‖) her
          linarith
        · have e : ‖y‖^(1-i:ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
            (by linarith) (sub_nonpos.mpr (by exact_mod_cast hi))
          linarith
      have h₂ := h_g₁ i k q hi hik hq s t ht y hy
      rw [ite_eq_right h, hE] at h₂
      have h₁ : M*ε*W ≤ 2*B*M*ε*|Real.log ε| := by
        calc
          _ ≤ M*ε*(2*|Real.log ε|) := mul_le_mul_of_nonneg_left hW' (by positivity)
          _ ≤ _ := by
            have e := mul_le_mul_of_nonneg_right hB
              (show 0 ≤ 2*M*ε*|Real.log ε| by positivity)
            nlinarith only [e]
      exact H.trans ((add_le_add ((h_f₂ i k q hi hik hq s t ht y hy hy₄).trans (h₁.trans hs)) h₂).trans_eq (by ring))
  · intro k q hk hq hn s t ht y hy
    have H := h_triangle 0 k q s t ht y hy
    rw [axis_zero_norm hT ht] at H
    have ha₀ := h_axis k q hk hq hn s t ht
    have hf₀ := h_f₀ k q hk hq s t ht y hy
    have hg₀ := h_g 0 k q (by omega) hq (by omega) s t ht y hy
    simp only [pow_zero, one_mul] at hg₀
    split_ifs at hg₀ ⊢ <;> linarith

end GPFilament.TerminalTube
