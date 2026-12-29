/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftBackgroundGeometry
import GPFilament.Linear.TerminalTubeScales

/-! # Core profiles and low-order velocity bounds for the lift background -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.LiftBackground

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem power_log_margin {a b : ℝ} (hab : b < a) (C : ℝ) (p : ℕ) :
    ∃ η > 0, ∀ ε ∈ Ioo 0 η, C * ε ^ a * |Real.log ε| ^ p ≤ ε ^ b := by
  obtain ⟨η,hη,h⟩ := TerminalTube.pow_log_small (a := a-b) (sub_pos.mpr hab) C p zero_lt_one
  refine ⟨η,hη,fun ε he ↦ ?_⟩
  have H := mul_le_mul_of_nonneg_right (h ε he) (Real.rpow_nonneg he.1.le b)
  rw [mul_assoc (C * _), ← Real.rpow_add he.1, sub_add_cancel, one_mul] at H
  rwa [mul_right_comm] at H

theorem norm_jet_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T s t : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T)
    (f : ℝ → ℝ² → ℝ → E) (y : ℝ²) (k q : ℕ) :
    ‖tubeJet T f 0 k q s y t‖ =
      ‖iteratedDerivWithin q (fun t ↦ iteratedDeriv k (fun s ↦ f s y t) s) (Icc 0 T) t‖ := by
  let L := (continuousMultilinearCurryFin0 ℝ ℝ² E).symm
  have he (u : ℝ) (_ : u ∈ Icc 0 T) :
      iteratedDeriv k (fun v ↦ iteratedFDeriv ℝ 0 (fun z : ℝ² ↦ f v z u) y) s =
        L (iteratedDeriv k (fun v ↦ f v y u) s) := by
    rw [iteratedDeriv_eq_equiv_comp, iteratedDeriv_eq_equiv_comp]
    have h := L.toContinuousLinearEquiv.iteratedFDerivWithin_comp_left
      (fun v ↦ f v y u) uniqueDiffOn_univ (mem_univ s) k
    simp only [iteratedFDerivWithin_univ] at h
    change (iteratedFDeriv ℝ k (L ∘ fun v ↦ f v y u) s) (fun _ ↦ 1) =
      L ((iteratedFDeriv ℝ k (fun v ↦ f v y u) s) (fun _ ↦ 1))
    exact congrArg (fun A : ℝ [×k]→L[ℝ] (ℝ² [×0]→L[ℝ] E) ↦ A (fun _ ↦ 1)) h
  unfold tubeJet
  rw [iteratedDerivWithin_congr he ht, ← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
  change ‖iteratedFDerivWithin ℝ q (L ∘ fun t ↦ iteratedDeriv k (fun v ↦ f v y t) s)
      (Icc 0 T) t‖ = _
  rw [L.norm_iteratedFDerivWithin_comp_left _ (uniqueDiffOn_Icc hT) ht,
    norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]

theorem norm_jet_space {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (f : ℝ → ℝ² → ℝ → E) (s : ℝ) (y : ℝ²) (t : ℝ) :
    ‖tubeJet T f 1 0 0 s y t‖ = ‖fderiv ℝ (fun z ↦ f s z t) y‖ := by
  simpa only [tubeJet,iteratedDerivWithin_zero,iteratedDeriv_zero] using
    norm_iteratedFDeriv_one (𝕜 := ℝ) (f := fun z ↦ f s z t) (x := y)

theorem core_profiles {w : ℝ → ℝ} {K : ℝ} {P : ℕ} {B : FilamentData}
    {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ}
    (h : IsTubeBackground w K P B μ t) (hsmall : K * B.ε * |Real.log B.ε| ≤ B.ε ^ (7/8 : ℝ))
    (hunit : B.ε ^ (7/8 : ℝ) ≤ 1) (hR : 2 * B.r₁ < 8 * B.d / B.ε)
    (s : ℝ) (y : ℝ²) (hy : y ∈ closedBall 0 (2 * B.r₁)) :
    ‖B.v s y t - GLSolvability.vortex w y‖ ≤ B.ε ^ (7/8 : ℝ) ∧
    ‖fderiv ℝ (fun y ↦ B.v s y t - GLSolvability.vortex w y) y‖ ≤ B.ε ^ (7/8 : ℝ) ∧
    ‖deriv (fun s ↦ B.v s y t) s‖ ≤ 1 ∧
    ‖fderiv ℝ (fun y ↦ B.Θ s y t) y‖ ≤ B.ε ^ (7/8 : ℝ) ∧
    |deriv (fun s ↦ B.Θ s y t) s| ≤ K := by
  have ht := h.scales.2.2.2
  have hT := h.positive.2.1
  let f (s : ℝ) (y : ℝ²) (t : ℝ) := B.v s y t - GLSolvability.vortex w y
  have h₀ := le_max_left ‖tubeJet B.T f 0 0 0 s y t‖ (if (0:ℕ) = 0 then 0 else
    ‖tubeJet B.T B.Θ 0 0 0 s y t‖)
  have h₀ := h₀.trans (h.coreJets 0 0 0 (by decide) (by decide) s y hy)
  rw [norm_jet_zero hT ht] at h₀
  have h₁ := max_le_iff.mp (h.coreJets 1 0 0 (by decide) (by decide) s y hy)
  have hₛ := (max_le_iff.mp (h.coreJets 0 1 0 (by decide) (by decide) s y hy)).1
  rw [norm_jet_zero hT ht] at hₛ
  have hΘ := h.phaseRate 1 0 (by decide) (by decide) (by decide) s y
    (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hy).trans_lt hR))
  rw [norm_jet_zero hT ht] at hΘ
  simp only [Nat.zero_le, ite_true, iteratedDerivWithin_zero, iteratedDeriv_zero,
    iteratedDeriv_one, f, deriv_sub_const, Real.norm_eq_abs] at h₀ hₛ hΘ
  simpa only [Nat.zero_le, ite_true, Nat.one_ne_zero, ite_false, f, norm_jet_space] using
    And.intro (h₀.trans hsmall) (And.intro (h₁.1.trans hsmall)
      (And.intro ((hₛ.trans hsmall).trans hunit) (And.intro (h₁.2.trans hsmall) hΘ)))

theorem velocity_low {B : FilamentData} {K t : ℝ}
    (h : IsGaugeBackground K B t) (he : 0 < B.ε) (x : ℝ³) :
    ‖B.Y x t‖ ≤ K * B.ε⁻¹ ∧ ‖fderiv ℝ (B.Y · t) x‖ ≤ K ∧
    ‖iteratedFDeriv ℝ 2 (B.Y · t) x‖ ≤ K * B.ε ∧
    ‖derivWithin (B.Y x) (Icc 0 B.T) t‖ ≤ K * B.ε⁻¹ ∧
    ‖fderiv ℝ (fun x ↦ derivWithin (B.Y x) (Icc 0 B.T) t) x‖ ≤ K := by
  obtain ⟨h₀,h₁⟩ := h.velocity x
  exact ⟨by simpa only [norm_iteratedFDeriv_zero,Nat.cast_zero,zero_sub,Real.rpow_neg he.le,
      Real.rpow_one] using h₀ 0 (by decide),
    by simpa only [norm_iteratedFDeriv_one,Nat.cast_one,sub_self,Real.rpow_zero,mul_one] using
      h₀ 1 (by decide),
    by simpa only [Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num,Real.rpow_one] using
      h₀ 2 (by decide),
    by simpa only [norm_iteratedFDeriv_zero,Nat.cast_zero,zero_sub,Real.rpow_neg he.le,
      Real.rpow_one] using h₁ 0 (by decide),
    by simpa only [norm_iteratedFDeriv_one,Nat.cast_one,sub_self,Real.rpow_zero,mul_one] using
      h₁ 1 (by decide)⟩

theorem c_velocity_scale {B : FilamentData} (he : 0 < B.ε) :
    B.c * B.ε⁻¹ = B.ε * |Real.log B.ε| := by
  unfold FilamentData.c
  field_simp

theorem strain_le {B : FilamentData} {K t : ℝ}
    (h : IsGaugeBackground K B t) (he : 0 < B.ε) (x u : ℝ³) :
    |⟪fderiv ℝ (B.Y · t) x u,u⟫_ℝ| ≤ K * ‖u‖ ^ 2 := by
  calc
    _ ≤ ‖fderiv ℝ (B.Y · t) x u‖ * ‖u‖ := abs_real_inner_le_norm _ _
    _ ≤ (K * ‖u‖) * ‖u‖ := by
      exact mul_le_mul_of_nonneg_right
        (((fderiv ℝ (B.Y · t) x).le_opNorm u).trans
          (mul_le_mul_of_nonneg_right (velocity_low h he x).2.1 (norm_nonneg _)))
        (norm_nonneg _)
    _ = _ := by ring

end GPFilament.LiftBackground
