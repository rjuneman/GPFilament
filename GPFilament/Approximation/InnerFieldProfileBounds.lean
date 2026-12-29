/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerFieldSymbol
public import GPFilament.Inner.LeadingProfileBounds

/-! # The symbol estimates for the fixed planar profiles -/

@[expose] public noncomputable section

open Set Function Metric Filter
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.InnerField

open LeadingProfile SymbolCalculus WaveResidual

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
variable {w : ℝ → ℝ} {S : Set Q}

abbrev profileAnnulus (R : ℝ) : Set ℝ² := {y | 1 < ‖y‖ ∧ ‖y‖ < R}

theorem profileAnnulus_open (R : ℝ) : IsOpen (profileAnnulus R) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem profile_envelopes (hw : IsVortexProfile w) (n : ℕ) :
    ∃ B ≥ 0, ∃ p : ℕ, ∀ {R R₁ G : ℝ}, 20 ≤ R → R ≤ R₁ → 1 ≤ G → Real.log R₁ ≤ G →
      ∀ {S : Set Q}, UniqueDiffOn ℝ S → ∀ i,
      Envelope n S (ball 0 5) (fun _ y ↦ firstProfile hw R₁ i y) (fun _ ↦ B) ∧
      Envelope n S (profileAnnulus R) (fun _ y ↦ (GLSolvability.psi w (firstProfile hw R₁ i) y).re)
        (fun y ↦ (B*G^p)*(scale y)⁻¹) ∧
      Envelope n S (profileAnnulus R) (fun _ y ↦ (GLSolvability.psi w (firstProfile hw R₁ i) y).im)
        (fun y ↦ (B*G^p)*(scale y)⁻¹) := by
  obtain ⟨C,p,h⟩ := firstProfile_bounds hw n
  let C₀ := max C 0
  let B := C₀*((6:ℝ)^n + 2*(2:ℝ)^n*(2:ℝ)^p + 2*(2:ℝ)^n*(2:ℝ)^p)
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  refine ⟨B,by unfold B; positivity,p,?_⟩
  intro R R₁ G hR hRR₁ hG hlog S hS i
  have hR₁ : 8 ≤ R₁ := by linarith
  obtain ⟨_,hg,_⟩ := firstProfile_spec hw hR₁ i
  have hf : ContDiff ℝ ∞ (firstProfile hw R₁ i) := hg.1
  have hψ := contDiffOn_psi_smooth hw hf
  have hV : profileAnnulus R ⊆ ({0}ᶜ : Set ℝ²) := fun y hy ↦
    mem_compl_singleton_iff.mpr (norm_pos_iff.mp (zero_lt_one.trans hy.1))
  have hCore : Envelope n S (ball 0 5) (fun _ y ↦ firstProfile hw R₁ i y) (fun _ ↦ B) := by
    refine normal_envelope hS isOpen_ball hf.contDiffOn ?_
    intro j hj y hy
    have H := (h R₁ hR₁ i j hj).1 y (mem_ball_zero_iff.mp hy).le
    have hy' : scale y ≤ 6 := by unfold scale; linarith [mem_ball_zero_iff.mp hy]
    exact (mul_le_mul (H.trans (le_max_left _ _))
      ((pow_le_pow_left₀ (scale_pos y).le hy' j).trans (pow_le_pow_right₀ (by norm_num) hj))
      (pow_nonneg (scale_pos y).le _) hC₀).trans (by
        unfold B
        exact mul_le_mul_of_nonneg_left
          ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))) hC₀)
  have estimate (j : ℕ) (hj : j ≤ n) (y : ℝ²) (hy : y ∈ profileAnnulus R) :
      C * (‖y‖^(-1-j:ℝ) * (1+Real.log ‖y‖)^p +
        R₁⁻¹*(1+Real.log R₁)^p*‖y‖^(-(j:ℝ))) * scale y ^ j ≤ B*G^p*(scale y)⁻¹ := by
    let r := ‖y‖
    have hr : 1 < r := hy.1
    have hr₁ : r ≤ R₁ := hy.2.le.trans hRR₁
    have hr₀ : 0 < r := zero_lt_one.trans hr
    have hG₀ : 0 ≤ G := by linarith
    have hbl : 0 ≤ 1+Real.log r := by linarith [Real.log_nonneg hr.le]
    have hbl₁ : 0 ≤ 1+Real.log R₁ := by linarith [Real.log_nonneg (show 1 ≤ R₁ by linarith)]
    have hscaled : 1+Real.log r ≤ 2*G := by linarith [Real.log_le_log hr₀ hr₁]
    have hl := pow_le_pow_left₀ hbl hscaled p
    have hl₁ := pow_le_pow_left₀ hbl₁ (show 1+Real.log R₁ ≤ 2*G by linarith) p
    have hrat : scale y / r ≤ 2 := (div_le_iff₀ hr₀).mpr (by unfold scale; dsimp [r] at hr; linarith)
    have hqRat : 0 ≤ scale y / r := div_nonneg (scale_pos y).le hr₀.le
    have hratp : (scale y / r)^j ≤ (2:ℝ)^n :=
      (pow_le_pow_left₀ (by positivity [scale_pos y]) hrat j).trans (pow_le_pow_right₀ (by norm_num) hj)
    have hri : r⁻¹ ≤ 2*(scale y)⁻¹ := by
      rw [← div_eq_mul_inv,le_div_iff₀ (scale_pos y),mul_comm r⁻¹,← div_eq_mul_inv]
      exact hrat
    have hRinv : R₁⁻¹ ≤ r⁻¹ := inv_anti₀ hr₀ hr₁
    have hterm : r^(-1-j:ℝ) = r⁻¹ * (r^j)⁻¹ := by
      rw [sub_eq_add_neg,Real.rpow_add hr₀,Real.rpow_neg_one,Real.rpow_neg hr₀.le,Real.rpow_natCast]
    have hsum : r⁻¹ * (1+Real.log r)^p + R₁⁻¹*(1+Real.log R₁)^p ≤ (2*r⁻¹)*(2*G)^p := by
      rw [two_mul,add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hl (by positivity))
        (mul_le_mul hRinv hl₁ (pow_nonneg hbl₁ _) (by positivity))
    calc
      _ = C*(r⁻¹*(1+Real.log r)^p+R₁⁻¹*(1+Real.log R₁)^p)*(scale y / r)^j := by
        change C * (r^(-1-j:ℝ) * (1+Real.log r)^p +
          R₁⁻¹*(1+Real.log R₁)^p*r^(-(j:ℝ))) * scale y ^ j = _
        rw [hterm,Real.rpow_neg hr₀.le,Real.rpow_natCast,div_pow,div_eq_mul_inv]
        ring
      _ ≤ C₀*((2*r⁻¹)*(2*G)^p)*(2:ℝ)^n := by
        exact mul_le_mul
          (mul_le_mul (le_max_left _ _) hsum (by positivity) hC₀) hratp (pow_nonneg hqRat _) (by positivity)
      _ ≤ C₀*((2*(2*(scale y)⁻¹))*(2*G)^p)*(2:ℝ)^n := by
        gcongr
      _ ≤ _ := by
        rw [mul_pow]
        have hB : C₀*(2*(2*(2:ℝ)^n*(2:ℝ)^p)) ≤ B := by
          unfold B
          nlinarith [mul_nonneg hC₀ (pow_nonneg (by norm_num : (0:ℝ) ≤ 6) n)]
        exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hB (pow_nonneg hG₀ p)) (inv_nonneg.mpr (scale_pos y).le))
  refine ⟨hCore,normal_envelope hS (profileAnnulus_open R)
    ((Complex.reCLM.contDiff.comp_contDiffOn hψ).mono hV) ?_,
    normal_envelope hS (profileAnnulus_open R)
      ((Complex.imCLM.contDiff.comp_contDiffOn hψ).mono hV) ?_⟩
  · intro j hj y hy
    exact (mul_le_mul_of_nonneg_right ((h R₁ hR₁ i j hj).2 y hy.1.le (hy.2.le.trans hRR₁)).1
      (pow_nonneg (scale_pos y).le _)).trans (estimate j hj y hy)
  · intro j hj y hy
    have hC : 0 ≤ C := (norm_nonneg _).trans ((h R₁ hR₁ i 0 (Nat.zero_le n)).1 0 (by simp))
    exact (mul_le_mul_of_nonneg_right
      (((h R₁ hR₁ i j hj).2 y hy.1.le (hy.2.le.trans hRR₁)).2.trans (by
        rw [mul_assoc]
        have hR₁n : 1 ≤ R₁ := by linarith
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by
          have hl := Real.log_nonneg hR₁n
          positivity)) hC))
      (pow_nonneg (scale_pos y).le _)).trans (estimate j hj y hy)

end GPFilament.InnerField
