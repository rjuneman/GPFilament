/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerFieldCorrectionBounds
public import GPFilament.Approximation.WaveResidualEnvelope
import GPFilament.Approximation.InnerFieldValueBounds

/-! # The two radial sizes of the first matching profile -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.TerminalTube

open PhaseKernel ProfileUpdate SymbolCalculus InnerField LeadingProfile WaveResidual

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

def profileWeight (R₁ : ℝ) (P : ℕ) (y : ℝ²) : ℝ :=
  (1 + Real.log ‖y‖) ^ P / ‖y‖ + R₁⁻¹ * (1 + Real.log R₁) ^ P

theorem profileWeight_nonneg {R₁ : ℝ} (hR₁ : 1 ≤ R₁) (P : ℕ) {y : ℝ²} (hy : 1 ≤ ‖y‖) :
    0 ≤ profileWeight R₁ P y := by
  have h₀ := Real.log_nonneg hy
  have h₁ := Real.log_nonneg hR₁
  unfold profileWeight
  positivity

theorem first_profile_tail {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    ∃ B ≥ 0, ∃ P : ℕ, ∀ {R R₁ : ℝ}, 20 ≤ R → R ≤ R₁ → ∀ i : Fin 2,
      Envelope n (univ : Set ℝ) (profileAnnulus R)
        (fun _ y ↦ matchingCutoff (R/2) y • (firstProfile hw R₁ i y / GLSolvability.vortex w y))
        (fun y ↦ B * profileWeight R₁ P y) := by
  obtain ⟨C,P,hP⟩ := firstProfile_bounds hw n
  obtain ⟨J,hJ,hCut⟩ := matching_envelope (Q := ℝ) n
  let L : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℝ
  let B₀ := (2:ℝ)^n * C
  let B₁ := (‖Complex.ofRealCLM‖ + ‖Complex.I • Complex.ofRealCLM‖) * B₀
  let B := ‖L‖*(2:ℝ)^n*J*B₁
  have hC : 0 ≤ C := (norm_nonneg _).trans ((hP 8 le_rfl 0 0 (Nat.zero_le n)).1 0 (by simp))
  have hB : 0 ≤ B := by dsimp [B,B₁,B₀]; positivity
  refine ⟨B,hB,P,?_⟩
  intro R R₁ hR hRR₁ i
  have hR₁ : 8 ≤ R₁ := by linarith
  let ψ := GLSolvability.psi w (firstProfile hw R₁ i)
  obtain ⟨_,hpf,_⟩ := firstProfile_spec hw hR₁ i
  have hD := profileAnnulus_open R
  let S : Set ℝ := univ
  let D := profileAnnulus R
  have hψ : ContDiffOn ℝ ∞ ψ D :=
    (contDiffOn_psi_smooth hw hpf.1).mono (fun y hy ↦
      mem_compl_singleton_iff.mpr (norm_pos_iff.mp (zero_lt_one.trans hy.1)))
  have hWeight (y : ℝ²) (hy : y ∈ D) := profileWeight_nonneg (by linarith : 1 ≤ R₁) P hy.1.le
  have hPow (y : ℝ²) (hy : y ∈ D) (j : ℕ) (hj : j ≤ n) :
      ‖y‖ ^ (- (j : ℝ)) * scale y ^ j ≤ (2:ℝ)^n := by
    have hr : 0 < ‖y‖ := zero_lt_one.trans hy.1
    rw [Real.rpow_neg hr.le, Real.rpow_natCast, ← div_eq_inv_mul, ← div_pow]
    exact (pow_le_pow_left₀ (div_nonneg (scale_pos y).le hr.le)
      ((div_le_iff₀ hr).mpr (by unfold scale; linarith [hy.1])) j).trans
        (pow_le_pow_right₀ (by norm_num) hj)
  have he (y : ℝ²) (hy : y ∈ D) (j : ℕ) :
      ‖y‖ ^ (-1 - j : ℝ) * (1 + Real.log ‖y‖) ^ P +
          R₁⁻¹ * (1 + Real.log R₁) ^ P * ‖y‖ ^ (-(j : ℝ)) =
        profileWeight R₁ P y * ‖y‖ ^ (-(j : ℝ)) := by
    have hr : 0 < ‖y‖ := zero_lt_one.trans hy.1
    unfold profileWeight
    rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_neg_one]
    ring
  have hE (p : Fin 2) :
      Envelope n S D (fun _ y ↦ (![Complex.reCLM,Complex.imCLM] p) (ψ y))
        (fun y ↦ B₀ * profileWeight R₁ P y) := by
    apply normal_envelope uniqueDiffOn_univ hD
      ((![Complex.reCLM,Complex.imCLM] p).contDiff.comp_contDiffOn hψ)
    intro j hj y hy
    have H := (hP R₁ hR₁ i j hj).2 y hy.1.le (hy.2.le.trans hRR₁)
    have h₁ : ‖iteratedFDeriv ℝ j (fun y ↦ (![Complex.reCLM,Complex.imCLM] p) (ψ y)) y‖ ≤
        C * (‖y‖ ^ (-1 - j : ℝ) * (1 + Real.log ‖y‖) ^ P +
          R₁⁻¹ * (1 + Real.log R₁) ^ P * ‖y‖ ^ (-(j : ℝ))) := by
      fin_cases p
      · exact H.1
      · refine H.2.trans ?_
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hC
        have hLg : 0 ≤ Real.log R₁ := Real.log_nonneg (by linarith)
        exact le_add_of_nonneg_right (by positivity)
    rw [he y hy j] at h₁
    calc
      _ ≤ C * (profileWeight R₁ P y * ‖y‖ ^ (-(j : ℝ))) * scale y ^ j :=
        mul_le_mul_of_nonneg_right h₁ (pow_nonneg (scale_pos y).le _)
      _ = C * profileWeight R₁ P y * (‖y‖ ^ (-(j : ℝ)) * scale y ^ j) := by ring
      _ ≤ _ := by
        dsimp [B₀]
        calc
          _ ≤ C * profileWeight R₁ P y * (2:ℝ)^n :=
            mul_le_mul_of_nonneg_left (hPow y hy j hj) (mul_nonneg hC (hWeight y hy))
          _ = _ := by ring
  let I₁ : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
  let negR := -Complex.ofRealCLM
  have h₁ := (hE 0).linear uniqueDiffOn_univ hD I₁
  have h₂ := (hE 1).linear uniqueDiffOn_univ hD negR
  have hψ' : Envelope n S D
      (fun _ y ↦ firstProfile hw R₁ i y / GLSolvability.vortex w y) (fun y ↦ B₁ * profileWeight R₁ P y) := by
    refine ((h₁.add uniqueDiffOn_univ hD h₂).mono (by
      intro y _
      change ‖I₁‖ * (B₀ * profileWeight R₁ P y) + ‖-Complex.ofRealCLM‖ * (B₀ * profileWeight R₁ P y) ≤ _
      rw [norm_neg]
      dsimp only [B₁,I₁]
      ring_nf
      exact le_rfl)).congr ?_
    intro z hz
    have hW := hw.toGL.vortex_ne_zero (norm_pos_iff.mp (zero_lt_one.trans hz.2.1))
    have hQ : Complex.I * ψ z.2 = firstProfile hw R₁ i z.2 / GLSolvability.vortex w z.2 := by
      unfold ψ GLSolvability.psi
      field_simp [hW,Complex.I_ne_zero]
    change Complex.I * ((ψ z.2).re : ℂ) + -((ψ z.2).im : ℂ) =
      firstProfile hw R₁ i z.2 / GLSolvability.vortex w z.2
    rw [← hQ]
    have h := congrArg (Complex.I * ·) (Complex.re_add_im (ψ z.2))
    rw [← h, mul_add, mul_comm ((ψ z.2).im : ℂ), ← mul_assoc, Complex.I_mul_I]
    ring
  have hc := hCut hR uniqueDiffOn_univ hD
    (fun y hy ↦ mem_ball_zero_iff.mpr hy.2)
  exact (Envelope.bilinear uniqueDiffOn_univ hD L hc hψ').mono
    (fun y _ ↦ by dsimp [B]; ring_nf; exact le_rfl)

end GPFilament.TerminalTube
