/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerFieldCorrectionBounds
public import GPFilament.Approximation.UpdateResidual
public import GPFilament.Approximation.InnerFieldModulus

/-! # Uniform values of the real exponent and of the correction -/

@[expose] public noncomputable section

open Set Metric Function

namespace GPFilament.InnerField

open PhaseKernel ProfileUpdate WaveResidual SymbolCalculus MotionTaylor

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem eps_log_power_le {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (p : ℕ) :
    ε*(1+|Real.log ε|)^p ≤ Real.exp 1 * p.factorial := by
  let t := 1+|Real.log ε|
  have ht : 0 ≤ t := by unfold t; positivity
  have H := (div_le_iff₀ (show (0:ℝ) < p.factorial by exact_mod_cast Nat.factorial_pos p)).mp
    (Real.pow_div_factorial_le_exp t ht p)
  have he : Real.exp t = Real.exp 1 * ε⁻¹ := by
    unfold t
    rw [abs_of_nonpos (Real.log_nonpos hε.le hε'),Real.exp_add,Real.exp_neg,Real.exp_log hε]
  rw [he] at H
  calc
    _ ≤ ε * (Real.exp 1 * ε⁻¹ * p.factorial) := mul_le_mul_of_nonneg_left H hε.le
    _ = _ := by field_simp

theorem field_logPart_value {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {w : ℝ → ℝ} (hw : IsVortexProfile w) {S : Set Q} {R B : ℝ} {n : ℕ}
    {f : Q → ℝ² → ℂ} (hB : 0 ≤ B)
    (hf : IsFieldSymbol w n B (-1) (-1) S R f) :
    ∀ v ∈ S, ∀ y ∈ ball (0:ℝ²) R, ‖logPart w (f v) y‖ ≤ 2*B := by
  intro v hv y hy
  by_cases h : ‖y‖ ≤ 1
  · simp [logPart,coreCut_one h,hB]
  have hy₀ : y ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans (lt_of_not_ge h))
  have hy₁ : y ∈ profileAnnulus R := ⟨lt_of_not_ge h,mem_ball_zero_iff.mp hy⟩
  have hψ₁ := (Envelope.ofSymbol hf.phase).value hv hy₁
  have hψ₂ := (Envelope.ofSymbol hf.amplitude).value hv hy₁
  let ζ := GLSolvability.psi w (f v) y
  have hψ : ‖ζ‖ ≤ 2*B := by
    have H := Complex.norm_le_abs_re_add_abs_im ζ
    rw [Real.norm_eq_abs] at hψ₁ hψ₂
    have hs : scale y ^ (-1:ℝ) ≤ 1 := by rw [Real.rpow_neg_one]; exact inv_le_one_of_one_le₀ (one_le_scale y)
    exact H.trans ((add_le_add hψ₁ hψ₂).trans (by
      linarith [mul_le_of_le_one_right hB hs]))
  have hZ : logPart w (f v) y = ((1-coreCut y : ℝ) : ℂ)*Complex.I*ζ := by
    unfold logPart ζ GLSolvability.psi
    have hW := hw.toGL.vortex_ne_zero hy₀
    field_simp [hW,Complex.I_ne_zero]
  have hc : ‖((1-coreCut y : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    have h₀ : 0 ≤ coreCut y := Real.smoothTransition.nonneg _
    have h₁ : coreCut y ≤ 1 := Real.smoothTransition.le_one _
    rw [abs_of_nonneg (by linarith)]
    linarith
  rw [hZ,norm_mul,norm_mul,Complex.norm_I,mul_one]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans hψ

theorem inner_logPart_uniform {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {w : ℝ → ℝ} (hw : IsVortexProfile w) {L m : ℝ} [Fact (0 < L)] (hm : 0 < m) (M : ℕ → ℝ) :
    ∃ B ≥ 0, ∀ {ε R R₁ : ℝ} {K : Set P} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³},
      0 < ε → ε ≤ 1 → 20 ≤ R → R ≤ R₁ → ε*R₁ ≤ 1 → Convex ℝ K → UniqueDiffOn ℝ K →
      IsTubeFamily L 4 M m K lam γ e₁ e₂ →
      ∀ v ∈ Domain K, ∀ y ∈ ball (0:ℝ²) R,
        ‖logPart w (cutProfile R (innerCorrection hw L ε R₁ lam γ e₁ e₂) v) y‖ ≤ B := by
  obtain ⟨C,hC,p,h⟩ := correction_bound (P := P) (L := L) hw 0 hm M
  refine ⟨2*C*(Real.exp 1 * p.factorial),by positivity,?_⟩
  intro ε R R₁ K lam γ e₁ e₂ hε hε₁ hR hRR₁ hεR₁ hK hKu hTube v hv y hy
  let G := 1+|Real.log ε|
  have hG : 1 ≤ G := by unfold G; linarith [abs_nonneg (Real.log ε)]
  have hlog : |Real.log ε| ≤ G := by unfold G; linarith
  have H := h hε hR hRR₁ hεR₁ hG hlog hK hKu hTube
  have hF := field_logPart_value hw (show 0 ≤ ε*(C*G^p) by positivity) H v hv y hy
  exact hF.trans (by
    calc
      _ = 2*C*(ε*G^p) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (eps_log_power_le hε hε₁ p) (by positivity))

theorem inner_real_exponent_uniform {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {w : ℝ → ℝ} (hw : IsVortexProfile w) {L m : ℝ} [Fact (0 < L)] (hm : 0 < m) (M : ℕ → ℝ) :
    ∃ B ≥ 0, ∀ {ε R R₁ : ℝ} {K : Set P} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³}
      {Φ : ℝ → P → ℝ² → ℝ} {β : ℝ → P → ℝ},
      0 < ε → ε ≤ 1 → 20 ≤ R → R ≤ R₁ → ε*R₁ ≤ 1 → Convex ℝ K → UniqueDiffOn ℝ K →
      IsTubeFamily L 4 M m K lam γ e₁ e₂ →
      ∀ v ∈ Domain K, ∀ y ∈ ball (0:ℝ²) R,
        let κ := innerExponent w ε R Φ β
        let Ξ := cutProfile R (innerCorrection hw L ε R₁ lam γ e₁ e₂)
        |(κ v y).re| ≤ B ∧ |(κ v y + logPart w (Ξ v) y).re| ≤ B := by
  obtain ⟨B,hB,h⟩ := inner_logPart_uniform (P := P) (L := L) hw hm M
  obtain ⟨C,hC,hMod⟩ := modulus_envelope (Q := ℝ × P) hw 0
  refine ⟨C+B,by positivity,?_⟩
  intro ε R R₁ K lam γ e₁ e₂ Φ β hε hε₁ hR hRR₁ hεR₁ hK hKu hTube v hv y hy
  have H := (Envelope.ofSymbol (hMod hR (uniqueDiffOn_univ.prod hKu)).1).value hv hy
  have hC' : |(innerExponent w ε R Φ β v y).re| ≤ C := by
    have H' := H.trans (mul_le_of_le_one_right hC
      (Real.rpow_le_rpow_of_exponent_le (one_le_scale y) (by norm_num : (-2:ℝ) ≤ 0) |>.trans_eq
        (Real.rpow_zero _)))
    simpa [innerExponent,Complex.mul_re,Real.norm_eq_abs,abs_sub_comm] using H'
  refine ⟨hC'.trans (le_add_of_nonneg_right hB),?_⟩
  rw [Complex.add_re]
  exact (abs_add_le ..).trans (add_le_add hC'
    ((Complex.abs_re_le_norm _).trans (h hε hε₁ hR hRR₁ hεR₁ hK hKu hTube v hv y hy)))

end GPFilament.InnerField
