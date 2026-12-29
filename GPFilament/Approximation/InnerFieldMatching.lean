/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerField
public import GPFilament.Inner.RelativePhasePeriodic

/-! # Periodicity and exact outer matching of the inner field -/

@[expose] public noncomputable section

open Set Function Metric

namespace GPFilament.InnerField

open PhaseKernel RelativePhase

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {w : ℝ → ℝ} {L ε R R₁ ρ₀ m : ℝ} {K : Set P} {lam : P → ℝ}
variable {γ e₁ e₂ : ℝ → P → ℝ³} {Φ : ℝ → P → ℝ² → ℝ} {β : ℝ → P → ℝ}

theorem profiles_periodic (hw : IsVortexProfile w) {n : ℕ} {M : ℕ → ℝ}
    (hTube : IsTubeFamily L n M m K lam γ e₁ e₂)
    (hΦ : IsRelativePhase L ρ₀ K γ e₁ e₂ Φ β) (hε : 0 < ε) (hR : ε * R ≤ ρ₀)
    (s : ℝ) {v : P} (hv : v ∈ K) {y : ℝ²} (hy : y ∈ ball 0 R) :
    innerExponent w ε R Φ β (s+L,v) y = innerExponent w ε R Φ β (s,v) y ∧
      cutProfile R (innerCorrection hw L ε R₁ lam γ e₁ e₂) (s+L,v) y =
        cutProfile R (innerCorrection hw L ε R₁ lam γ e₁ e₂) (s,v) y := by
  obtain ⟨hb,hp⟩ := hΦ.periodic v hv s
  obtain ⟨hc,h₁,h₂⟩ := hTube.periodic v hv
  have h₁s : e₁ (s+L) v = e₁ s v := h₁ s
  have h₂s : e₂ (s+L) v = e₂ s v := h₂ s
  have hQ := slice_periodic_deriv (slice_periodic_deriv hc)
  have hk : frameCurvature lam γ e₁ e₂ (s+L,v) = frameCurvature lam γ e₁ e₂ (s,v) := by
    dsimp only [frameCurvature,normalCurvature]
    rw [hQ s,h₁s,h₂s]
  have hd : frameDrift L ε lam γ e₁ e₂ (s+L,v) = frameDrift L ε lam γ e₁ e₂ (s,v) := by
    dsimp only [frameDrift, Prod.snd, Prod.fst]
    rw [hk]
    simp only [normalComponents,h₁s,h₂s,loopField_slice_periodic hc s]
  constructor
  · have hy' : ‖ε • y‖ < ρ₀ := by
      rw [norm_smul,Real.norm_of_nonneg hε.le]
      exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hy) hε).trans_le hR
    unfold innerExponent
    simp only [hb]
    by_cases h : ‖y‖ ≤ 1
    · simp [LeadingProfile.cutoff_zero h]
    · have hpos : 0 < ‖ε • y‖ := by
        rw [norm_smul,Real.norm_of_nonneg hε.le]
        exact mul_pos hε (zero_lt_one.trans (lt_of_not_ge h))
      rw [hp _ hpos hy']
  · simp only [cutProfile,innerCorrection,hk,hd]

theorem profiles_match (hw : IsVortexProfile w)
    (hΦ : IsRelativePhase L ρ₀ K γ e₁ e₂ Φ β) (hε : 0 < ε) (hR : 20 ≤ R)
    (hρ : ε * R ≤ ρ₀) (s : ℝ) {v : P} (hv : v ∈ K) (y : ℝ²)
    (hy₁ : 15 / 32 * R ≤ ‖y‖) (hy₂ : ‖y‖ < R) :
    Complex.exp (innerExponent w ε R Φ β (s,v) y) *
      innerFactor w (cutProfile R (innerCorrection hw L ε R₁ lam γ e₁ e₂) (s,v)) y =
      loopPhase L (γ · v) (tubePoint (γ · v) (e₁ · v) (e₂ · v) s (ε • y)) := by
  have hy : 2 ≤ ‖y‖ := by linarith
  have hy₀ : 0 < ‖y‖ := by linarith
  have hcut : matchingCutoff (R/2) y = 0 :=
    Matching.cutoff_zero (by linarith) (by linarith)
  have hsz : ‖ε • y‖ = ε * ‖y‖ := by rw [norm_smul,Real.norm_of_nonneg hε.le]
  have hp := hΦ.phase v hv s (ε • y) (by rw [hsz]; exact mul_pos hε hy₀)
    (by rw [hsz]; exact (mul_lt_mul_of_pos_left hy₂ hε).trans_le hρ)
  have hκ : innerExponent w ε R Φ β (s,v) y =
      Complex.I * (Φ s v (ε • y) : ℂ) - (Real.log (w ‖y‖) : ℂ) := by
    simp [innerExponent, LeadingProfile.cutoff_one hy, hcut]
  have hΞ : cutProfile R (innerCorrection hw L ε R₁ lam γ e₁ e₂) (s,v) y = 0 := by
    simp [cutProfile,hcut]
  have hw₀ := hw.pos hy₀
  rw [hκ,Complex.exp_sub, ← Complex.ofReal_exp, Real.exp_log hw₀]
  simp only [innerFactor,logPart,hΞ,zero_div,mul_zero,add_zero,Complex.exp_zero,mul_one]
  rw [GLSolvability.vortex, ite_eq_right (norm_pos_iff.mp hy₀),hp,hsz]
  simp only [PiLp.smul_apply, smul_eq_mul,Complex.ofReal_mul]
  have hn : (‖y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy₀.ne'
  have he : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  have hwC : (w ‖y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw₀.ne'
  field_simp

end GPFilament.InnerField
