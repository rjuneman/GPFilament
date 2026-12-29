/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerFieldBackground

/-! # The second-order phase remainder in the core -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.InnerField

open LeadingProfile PhaseKernel WaveResidual SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {w : ℝ → ℝ} {L ε R ρ₀ : ℝ} {K : Set P} {lam : P → ℝ}
variable {γ e₁ e₂ : ℝ → P → ℝ³} {Φ : ℝ → P → ℝ² → ℝ} {β : ℝ → P → ℝ}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem core_exponent_split (hε : 0 < ε) (hR : 20 ≤ R)
    {v : ℝ × P} (hℓ : L * lam v.2 ≠ 0) {y : ℝ²} (hy : y ∈ ball 0 5) :
    innerExponent w ε R Φ β v y =
      Complex.I * (β v.1 v.2 : ℂ) +
        Complex.I * ((ε * leadingPhase (frameCurvature lam γ e₁ e₂ v)
          (frameDrift L ε lam γ e₁ e₂ v) y : ℝ) : ℂ) +
        Complex.I * ((phaseCutoff y * (Φ v.1 v.2 (ε • y) - β v.1 v.2 -
          phaseJet L (lam v.2) (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 (ε • y)) : ℝ) : ℂ) := by
  have hc := Matching.cutoff_one (show 0 < R/2 by linarith)
    (show ‖y‖ ≤ 7/8*(R/2) by linarith [mem_ball_zero_iff.mp hy])
  rw [exponent_split (lam := lam) (γ := γ) (e₁ := e₁) (e₂ := e₂) hε v hℓ y,hc]
  push_cast
  ring

theorem core_phase_remainder (n : ℕ) (C : ℝ) :
    ∃ B ≥ 0, ∀ {ε R ρ₀ G : ℝ} {K : Set P} {f : ℝ → P → ℝ² → ℝ},
      UniqueDiffOn ℝ K → 0 < ε → 20 ≤ R → ε*R ≤ min 1 ρ₀ → 1 ≤ G → |Real.log ε| ≤ G →
      IsTubeSymbol n C ρ₀ 2 1 K f →
      IsSymbol n (B*ε^2*G) 0 (univ ×ˢ K) (ball 0 5)
        (fun v y ↦ Complex.I * ((phaseCutoff y * f v.1 v.2 (ε • y) : ℝ) : ℂ)) := by
  let c := (max 0 C)*(6:ℝ)^n*(3:ℝ)^1 *
    (‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ * (2:ℝ)^n) *
    (Classical.choose (phaseCutoff_envelope (P := ℝ × P) n))
  have hc : 0 ≤ c := by
    have H := (Classical.choose_spec (phaseCutoff_envelope (P := ℝ × P) n)).1
    unfold c
    positivity
  let A : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
  let B := ‖A‖*c*36
  refine ⟨B,by unfold B; positivity,?_⟩
  intro ε R ρ₀ G K f hK hε hR hρ hG hlog hf
  let S : Set (ℝ × P) := univ ×ˢ K
  let D := ball (0:ℝ²) 5
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hK
  obtain ⟨E,_,H,hE⟩ := phaseCutoff_tube_symbol hK hε hR hρ (min_le_left _ _) hG hlog
    (hf.shrink (min_le_right (1:ℝ) ρ₀))
  change E = c at hE
  subst E
  have H' := SymbolCalculus.linear A hS isOpen_ball H
  have H'' := restrict_normal H' (isOpen_ball (x := (0:ℝ²)) (ε := 5))
    (ball_subset_ball (show 5 ≤ R by linarith))
  refine Envelope.toSymbol ((Envelope.ofSymbol H'').mono ?_)
  intro y hy
  have h := mem_ball_zero_iff.mp (show y ∈ (ball (0:ℝ²) 5) from hy)
  have hy₀ : 0 ≤ scale y := (scale_pos y).le
  have hy₁ : scale y ≤ 6 := by unfold scale; linarith
  simp only [pow_one,Real.rpow_natCast,Real.rpow_zero,mul_one]
  calc
    _ ≤ (‖A‖*(c*ε^2*G))*6^2 := by gcongr
    _ = _ := by unfold B; ring

end GPFilament.InnerField
