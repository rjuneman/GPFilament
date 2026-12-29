/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.TubeStepWave
public import GPFilament.Approximation.InnerResidualVortexDrift

/-! # Cancellation of the normal part of the wave against the change in curve defect -/

@[expose] public noncomputable section

open Set Metric Function ContinuousLinearMap GLSolvability
open scoped ContDiff

namespace GPFilament.TubeStep

open SymbolCalculus PhaseKernel ProfileUpdate WaveResidual InnerField TubeComparison

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "TubeQ" => ℝ × (ℝ × Unit)

theorem defect_error {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    ∃ C ≥ 0, ∀ {T R ε B : ℝ} {e : TubeQ → ℝ²},
      0 < T → 5 ≤ R → 0 ≤ ε →
      JetBound n (uSet (tubeTimes T)) e B →
      IsFieldSymbol w n (C*ε*B) (-1) 0 (uSet (tubeTimes T)) R
        (fun v y ↦ Complex.I*ε*fderiv ℝ (vortex w) y (e v)) := by
  obtain ⟨C₀,hC₀,hCore⟩ := core_fixed_symbol (Q := TubeQ)
    ((hw.toGL.contDiff_vortex.fderiv_right (by simp))) n
  obtain ⟨C₁,hC₁,hExt⟩ := vortex_derivative_symbols (Q := TubeQ) hw n
  obtain ⟨C₂,hPatch⟩ := IsFieldSymbol.of_core (Q := TubeQ) hw n (-1) 0
  let L : (ℝ² →L[ℝ] ℂ) →L[ℝ] ℝ² →L[ℝ] ℂ := ContinuousLinearMap.id ℝ _
  let D := max C₁ (‖L‖*2^n*C₀)
  refine ⟨max 0 C₂*D,by positivity,?_⟩
  intro T R ε B e hT hR hε he
  let S := uSet (tubeTimes T)
  let V : Set ℝ² := {y | 3 < ‖y‖ ∧ ‖y‖ < R}
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (time_unique hT)
  have hV : IsOpen V :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hB := he.nonneg
  have hD : 0 ≤ D := hC₁.trans (le_max_left _ _)
  let f (v : TubeQ) (y : ℝ²) := Complex.I*fderiv ℝ (vortex w) y (e v)
  have hN : ‖((Complex.I • ContinuousLinearMap.id ℝ ℂ))‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun z ↦ ?_
    change ‖Complex.I*z‖ ≤ 1*‖z‖
    rw [norm_mul,Complex.norm_I]
  have hY := (Envelope.ofSymbol (hCore hS)).bilinear hS isOpen_ball L
    (Envelope.ofSymbol (frozen_symbol hS isOpen_ball he))
  have hfr : IsSymbol n (D*B) 0 S (ball 0 5) f := by
    have H := hY.linear hS isOpen_ball ((Complex.I • ContinuousLinearMap.id ℝ ℂ))
    refine Envelope.toSymbol (H.mono (fun y _ ↦ ?_))
    simp only [Real.rpow_zero,mul_one]
    calc
      _ ≤ ‖L‖*2^n*C₀*B := by
        simpa [mul_assoc] using mul_le_of_le_one_left
          (show 0 ≤ ‖L‖*2^n*C₀*B by positivity) hN
      _ ≤ D*B := mul_le_mul_of_nonneg_right
        (show ‖L‖*2^n*C₀ ≤ D from le_max_right C₁ _) hB
  have ⟨hfP,hfA⟩ := hExt hS hV (fun _ hy ↦ hy.1) hB (frozen_symbol hS hV he)
  have weaken {p q : ℝ} {g : TubeQ → ℝ² → ℝ} (hp : p ≤ q) (h : IsSymbol n (C₁*B) p S V g) :
      IsSymbol n (D*B) q S V g := by
    apply Envelope.toSymbol ((Envelope.ofSymbol h).mono ?_)
    intro y hy
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hB)
      (Real.rpow_le_rpow_of_exponent_le (one_le_scale y) hp)
      (Real.rpow_nonneg (scale_pos y).le _) (mul_nonneg hD hB)
  have hfP' : IsSymbol n (D*B) (-1) S V (fun v y ↦ (psi w (f v) y).re) :=
    weaken (by norm_num : (0:ℝ)-3 ≤ -1) hfP
  have hfA' : IsSymbol n (D*B) 0 S V (fun v y ↦ (psi w (f v) y).im) :=
    weaken (by norm_num : (0:ℝ)-1 ≤ 0) hfA
  have hf := hPatch hS (mul_nonneg hD hB) hR hfr hfP' hfA'
  let sm := ε • ContinuousLinearMap.id ℝ ℂ
  have hsm : ‖sm‖ = ε := by
    simp [sm,norm_smul,Real.norm_of_nonneg hε]
  have hBudget : ‖sm‖ * (C₂*(D*B)) ≤ max 0 C₂*D*ε*B := by
    rw [hsm]
    calc
      _ = C₂*(D*ε*B) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans_eq (by ring)
  have H (v : TubeQ) (y : ℝ²) : Complex.I*ε*fderiv ℝ (vortex w) y (e v) = (ε:ℂ)*f v y := by
    unfold f
    ring
  refine ⟨?_,?_,?_⟩
  · exact symbol_congr ((SymbolCalculus.linear sm hS isOpen_ball hf.core).mono le_rfl hBudget)
      (fun p _ ↦ (H p.1 p.2).symm)
  · refine symbol_congr ((SymbolCalculus.linear (ε • ContinuousLinearMap.id ℝ ℝ)
      hS (annulus_open R) hf.phase).mono le_rfl ?_) (fun p _ ↦ ?_)
    · simpa [norm_smul,Real.norm_of_nonneg hε,hsm] using hBudget
    · change ε*(f p.1 p.2/(Complex.I*vortex w p.2)).re =
        ((Complex.I*ε*fderiv ℝ (vortex w) p.2 (e p.1))/(Complex.I*vortex w p.2)).re
      calc
        _ = ((ε:ℂ)*(f p.1 p.2/(Complex.I*vortex w p.2))).re := by simp [Complex.mul_re]
        _ = _ := by rw [H,← mul_div_assoc]
  · refine symbol_congr ((SymbolCalculus.linear (ε • ContinuousLinearMap.id ℝ ℝ)
      hS (annulus_open R) hf.amplitude).mono le_rfl ?_) (fun p _ ↦ ?_)
    · simpa [norm_smul,Real.norm_of_nonneg hε,hsm] using hBudget
    · change ε*(f p.1 p.2/(Complex.I*vortex w p.2)).im =
        ((Complex.I*ε*fderiv ℝ (vortex w) p.2 (e p.1))/(Complex.I*vortex w p.2)).im
      calc
        _ = ((ε:ℂ)*(f p.1 p.2/(Complex.I*vortex w p.2))).im := by simp [Complex.mul_im]
        _ = _ := by rw [H,← mul_div_assoc]

end GPFilament.TubeStep
