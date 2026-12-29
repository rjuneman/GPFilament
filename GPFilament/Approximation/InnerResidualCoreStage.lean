/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerResidualCoreSymbols
public import GPFilament.Approximation.InnerFieldCorePhase
public import GPFilament.Approximation.InnerFieldLeadingPhase
public import GPFilament.Approximation.InnerResidualVortexDrift

/-! # The uncorrected core estimate for the actual inner phase -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.InnerField

open WaveResidual ProfileUpdate SymbolCalculus PhaseKernel LeadingProfile

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem uncorrected_core_from_phase {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) (C : ℝ) :
    ∃ B ≥ 0, ∀ {K : Set P} {L ε R G A H ρ : ℝ}
      {γ e₁ e₂ : ℝ → P → ℝ³} {lam : P → ℝ}
      {Φ : ℝ → P → ℝ² → ℝ} {β : ℝ → P → ℝ}
      {T : TubeCoefficients P} {Ξ f : Family P},
      0 < L → UniqueDiffOn ℝ K → 0 < ε → ε ≤ 1/2 → 20 ≤ R →
      ε*R ≤ min 1 ρ → 1 ≤ G → |Real.log ε| ≤ G → 0 ≤ A → B*G ≤ H → 1 ≤ H →
      (∀ v ∈ K, 0 < lam v) →
      let k := frameCurvature lam γ e₁ e₂
      let b := frameDrift L ε lam γ e₁ e₂
      let κ := innerExponent w ε R Φ β
      JetBound (n+2) (uSet K) k A → JetBound (n+2) (uSet K) b (A*G) →
      IsTubeSymbol (n+2) C ρ 2 1 K
        (fun s v z ↦ Φ s v z-β s v-phaseJet L (lam v) (γ · v) (e₁ · v) (e₂ · v) s z) →
      IsSmallOperator n H ε K R T → IsSmallBackground w (n+1) H ε K R κ Ξ →
      IsSymbol n (ε^2*H^2) 0 (uSet K) (ball 0 5)
        (fun v y ↦ Complex.I*T.σ*D K T.τ .time κ v y) →
      IsSymbol n (ε^2*H) 0 (uSet K) (ball 0 5) (opError T K (vortexFamily w) - f) →
      let p (v : ℝ × P) (y : ℝ²) := ε*leadingPhase (k v) (b v) y
      let J := 36 * max 1 ‖Complex.ofRealCLM‖ * H
      IsSymbol n ((1+28*(8:ℝ)^n+20*(4:ℝ)^n+8*(2:ℝ)^n)*ε^2*J^4)
        0 (uSet K) (ball 0 5) (fun v y ↦ stageResidual w T K κ 0 v y -
          GLSolvability.linearizedOp w (fun z ↦ Complex.I * (p v z : ℂ)*vortex w z) y - f v y) := by
  obtain ⟨B,hB,hRem⟩ := core_phase_remainder (P := P) (n+2) C
  obtain ⟨J,hJ,hLead⟩ := leadingPhase_symbol (P := P) (n+2)
  obtain ⟨W,hW,hW'⟩ := core_fixed_symbol (Q := ℝ × P) hw.toGL.contDiff_vortex (n+1)
  let A₀ := max B W
  have hA₀ : 0 ≤ A₀ := hB.trans (le_max_left _ _)
  refine ⟨A₀,hA₀,?_⟩
  intro K L ε R G A H ρ γ e₁ e₂ lam Φ β T Ξ f hL hK hε hε' hR hρ hG hLog hA hH hH₁ hLam
  dsimp only
  intro hk hb hRest hT hBg hTime hDrift
  let k := frameCurvature lam γ e₁ e₂
  let b := frameDrift L ε lam γ e₁ e₂
  let κ := innerExponent w ε R Φ β
  let r (v : ℝ × P) (y : ℝ²) := Complex.I * ((phaseCutoff y*(Φ v.1 v.2 (ε • y)-β v.1 v.2 -
    phaseJet L (lam v.2) (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 (ε • y)) : ℝ) : ℂ)
  let p (v : ℝ × P) (y : ℝ²) := ε*leadingPhase (k v) (b v) y
  let S := uSet K
  let V := ball (0:ℝ²) 5
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hK
  have hV : IsOpen V := isOpen_ball
  have hRR : 5 ≤ R := by linarith
  have hr : IsSymbol (n+2) (ε^2*H) 0 S V r := by
    refine (hRem hK hε hR hρ hG hLog hRest).mono le_rfl ?_
    have hBG : B*G ≤ H := (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)).trans hH
    calc
      _ = ε^2*(B*G) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hBG (sq_nonneg _)
  have he (v : ℝ × P) (hv : v ∈ S) (y : ℝ²) (hy : y ∈ V) :
      κ v y = Complex.I*(β v.1 v.2 : ℂ)+Complex.I*(p v y : ℂ)+r v y :=
    core_exponent_split (L := L) (lam := lam) (γ := γ) (e₁ := e₁) (e₂ := e₂) hε hR
      (mul_pos hL (hLam v.2 hv.2)).ne' hy
  have ⟨h₁,h₂⟩ := core_normal_remainder hK hT.time.2 (show 0 ≤ ε^2*H by positivity) hr he
  have hP := hLead hK hε hR (hρ.trans (min_le_left _ _)) hG hLog hA hk hb
  have hP' : Smooth K V (fun v y ↦ Complex.I * (p v y : ℂ)) :=
    (Complex.I • Complex.ofRealCLM : ℝ →L[ℝ] ℂ).contDiff.comp_contDiffOn
      (hP.smooth.mono (prod_mono_right (ball_subset_ball hRR)))
  have hp₂ (v : ℝ × P) (hv : v ∈ S) (y : ℝ²) (hy : y ∈ V) : ContDiffAt ℝ 2 (p v) y := by
    have H := hP.smooth.comp (show ContDiffOn ℝ ∞ (fun z : ℝ² ↦ (v,z)) V by fun_prop)
      (fun z hz ↦ show (v,z) ∈ S ×ˢ ball 0 R from ⟨hv,ball_subset_ball hRR hz⟩)
    exact (H y hy).contDiffAt (hV.mem_nhds hy) |>.of_le (by simp)
  have hIm (v : ℝ × P) (hv : v ∈ S) (y : ℝ²) (hy : y ∈ V) : (κ v y).re = 0 := by
    have hc := Matching.cutoff_one (show 0 < R/2 by linarith)
      (show ‖y‖ ≤ 7/8*(R/2) by linarith [mem_ball_zero_iff.mp hy])
    simp [κ,innerExponent,hc,Complex.mul_re]
  have hWH : W ≤ H := (le_mul_of_one_le_right hW hG).trans
    ((mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)).trans hH)
  have hW'' : IsSymbol (n+1) H 0 S V (vortexFamily w) := (hW' hS).mono le_rfl hWH
  have hDW (j : Direction) : IsSymbol n H 0 S V (D K T.τ j (vortexFamily w)) := by
    have H' := core_forget_order (show 0 ≤ H by linarith)
      (directional_symbol hK hV (show 0 ≤ H by linarith) hT.time.2 hW'' j)
    rw [max_eq_right (sub_nonpos.mpr (Nat.cast_nonneg _)),Real.rpow_zero,mul_one] at H'
    exact H'
  exact uncorrected_core_from_stage hw hK hRR hε (by linarith) hH₁ hT hBg hP' hp₂ hIm h₁
    (fun j ↦ h₂ j j) hTime (hW''.mono (Nat.le_succ n) le_rfl) hDW hDrift

end GPFilament.InnerField
