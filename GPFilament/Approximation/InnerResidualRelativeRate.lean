/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerFieldExteriorSymbol
public import GPFilament.Approximation.InnerResidualDefect
public import GPFilament.Approximation.TubeOperatorData
public import GPFilament.Phase.IntegratedRest
public import GPFilament.Phase.Residual
public import GPFilament.Inner.PhaseRateNormal

/-! # The exterior relative rate after the moving pole is removed -/

@[expose] public noncomputable section

open Set Metric Function
open scoped InnerProductSpace Matrix

namespace GPFilament.InnerField

open PhaseKernel SymbolCalculus WaveResidual ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem relativeRate_decomposition {L lam : ℝ} {c e₁ e₂ X : ℝ → ℝ³}
    (s : ℝ) (z : ℝ²) :
    relativeRate L c e₁ e₂ X s z =
      (loopPhaseRate L c X (tubePoint c e₁ e₂ s z) - phaseRateMain lam c e₁ e₂ X s z) +
        (⟪normalComponents e₁ e₂ s (X s),rotPlane (normalCurvature lam c e₁ e₂ s)⟫_ℝ/2) * Real.log ‖z‖ := by
  unfold relativeRate phaseRateMain normalComponents
  ring

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem relativeRate_exterior_symbol (n : ℕ) {ρ : ℝ} (hρ₁ : ρ ≤ 1) :
    ∃ B ≥ 0, ∀ {ε C R G A : ℝ} {L : ℝ} {K : Set P} {lam : P → ℝ}
      {γ e₁ e₂ X : ℝ → P → ℝ³}, UniqueDiffOn ℝ K → 0 < ε → ε*R ≤ ρ → 1 ≤ G →
      |Real.log ε| ≤ G → 0 ≤ A →
      JetBound n (univ ×ˢ K) (fun v ↦
        ⟪normalComponents (e₁ · v.2) (e₂ · v.2) v.1 (X v.1 v.2),
          rotPlane (normalCurvature (lam v.2) (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1)⟫_ℝ/2) A →
      IsTubeSymbol n C ρ 0 0 K (fun s v z ↦
        loopPhaseRate L (γ · v) (X · v) (tubePoint (γ · v) (e₁ · v) (e₂ · v) s z) -
          phaseRateMain (lam v) (γ · v) (e₁ · v) (e₂ · v) (X · v) s z) →
      IsSymbol n (B*(A+max 0 C)*G) 0 (univ ×ˢ K) (exteriorDisc R)
        (fun v y ↦ relativeRate L (γ · v.2) (e₁ · v.2) (e₂ · v.2) (X · v.2) v.1 (ε • y)) := by
  obtain ⟨J,hJ⟩ := PhaseRate.log_symbol (Q := P) n hρ₁
  let L' : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  let B₀ := ‖L'‖*(2:ℝ)^n*((6:ℝ)^n*max 0 J*3)
  let B := max B₀ ((6:ℝ)^n)
  have hB₀ : 0 ≤ B₀ := by unfold B₀; positivity
  have hB : 0 ≤ B := hB₀.trans (le_max_left _ _)
  refine ⟨B,hB,?_⟩
  intro ε C R G A L K lam γ e₁ e₂ X hK hε hεR hG hlog hA hCoeff hRest
  let S : Set (ℝ × P) := univ ×ˢ K
  let V := exteriorDisc R
  let coeff (v : ℝ × P) : ℝ :=
    ⟪normalComponents (e₁ · v.2) (e₂ · v.2) v.1 (X v.1 v.2),
      rotPlane (normalCurvature (lam v.2) (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1)⟫_ℝ/2
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hK
  have hV := exteriorDisc_open R
  have h₁ := exterior_tube_symbol hK hε hεR hρ₁ hG hlog hRest
  have h₂ := exterior_tube_symbol (K := K) hK hε hεR hρ₁ hG hlog hJ
  have hLog : Envelope n S V (fun _ y ↦ Real.log ‖ε • y‖) (fun _ ↦ ((6:ℝ)^n*max 0 J*3)*G) :=
    (Envelope.ofSymbol h₂).mono (by intro y hy; norm_num)
  have hRest' : IsSymbol n ((6:ℝ)^n*max 0 C) 0 S V (fun v y ↦
      loopPhaseRate L (γ · v.2) (X · v.2) (tubePoint (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 (ε • y)) -
        phaseRateMain (lam v.2) (γ · v.2) (e₁ · v.2) (e₂ · v.2) (X · v.2) v.1 (ε • y)) := by simpa using h₁
  have H := (Envelope.ofSymbol hRest').add hS hV
    (Envelope.bilinear hS hV L' (parameter_envelope hS hV hCoeff) hLog)
  refine Envelope.toSymbol ((H.congr (by
    intro z hz
    change _ = relativeRate L (γ · z.1.2) (e₁ · z.1.2) (e₂ · z.1.2) (X · z.1.2) z.1.1 (ε • z.2)
    exact (relativeRate_decomposition (lam := lam z.1.2) z.1.1 (ε • z.2)).symm)).mono (by
      intro y hy
      rw [Real.rpow_zero,mul_one]
      calc
        _ = (6:ℝ)^n*max 0 C + B₀*A*G := by unfold B₀; ring
        _ ≤ (B*max 0 C)*G + B*A*G := by
          exact add_le_add
            (le_mul_of_one_le_right (by positivity) hG |>.trans
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (le_max_left _ _)) (by linarith)))
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hA) (by linarith))
        _ = _ := by ring))

theorem stage_relativeRate_exterior_symbol {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M : ℕ → ℝ) :
    ∃ d > 0, ∀ n : ℕ, ∃ B ≥ 0, ∀ {K : Set (ℝ × P)} {lam : ℝ × P → ℝ}
      {γ e₁ e₂ : ℝ → ℝ × P → ℝ³} {ε R G a : ℝ},
      Convex ℝ K → UniqueDiffOn ℝ K → IsTubeFamily L (n+5) M m K lam γ e₁ e₂ →
      IsBoundedFamily (n+5) M K (TubeOperator.timeVelocity a K γ) →
      0 < ε → ε*R ≤ d → 1 ≤ G → |Real.log ε| ≤ G →
      IsSymbol n (B*G) 0 (univ ×ˢ K) (exteriorDisc R)
        (fun v y ↦ relativeRate L (γ · v.2) (e₁ · v.2) (e₂ · v.2)
          (TubeOperator.timeVelocity a K γ · v.2) v.1 (ε • y)) := by
  let _ : Fact (0 < L) := ⟨hL⟩
  obtain ⟨d,hd,hTime⟩ := phase_time_expansion (P := ℝ × P) hL hm M
  let ρ := min 1 d
  refine ⟨ρ,lt_min zero_lt_one hd,?_⟩
  intro n
  obtain ⟨C,hTime⟩ := hTime n
  obtain ⟨A,hA,hJet⟩ := boundedFamily_jetBound (H := ℝ × P) (E := ℝ³) (n+5) M
  obtain ⟨D,hD,hFrame⟩ := frame_bounds (P := ℝ × P) (L := L) hm n M
  obtain ⟨E,hE,hRate⟩ := relativeRate_exterior_symbol (P := ℝ × P) n (min_le_left (1:ℝ) d)
  let I : ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ := innerSL ℝ
  let J : ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ := innerSL ℝ
  let N : ℝ × ℝ →L[ℝ] ℝ² :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap ∘L
      (LinearEquiv.finTwoArrow ℝ ℝ).symm.toContinuousLinearMap
  let N₀ := ‖N‖*‖I‖*(2:ℝ)^n*A^2
  let B₀ := (1/2:ℝ)*(‖J‖*(2:ℝ)^n*N₀*(‖rotation‖*D))
  have hN₀ : 0 ≤ N₀ := by unfold N₀; positivity
  have hB₀ : 0 ≤ B₀ := by unfold B₀; positivity
  refine ⟨E*(B₀+max 0 C),by positivity,?_⟩
  intro K lam γ e₁ e₂ ε R G a hK hKu hTube hX hε hεR hG hLog
  let S : Set (ℝ × (ℝ × P)) := univ ×ˢ K
  let X := TubeOperator.timeVelocity a K γ
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hKu
  have hXper (v : ℝ × P) (hv : v ∈ K) : Periodic (X · v) L :=
    fun s ↦ TubeOperator.timeVelocity_periodic (fun q hq ↦ (hTube.periodic q hq).1) s hv
  have hRest := (hTime hK hKu hTube hX hXper).shrink (min_le_right (1:ℝ) d)
  have he {f : ℝ → ℝ × P → ℝ³} (hf : IsBoundedFamily (n+5) M K f) :=
    (hJet hf).of_le_order (show n ≤ n+5 by omega)
  have H := normalComponents_jetBound n hS (he hX) (he hTube.fst) (he hTube.snd)
  have H' := (hFrame hK hKu (PhaseKernel.IsTubeFamily.of_le hTube (by omega)) hε hG hLog).1
  let U : ℝ →L[ℝ] ℝ := (1/2:ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hU : ‖U‖ = 1/2 := by simp [U,norm_smul]
  have hN' := ((H.bilinear J (H'.clm rotation hS) hS).clm U hS)
  refine hRate hKu hε hεR hG hLog hB₀ ?_ hRest
  refine (hN'.congr (fun v hv ↦ ?_)).mono ?_
  · change ⟪normalComponents (e₁ · v.2) (e₂ · v.2) v.1 (X v.1 v.2),
      rotPlane (frameCurvature lam γ e₁ e₂ v)⟫_ℝ/2 =
      (1/2:ℝ)*⟪normalComponents (e₁ · v.2) (e₂ · v.2) v.1 (X v.1 v.2),
        rotation (frameCurvature lam γ e₁ e₂ v)⟫_ℝ
    rw [show rotation (frameCurvature lam γ e₁ e₂ v) = rotPlane (frameCurvature lam γ e₁ e₂ v) from rfl]
    ring
  · rw [hU]

end GPFilament.InnerField
