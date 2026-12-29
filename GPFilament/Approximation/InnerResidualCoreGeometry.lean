/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerResidualCoreStage
public import GPFilament.Approximation.InnerResidualCoreTime
public import GPFilament.Approximation.InnerResidualTubeModel
public import GPFilament.Approximation.InnerResidualCoreAssembly
public import GPFilament.Approximation.InnerResidualMoments
public import GPFilament.Phase.IntegratedRest

/-! # The uncorrected core estimate for a family of curves and the stage operator -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.InnerField

open WaveResidual ProfileUpdate SymbolCalculus PhaseKernel LeadingProfile TubeOperator

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem uncorrected_core_geometry {w : ℝ → ℝ} (hw : IsVortexProfile w) {L m : ℝ} [Fact (0 < L)]
    (hm : 0 < m) (M : ℕ → ℝ) (n : ℕ) {A J C C₁ : ℝ} (hJ : 0 ≤ J) :
    ∃ B ≥ 0, ∀ {K : Set (ℝ × P)} {ε R G H F a ρ : ℝ}
      {γ e₁ e₂ : ℝ → ℝ × P → ℝ³} {lam : ℝ × P → ℝ}
      {Φ : ℝ → ℝ × P → ℝ² → ℝ} {β : ℝ → ℝ × P → ℝ} {Ξ : Family (ℝ × P)},
      Convex ℝ K → UniqueDiffOn ℝ K → 0 < ε → ε ≤ 1/2 → 20 ≤ R →
      ε*R ≤ min 1 ρ → ρ ≤ 1 → 1 ≤ G → |Real.log ε| ≤ G → 0 ≤ F → 1 ≤ H → B*G ≤ H →
      G ≤ H → F ≤ H → B*G^2 + B*F*G^2 ≤ H^2 →
      (a = 1 ∨ a = ε * |Real.log ε| / √2) →
      IsTubeFamily L (n+6) M m K lam γ e₁ e₂ →
      ContDiffOn ℝ ∞ (uncurry β) (uSet K) →
      IsTubeSymbol (n+2) C ρ 2 1 K
        (fun s v z ↦ Φ s v z-β s v-phaseJet L (lam v) (γ · v) (e₁ · v) (e₂ · v) s z) →
      IsTubeSymbol n C₁ ρ 0 1 K
        (fun s v z ↦ a⁻¹ * fderivWithin ℝ (Φ s · z) K v (1,0)) →
      let u := sample a K γ e₁ e₂
      let T := coefficients ε a u
      let κ := innerExponent w ε R Φ β
      JetBound n (uSet K) u A →
      (∀ v ∈ uSet K, m ≤ ‖tangent (u v)‖) →
      (∀ v ∈ uSet K, ∀ y ∈ ball (0:ℝ²) R, 1/2 ≤ factor (u v) (ε • y)) →
      IsSmallOperator n (J*G) ε K R T → IsSmallOperator n H ε K R T →
      IsSmallBackground w (n+1) H ε K R κ Ξ →
      IsSymbol (n+1) (ε*F*G) 1 (uSet K) (ball 0 R)
        (fun v y ↦ phaseCutoff y*(Φ v.1 v.2 (ε • y)-β v.1 v.2)) →
      let p (v : ℝ × (ℝ × P)) (y : ℝ²) :=
        ε*leadingPhase (frameCurvature lam γ e₁ e₂ v) (frameDrift L ε lam γ e₁ e₂ v) y
      let drift (v : ℝ × (ℝ × P)) (y : ℝ²) :=
        -(ε:ℂ)*fderiv ℝ (vortex w) y (frameCurvature lam γ e₁ e₂ v) -
          Complex.I*ε*fderiv ℝ (vortex w) y (|Real.log ε| •
            normalComponents (e₁ · v.2) (e₂ · v.2) v.1 (timeVelocity a K γ v.1 v.2))
      let D := 36 * max 1 ‖Complex.ofRealCLM‖ * H
      IsSymbol n ((1+28*(8:ℝ)^n+20*(4:ℝ)^n+8*(2:ℝ)^n)*ε^2*D^4) 0 (uSet K) (ball 0 5)
        (fun v y ↦ stageResidual w T K κ 0 v y -
          GLSolvability.linearizedOp w (fun z ↦ Complex.I * (p v z : ℂ)*vortex w z) y - drift v y) := by
  obtain ⟨B,hB,hPhase⟩ := uncorrected_core_from_phase (P := ℝ × P) hw n C
  obtain ⟨D,hD,hDrift⟩ := vortex_opError_drift_symbol (P := P) hw (A := A) hm n
  obtain ⟨E,hE,hFrame⟩ := frame_bounds (P := ℝ × P) (L := L) hm (n+2) M
  let c := (6:ℝ)^n*max 0 C₁*3
  let Q := max (max B (D*(J+1))) (‖Complex.ofRealCLM‖*(c+24))
  have hc : 0 ≤ c := by unfold c; positivity
  have hQ : 0 ≤ Q := hB.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨Q,hQ,?_⟩
  intro K ε R G H F a ρ γ e₁ e₂ lam Φ β Ξ hK hKu hε hε' hR hρ hρ₁ hG hLog hF hH hQG _hGH _hFH hTimeRate
    ha hTube hβ hRest hRate
  dsimp only
  intro hu ht hf hT' hT hBg hPhi
  let S := uSet K
  let V := ball (0:ℝ²) 5
  let u := sample a K γ e₁ e₂
  let T := coefficients ε a u
  let κ := innerExponent w ε R Φ β
  let d (v : ℝ × (ℝ × P)) (y : ℝ²) :=
    -(ε:ℂ)*fderiv ℝ (vortex w) y (frameCurvature lam γ e₁ e₂ v) -
      Complex.I*ε*fderiv ℝ (vortex w) y (|Real.log ε| •
        normalComponents (e₁ · v.2) (e₂ · v.2) v.1 (timeVelocity a K γ v.1 v.2))
  have hεR := hρ.trans (min_le_left _ _)
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hKu
  obtain ⟨ha₀,hτ,hσ⟩ := model_time_scale hε hε' ha u
  have htime := inner_core_time_bound (w := w) hKu hε hε' ha₀ hR (hρ.trans (min_le_right _ _)) hρ₁ hG hLog hF ha
    hβ hPhi hRate hT.time.1 hσ
  have htime' : IsSymbol n (ε^2*H^2) 0 S V (fun v y ↦ Complex.I*T.σ*ProfileUpdate.D K T.τ .time κ v y) := by
    change IsSymbol n (ε^2*H^2) 0 S V (fun v y ↦ Complex.I*T.σ*paramDeriv K T.τ κ v y)
    rw [hτ]
    refine htime.mono le_rfl ?_
    have hQ' : ‖Complex.ofRealCLM‖*(c+24) ≤ Q := le_max_right _ _
    have hC : ‖Complex.ofRealCLM‖*c ≤ Q :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num)) (norm_nonneg _)).trans hQ'
    have h24 : ‖Complex.ofRealCLM‖*24 ≤ Q :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hc) (norm_nonneg _)).trans hQ'
    calc
      _ ≤ ‖Complex.ofRealCLM‖ * ((c+12*F)*G^2+12*F*G^2)*ε^2 := by
        have hg₂ : G ≤ G^2 := le_self_pow₀ hG (by norm_num)
        unfold c
        gcongr
      _ = (‖Complex.ofRealCLM‖*c*G^2 + ‖Complex.ofRealCLM‖*24*F*G^2)*ε^2 := by ring
      _ ≤ (Q*G^2+Q*F*G^2)*ε^2 := by gcongr
      _ ≤ H^2*ε^2 := mul_le_mul_of_nonneg_right hTimeRate (sq_nonneg _)
      _ = _ := by ring
  have hd := hDrift hKu hu hε hε' hεR hR hG hLog hJ ht hf hT'
  have hd' : IsSymbol n (ε^2*H) 0 S V (opError T K (vortexFamily w) - d) := by
    refine symbol_congr (hd.mono le_rfl ?_) ?_
    · have hD' : D*(J+1) ≤ Q := (le_max_right _ _).trans (le_max_left _ _)
      calc
        _ = ε^2*(D*(J+1)*G) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right hD' hG₀).trans hQG) (sq_nonneg _)
    · intro z hz
      have ⟨hk,hX⟩ := sample_frame_drift (a := a) hTube hz.1
      simp only [uncurry,Pi.sub_apply,d]
      simp only [hk,hX]
      ring
  obtain ⟨hk,hb⟩ := hFrame hK hKu hTube hε hG hLog
  exact hPhase Fact.out hKu hε hε' hR hρ hG hLog hE
    ((mul_le_mul_of_nonneg_right ((le_max_left B _).trans (le_max_left _ _)) hG₀).trans hQG) hH
    (fun v hv ↦ (hTube.framed v hv).pos) hk hb hRest hT hBg htime' hd'

end GPFilament.InnerField
