/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.FirstApproximationCutoff
public import GPFilament.Inner.FirstApproximationExterior
public import GPFilament.Inner.FirstApproximationWave
public import GPFilament.Approximation.SlowSourceTime
public import GPFilament.Approximation.FarResidualTime
import GPFilament.Approximation.CurveStepBounds

/-! # All-order wave estimates for one cutoff and one source -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.FirstApproximation

open PhaseKernel CurveStep FarSource SlowExterior

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def fastAmplitude (L T ε ϱ : ℝ) (γ : ℝ → ℝ → ℝ³) (ζ : FarSource.Field) : FarSource.Field :=
  fastTime (FarResidual.scale ε) (cutAmplitude (2/3*ϱ) L T ε γ ζ)

def fastSource (L T ε ϱ : ℝ) (γ : ℝ → ℝ → ℝ³) (ζ : FarSource.Field) : FarSource.Field :=
  fastTime (FarResidual.scale ε) (cutWaveSource (2/3*ϱ) L T ε γ ζ)

set_option maxHeartbeats 1300000 in
theorem wave_estimates {L m₀ : ℝ} (hL : 0 < L) (hm₀ : 0 < m₀) (M : ℕ → ℝ) :
    ∃ d > 0, (∀ {ϱ T : ℝ} {γ e₁ e₂ : ℝ → ℝ → ℝ³} {lam : ℝ → ℝ},
      0 < ϱ → ϱ ≤ d → 0 < T → IsTubeFamily L 3 M m₀ (Icc 0 T) lam γ e₁ e₂ →
      ∃ ζ, IsWaveCutoff L T ϱ γ e₁ e₂ ζ) ∧
    ∀ {ϱ : ℝ}, 0 < ϱ → ϱ ≤ d → ∀ n : ℕ, ∃ C ≥ 1,
      ∀ {T ε G : ℝ} {γ e₁ e₂ : ℝ → ℝ → ℝ³} {lam : ℝ → ℝ} {A : ℝ³} {ζ : FarSource.Field},
        0 < T → 0 < ε → ε ≤ 1/2 → 1 ≤ G → |Real.log ε| ≤ G →
        let c := FarResidual.scale ε
        let T' := T/c
        Real.log (2+T') ≤ G →
        (∀ j, IsTubeFamily L j M m₀ (Icc 0 T) lam γ e₁ e₂) →
        (∀ t ∈ Icc 0 T, vectorArea L (γ · t) = A) →
        IsWaveCutoff L T ϱ γ e₁ e₂ ζ →
        let H := fastAmplitude L T ε ϱ γ ζ
        let F := fastSource L T ε ϱ γ ζ
        let w := fun x : ℝ³ ↦ (Wave.bracket x)⁻¹
        let D := ε^2*(C*G^3)
        Cubic T' n D H ∧ Cubic T' (n+1) D F ∧
        Weighted T' (n+1) D w (kirchhoff F) ∧ Weighted T' n D w (waveAmplitude ε T' H F) := by
  obtain ⟨d,hd,hCut⟩ := wave_cutoff hL hm₀ M
  refine ⟨d,hd,?_ ,?_⟩
  · intro ϱ T γ e₁ e₂ lam hϱ hϱd hT hG
    obtain ⟨_,_,h⟩ := hCut hϱ hϱd 0
    obtain ⟨ζ,hζ,_,_⟩ := h hT hG
    exact ⟨ζ,hζ⟩
  · intro ϱ hϱ hϱd n
    obtain ⟨Z,hZ,hCut'⟩ := hCut hϱ hϱd (n+2)
    let B := max 2 (orderBound M (n+3))
    have hB : 2 ≤ B := le_max_left _ _
    have hσ : 0 < 2/3*ϱ := by positivity
    obtain ⟨S,hS,hSrc⟩ := cubic_cut_source hL hσ hB hZ (n+1)
    obtain ⟨P,hP,hWave⟩ := wave_factors n
    let C := 1+S+P*S
    have hC : 1 ≤ C := by dsimp [C]; nlinarith [mul_nonneg hP hS]
    refine ⟨C,hC,?_⟩
    intro T ε G γ e₁ e₂ lam A ζ hT hε hε₁ hG hl c T' hLog hGeo harea hζ H F w D
    have hG₀ : 0 ≤ G := by linarith
    have hG₁ : G ≤ G^3 := by
      simpa only [pow_one] using pow_le_pow_right₀ hG (by decide : 1 ≤ 3)
    have hG₂ : G^2 ≤ G^3 := pow_le_pow_right₀ hG (by decide)
    have hεlt : ε < 1 := by linarith
    have hc := FarResidual.scale_pos hε hεlt
    have hc₁ : c ≤ 1 := (SlowExterior.fast_factor hε hε₁).2
    have hT' : 0 < T' := div_pos hT hc
    obtain ⟨ζ',hζ',hZ',hRad⟩ := hCut' hT (hGeo (n+5))
    have hper (t : ℝ) (ht : t ∈ Icc 0 T) := ((hGeo 0).periodic t ht).1
    have he := hζ.eqOn hL hζ' (hGeo 0).framed hper hRad
    have hz : Bounded T (n+2) Z ζ := hZ'.congr (fun x t ht ↦ he (x := (x,t)) ⟨mem_univ _,ht⟩)
    have hγ : JetBound (n+3) ((univ : Set ℝ) ×ˢ Icc 0 T) (uncurry γ) B :=
      (family_orderBound (hGeo (n+3)).curve).mono (le_max_right _ _)
    obtain ⟨hH,hF⟩ := hSrc (ε := ε) hT hG hl hγ hper harea hz
    have hH' : Cubic T' (n+2) (S*G*ε^2) H := weighted_time hT hc hc₁ hH
    have hF' : Cubic T' (n+1) (S*G^2*ε^2) F := weighted_time hT hc hc₁ hF
    obtain ⟨ha,hb⟩ := hWave hT' hε hεlt.le hF' (hH'.mono (by omega) le_rfl Wave.weight_nonneg)
    have hLog₀ : 0 ≤ Real.log (2+T') := Real.log_nonneg (by linarith)
    have hw (x : ℝ³) : 0 ≤ w x := inv_nonneg.mpr (Wave.bracket_pos x).le
    have hSC : S ≤ C := by dsimp [C]; nlinarith [mul_nonneg hP hS]
    have hD₁ : S*G*ε^2 ≤ D := by dsimp [D]; rw [mul_comm (ε^2)]; gcongr
    have hD₂ : S*G^2*ε^2 ≤ D := by dsimp [D]; rw [mul_comm (ε^2)]; gcongr
    have hD₃ : S*G*ε^2 + P*(S*G^2*ε^2)*Real.log (2+T') ≤ D := by
      calc
        _ ≤ S*G^3*ε^2 + P*(S*G^2*ε^2)*G := by gcongr
        _ ≤ _ := by dsimp [D,C]; nlinarith [show 0 ≤ ε^2*G^3 by positivity]
    exact ⟨hH'.mono (by omega) hD₁ Wave.weight_nonneg,hF'.mono le_rfl hD₂ Wave.weight_nonneg,
      ha.mono le_rfl ((le_add_of_nonneg_left (by positivity)).trans hD₃) hw,
      hb.mono le_rfl hD₃ hw⟩

end GPFilament.FirstApproximation
