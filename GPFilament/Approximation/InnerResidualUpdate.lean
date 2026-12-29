/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerResidualTime
public import GPFilament.Approximation.Update
public import GPFilament.Approximation.WaveResidualBackground

/-! # The correction estimate in the small-background regime -/

@[expose] public noncomputable section

open Set Metric Function

namespace GPFilament.InnerField

open ProfileUpdate WaveResidual

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem stageScale_of_larger {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : Set P} {G H ε R : ℝ} (h : IsStageScale G ε R K) (hGH : G ≤ H) (hεH : ε*H ≤ 1) :
    IsStageScale H ε R K := by
  obtain ⟨hG,hε,_,hR,hεR,hAnn,hlog⟩ := h.scales
  refine ⟨h.convex,h.unique,⟨hG.trans hGH,hε,hεH,hR,hεR.trans hGH,?_,hlog.trans hGH⟩⟩
  exact hAnn.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGH hε.le)
    (show 0 ≤ R by linarith))

theorem smallOperator_withoutTime {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : Set P} {G ε R : ℝ} {n : ℕ} {T : TubeCoefficients P}
    (h : IsSmallOperator n G ε K R T) : IsSmallOperator n G ε K R (withoutTime T) := by
  have he : 0 ≤ ε := by linarith [h.time.1,abs_nonneg T.σ]
  refine ⟨⟨?_,h.time.2⟩,h.along,h.mixed,h.normal,h.params,h.drift⟩
  simpa [withoutTime] using mul_nonneg (by norm_num : (0:ℝ) ≤ 2) he

theorem background_zero {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {w : ℝ → ℝ} {K : Set P} {G ε R : ℝ} {n : ℕ} {κ Ξ : Family P}
    (h : IsSmallBackground w n G ε K R κ Ξ) (hB : 0 ≤ ε*G) :
    IsSmallBackground w n G ε K R κ 0 :=
  ⟨h.smooth,h.modulus,h.normal,h.along,h.param,field_zero_symbol w hB (univ ×ˢ K)⟩

theorem correction_update_withoutTime {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    ∃ (N q : ℕ) (C : ℝ), ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
      {K : Set P} {G H ε R B : ℝ} {T : TubeCoefficients P} {κ Ξ : Family P},
      IsStageScale G ε R K → G ≤ H → ε*H ≤ 1 → IsSmallOperator N H ε K R T →
      IsSmallBackground w N H ε K R κ Ξ → 0 ≤ B →
      IsFieldSymbol w N B (-1) (-1) (uSet K) R Ξ →
      IsFieldSymbol w n (C*H^q*ε*B) (-2) (-2) (uSet K) R
        (fun v y ↦ stageResidual w (withoutTime T) K κ Ξ v y -
          stageResidual w (withoutTime T) K κ 0 v y - GLSolvability.linearizedOp w (Ξ v) y) := by
  obtain ⟨N,q,C,h⟩ := profile_update hw (-1) (-1) (-2) (-2) n
  refine ⟨N,q,C,?_⟩
  intro P hP hP' K G H ε R B T κ Ξ hs hGH hεH hT hBg hB hΞ
  have hS := stageScale_of_larger hs hGH hεH
  have hH : 0 ≤ ε*H := mul_nonneg hS.scales.2.1.le (zero_le_one.trans hS.scales.1)
  have he : (fun v y ↦ (0 : Family P) v y + Ξ v y) = Ξ := by funext v y; simp
  have H' := h hS (smallOperator_withoutTime hT) (background_zero hBg hH)
    hB hBg.correction hΞ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl)
  rw [he] at H'
  exact H'

theorem small_background_mono {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {w : ℝ → ℝ} {K : Set P} {G H ε R : ℝ} {n N : ℕ} {κ Ξ : Family P}
    (hn : n ≤ N) (hGH : G ≤ H) (hε : 0 ≤ ε) (h : IsSmallBackground w N G ε K R κ Ξ) :
    IsSmallBackground w n H ε K R κ Ξ := by
  have ha := mul_le_mul_of_nonneg_left hGH hε
  exact ⟨h.smooth,h.modulus.mono hn ha,fun j ↦ (h.normal j).mono hn ha,h.along.mono hn hGH,
    fun u hu ↦ (h.param u hu).mono hn hGH,
    ⟨h.correction.core.mono hn ha,h.correction.phase.mono hn ha,h.correction.amplitude.mono hn ha⟩⟩

theorem small_operator_mono {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : Set P} {G H ε R : ℝ} {n N : ℕ} {T : TubeCoefficients P}
    (hn : n ≤ N) (hGH : G ≤ H) (hε : 0 ≤ ε) (h : IsSmallOperator N G ε K R T) :
    IsSmallOperator n H ε K R T := by
  have h₁ := mul_le_mul_of_nonneg_left hGH hε
  have h₂ := mul_le_mul_of_nonneg_left hGH (sq_nonneg ε)
  exact ⟨h.time,h.along.mono hn h₂,fun j ↦ (h.mixed j).mono hn h₂,fun j k ↦ (h.normal j k).mono hn h₂,
    fun j ↦ (h.params j).mono hn h₂,fun j ↦ (h.drift j).mono hn h₁⟩

end GPFilament.InnerField
