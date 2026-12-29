/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.TubeStepResidual
public import GPFilament.Approximation.TubeStepWave

/-! # The inserted wave expressed by the old tube operator -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.TubeStep

open SymbolCalculus PhaseKernel ProfileUpdate WaveResidual InnerField TubeComparison

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × (ℝ × Unit)

set_option maxHeartbeats 1500000 in
theorem wave_operator {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T c m ε R G B : ℝ}
    (hL : 0 < L) (hm : 0 < m) (hc : 0 < c) (hT : 0 < T) (hε : 0 < ε) (hR : 5 ≤ R)
    {k n : ℕ} {M : ℕ → ℝ} {lam : ℝ × Unit → ℝ}
    {γ e₁ e₂ : ℝ → ℝ × Unit → ℝ³}
    (hf : IsTubeFamily L (k+3) M m (tubeTimes T) lam γ e₁ e₂)
    (hR₀ : ε*R ≤ m^2/(4*(m^2+|M 2|))) {U : ℝ³ → ℝ → ℂ} {a b : ℝ³ → ℝ → ℝ}
    (hU : ContDiffOn ℝ ∞ (uncurry U) (univ ×ˢ Icc 0 (c*T)))
    (ha : ContDiffOn ℝ ∞ (uncurry a) (univ ×ˢ Icc 0 T))
    (hb : ContDiffOn ℝ ∞ (uncurry b) (univ ×ˢ Icc 0 T))
    {κ₀ κ Ξ : Family (ℝ × Unit)} {op : TubeCoefficients (ℝ × Unit)}
    (hop : IsCurveOperator ε c R T univ γ e₁ e₂ op)
    (hBg : IsSmallBackground w n G ε (tubeTimes T) R κ Ξ)
    (he : ∀ v ∈ uSet (tubeTimes T), ∀ y ∈ ball 0 R,
      U (WaveResidual.pulled ε γ e₁ e₂ (fun x _ ↦ x) v y) (c*v.2.1) =
        Complex.exp (κ₀ v y)*innerFactor w (Ξ v) y)
    (hκ : ∀ v ∈ uSet (tubeTimes T), ∀ y ∈ ball 0 R,
      κ v y = κ₀ v y + (Complex.I*a (WaveResidual.pulled ε γ e₁ e₂ (fun x _ ↦ x) v y) v.2.1 -
        b (WaveResidual.pulled ε γ e₁ e₂ (fun x _ ↦ x) v y) v.2.1))
    (hErr : IsFieldSymbol w n B (-1) 0 (uSet (tubeTimes T)) R
      (fun v y ↦ gpResidual ε (c*T)
        (outerCorrection U (fun x t ↦ a x (t/c)) (fun x t ↦ b x (t/c)))
        (WaveResidual.pulled ε γ e₁ e₂ (fun x _ ↦ x) v y) (c*v.2.1) /
        Complex.exp (κ₀ v y+logPart w (Ξ v) y+
          Complex.I*a (WaveResidual.pulled ε γ e₁ e₂ (fun x _ ↦ x) v y) v.2.1-
            b (WaveResidual.pulled ε γ e₁ e₂ (fun x _ ↦ x) v y) v.2.1) -
        (waveNormal ε γ e₁ e₂ a w v y + waveRadial ε w (fun v ↦ slabRate T a (γ v.1 v.2) v.2.1) v y))) :
    IsFieldSymbol w n B (-1) 0 (uSet (tubeTimes T)) R
      (fun v y ↦ stageResidual w op (tubeTimes T) κ Ξ v y -
        (waveNormal ε γ e₁ e₂ a w v y + waveRadial ε w (fun v ↦ slabRate T a (γ v.1 v.2) v.2.1) v y)) := by
  let X := WaveResidual.pulled ε γ e₁ e₂ (fun x _ ↦ x)
  let Wplus := outerCorrection U (fun x t ↦ a x (t/c)) (fun x t ↦ b x (t/c))
  let F (z : ℝ³ × ℝ) := (z.1,z.2/c)
  have hF : ContDiff ℝ ∞ F := by unfold F; fun_prop
  have hMap : MapsTo F (univ ×ˢ Icc 0 (c*T)) (univ ×ˢ Icc 0 T) :=
    fun z hz ↦ ⟨mem_univ _,div_nonneg hz.2.1 hc.le,(div_le_iff₀ hc).mpr (by simpa [mul_comm] using hz.2.2)⟩
  have haa := ha.comp hF.contDiffOn hMap
  have hbb := hb.comp hF.contDiffOn hMap
  have hW : ContDiffOn ℝ ∞ (uncurry Wplus) (univ ×ˢ Icc 0 (c*T)) :=
    hU.mul (((contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn haa)).sub
      (Complex.ofRealCLM.contDiff.comp_contDiffOn hbb)).cexp)
  have hW' (v : Q) (hv : v ∈ uSet (tubeTimes T)) (y : ℝ²) (hy : y ∈ ball 0 R) :
      Wplus (X v y) (c*v.2.1) = Complex.exp (κ v y)*innerFactor w (Ξ v) y := by
    have he' : U (X v y) (c*v.2.1) = Complex.exp (κ₀ v y)*innerFactor w (Ξ v) y := he v hv y hy
    have hκ' : κ v y = κ₀ v y + (Complex.I*a (X v y) v.2.1 - b (X v y) v.2.1) :=
      hκ v hv y hy
    unfold Wplus outerCorrection
    simp only [show c*v.2.1/c = v.2.1 by field_simp [hc.ne']]
    rw [he',hκ',Complex.exp_add]
    ring
  refine field_congr hErr hR (fun v hv y hy ↦ ?_)
  have H := normalized_residual hw hL hm hc hT hε hf hR₀ hW
    hBg.smooth (background_smooth hw hBg) hop hW' hv hy
  rw [hκ v hv y hy] at H
  have EE : κ₀ v y+(Complex.I*a (X v y) v.2.1-b (X v y) v.2.1)+logPart w (Ξ v) y =
      κ₀ v y+logPart w (Ξ v) y+Complex.I*a (X v y) v.2.1-b (X v y) v.2.1 := by ring
  rw [EE] at H
  exact congrArg (· - (waveNormal ε γ e₁ e₂ a w v y +
    waveRadial ε w (fun v ↦ slabRate T a (γ v.1 v.2) v.2.1) v y)) H

end GPFilament.TubeStep
