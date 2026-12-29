/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.TubeStepFamilyResidual
public import GPFilament.Approximation.TubeStepFamilyWave

/-! # The inserted wave expressed by the tube operator on each parameter slice -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.TubeStep

open SymbolCalculus PhaseKernel ProfileUpdate WaveResidual InnerField TubeComparison

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
local notation "Q" => ℝ × (ℝ × P)

set_option maxHeartbeats 1500000 in
theorem family_wave_operator {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T c m ε R G B : ℝ}
    (hL : 0 < L) (hm : 0 < m) (hc : 0 < c) (hT : 0 < T) (hε : 0 < ε) (hR : 5 ≤ R)
    {k n : ℕ} {K : Set P} (hK : UniqueDiffOn ℝ K) {M : ℕ → ℝ} {lam : ℝ × P → ℝ}
    {γ e₁ e₂ : ℝ → ℝ × P → ℝ³}
    (hf : IsTubeFamily L (k+3) M m (Icc 0 T ×ˢ K) lam γ e₁ e₂)
    (hR₀ : ε*R ≤ m^2/(4*(m^2+|M 2|))) {U : P → ℝ³ → ℝ → ℂ} {a b : P → ℝ³ → ℝ → ℝ}
    (hU : ∀ p ∈ K, ContDiffOn ℝ ∞ (uncurry (U p)) (univ ×ˢ Icc 0 (c*T)))
    (ha : ∀ p ∈ K, ContDiffOn ℝ ∞ (uncurry (a p)) (univ ×ˢ Icc 0 T))
    (hb : ∀ p ∈ K, ContDiffOn ℝ ∞ (uncurry (b p)) (univ ×ˢ Icc 0 T))
    {κ₀ κ Ξ : Family (ℝ × P)} {op : TubeCoefficients (ℝ × P)}
    (hop : IsCurveOperator ε c R T K γ e₁ e₂ op)
    (hBg : IsSmallBackground w n G ε (Icc 0 T ×ˢ K) R κ Ξ)
    (he : ∀ v ∈ uSet (Icc 0 T ×ˢ K), ∀ y ∈ ball 0 R,
      U v.2.2 (WaveResidual.pulled ε γ e₁ e₂ (fun x _ ↦ x) v y) (c*v.2.1) =
        Complex.exp (κ₀ v y)*innerFactor w (Ξ v) y)
    (hκ : ∀ v ∈ uSet (Icc 0 T ×ˢ K), ∀ y ∈ ball 0 R,
      κ v y = κ₀ v y + (Complex.I*a v.2.2 (WaveResidual.pulled ε γ e₁ e₂ (fun x _ ↦ x) v y) v.2.1 -
        b v.2.2 (WaveResidual.pulled ε γ e₁ e₂ (fun x _ ↦ x) v y) v.2.1))
    (hErr : IsFieldSymbol w n B (-1) 0 (uSet (Icc 0 T ×ˢ K)) R
      (fun v y ↦ gpResidual ε (c*T)
        (outerCorrection (U v.2.2) (fun x t ↦ a v.2.2 x (t/c)) (fun x t ↦ b v.2.2 x (t/c)))
        (WaveResidual.pulled ε γ e₁ e₂ (fun x _ ↦ x) v y) (c*v.2.1) /
        Complex.exp (κ₀ v y+logPart w (Ξ v) y+
          Complex.I*a v.2.2 (WaveResidual.pulled ε γ e₁ e₂ (fun x _ ↦ x) v y) v.2.1-
            b v.2.2 (WaveResidual.pulled ε γ e₁ e₂ (fun x _ ↦ x) v y) v.2.1) -
        (familyWaveNormal ε γ e₁ e₂ a w v y + familyWaveRadial ε w (fun v ↦ slabRate T (a v.2.2) (γ v.1 v.2) v.2.1) v y))) :
    IsFieldSymbol w n B (-1) 0 (uSet (Icc 0 T ×ˢ K)) R
      (fun v y ↦ stageResidual w op (Icc 0 T ×ˢ K) κ Ξ v y -
        (familyWaveNormal ε γ e₁ e₂ a w v y + familyWaveRadial ε w (fun v ↦ slabRate T (a v.2.2) (γ v.1 v.2) v.2.1) v y)) := by
  let X := WaveResidual.pulled ε γ e₁ e₂ (fun x _ ↦ x)
  let Wplus (p : P) := outerCorrection (U p) (fun x t ↦ a p x (t/c)) (fun x t ↦ b p x (t/c))
  let F (z : ℝ³ × ℝ) := (z.1,z.2/c)
  have hF : ContDiff ℝ ∞ F := by unfold F; fun_prop
  have hMap : MapsTo F (univ ×ˢ Icc 0 (c*T)) (univ ×ˢ Icc 0 T) :=
    fun z hz ↦ ⟨mem_univ _,div_nonneg hz.2.1 hc.le,(div_le_iff₀ hc).mpr (by simpa [mul_comm] using hz.2.2)⟩
  have hW (p : P) (hp : p ∈ K) : ContDiffOn ℝ ∞ (uncurry (Wplus p)) (univ ×ˢ Icc 0 (c*T)) := by
    have haa := (ha p hp).comp hF.contDiffOn hMap
    have hbb := (hb p hp).comp hF.contDiffOn hMap
    exact (hU p hp).mul (((contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn haa)).sub
      (Complex.ofRealCLM.contDiff.comp_contDiffOn hbb)).cexp)
  have hW' (v : Q) (hv : v ∈ uSet (Icc 0 T ×ˢ K)) (y : ℝ²) (hy : y ∈ ball 0 R) :
      Wplus v.2.2 (X v y) (c*v.2.1) = Complex.exp (κ v y)*innerFactor w (Ξ v) y := by
    have he' : U v.2.2 (X v y) (c*v.2.1) = Complex.exp (κ₀ v y)*innerFactor w (Ξ v) y := he v hv y hy
    have hκ' : κ v y = κ₀ v y + (Complex.I*a v.2.2 (X v y) v.2.1 - b v.2.2 (X v y) v.2.1) :=
      hκ v hv y hy
    unfold Wplus outerCorrection
    simp only [show c*v.2.1/c = v.2.1 by field_simp [hc.ne']]
    rw [he',hκ',Complex.exp_add]
    ring
  refine field_congr hErr hR (fun v hv y hy ↦ ?_)
  have H := family_normalized_residual hw hL hm hc hT hε hK hf hR₀ hW
    hBg.smooth (background_smooth hw hBg) hop hW' hv hy
  rw [hκ v hv y hy] at H
  have EE : κ₀ v y+(Complex.I*a v.2.2 (X v y) v.2.1- b v.2.2 (X v y) v.2.1)+logPart w (Ξ v) y =
      κ₀ v y+logPart w (Ξ v) y+Complex.I*a v.2.2 (X v y) v.2.1- b v.2.2 (X v y) v.2.1 := by ring
  rw [EE] at H
  exact congrArg (· - (familyWaveNormal ε γ e₁ e₂ a w v y +
    familyWaveRadial ε w (fun v ↦ slabRate T (a v.2.2) (γ v.1 v.2) v.2.1) v y)) H

end GPFilament.TubeStep
