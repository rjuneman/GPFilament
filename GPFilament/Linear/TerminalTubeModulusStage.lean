/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TerminalTubeModulusSum
import GPFilament.Approximation.InnerFieldModulus
import GPFilament.Approximation.ModulationTime

/-! # The five contributions to the logarithm on the terminal annulus -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.TerminalTube

open PhaseKernel ProfileUpdate InnerField

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

set_option maxHeartbeats 1300000 in
set_option maxSynthPendingDepth 4 in
theorem stage_modulus_jets {w : ℝ → ℝ} (hw : IsVortexProfile w) {S : StageSetting}
    {L T ϱ B C J D₀ D₁ : ℝ} {P : ℕ} {b : ℝ → Background} {X : StageData}
    {Φ : ℝ → ℝ → ℝ² → ℝ} {βₐ : ℝ → ℝ → ℝ} {f g : (ℝ × ℝ) → ℝ² → ℂ}
    (hT : 0 < T)
    (hε : 0 < S.ε) (he₁ : S.ε ≤ 1) (hRϱ : ϱ/S.ε ≤ S.R)
    (hεR : S.ε*S.R ≤ 1) (hJ : 0 ≤ J) (hB : 0 ≤ B) (hD₁ : 0 ≤ D₁)
    (he : ∀ s t, t ∈ Icc 0 T → ∀ y, stageCorrection hw L b S X (s,t/S.c) y =
      (cutProfile S.R (innerCorrection hw L S.ε (S.δ/S.ε) X.lam
        (fun s t ↦ (stageGeometry L b S X s t).1)
        (fun s t ↦ (stageGeometry L b S X s t).2.1)
        (fun s t ↦ (stageGeometry L b S X s t).2.2)) (s,t/S.c) y + f (s,t) y) + g (s,t) y) :
    let V := {y : ℝ² | 2 < ‖y‖ ∧ ‖y‖ < ϱ/S.ε}
    let A₁ (_p : ℝ × ℝ) (y : ℝ²) := -(1-matchingCutoff (S.R/2) y)*Real.log (w ‖y‖)
    let A₂ (p : ℝ × ℝ) (y : ℝ²) := X.β (stagePoint L b S X (p.1,p.2/S.c) y) (p.2/S.c)
    let A₃ (p : ℝ × ℝ) (y : ℝ²) :=
      cutProfile S.R (innerCorrection hw L S.ε (S.δ/S.ε) X.lam
        (fun s t ↦ (stageGeometry L b S X s t).1)
        (fun s t ↦ (stageGeometry L b S X s t).2.1)
        (fun s t ↦ (stageGeometry L b S X s t).2.2)) (p.1,p.2/S.c) y / GLSolvability.vortex w y
    let A₄ (p : ℝ × ℝ) (y : ℝ²) := f p y / GLSolvability.vortex w y
    let A₅ (p : ℝ × ℝ) (y : ℝ²) := g p y / GLSolvability.vortex w y
    ContDiffOn ℝ ∞ (uncurry A₁) (uSet (Icc 0 T) ×ˢ ball 0 S.R) →
    ContDiffOn ℝ ∞ (uncurry A₂) (uSet (Icc 0 T) ×ˢ ball 0 (ϱ/S.ε)) →
    ContDiffOn ℝ ∞ (uncurry A₃) (uSet (Icc 0 T) ×ˢ V) →
    ContDiffOn ℝ ∞ (uncurry A₄) (uSet (Icc 0 T) ×ˢ V) →
    ContDiffOn ℝ ∞ (uncurry A₅) (uSet (Icc 0 T) ×ˢ V) →
    (∀ i k q, i+k ≤ 3 → q ≤ 2 → ∀ s t, t ∈ Icc 0 T → ∀ y : ℝ², 4 ≤ ‖y‖ → ‖y‖ < S.R →
      ‖tubeJet T (fun s y t ↦ A₁ (s,t) y) i k q s y t‖ ≤ C*S.ε^2*‖y‖^(-(i:ℝ))) →
    (∀ i k q, i+k ≤ 3 → q ≤ 2 → ∀ s t, t ∈ Icc 0 T → ∀ y ∈ ball (0:ℝ²) (ϱ/S.ε),
      ‖tubeJet T (fun s y t ↦ A₂ (s,t) y) i k q s y t‖ ≤ B*S.ε^i*S.ε^(if q=0 then 2 else 9/4-q:ℝ)) →
    (∀ i k q, i+k ≤ 3 → q ≤ 2 → ∀ s t, t ∈ Icc 0 T → ∀ y : ℝ², 2 < ‖y‖ → ‖y‖ < S.R →
      ‖tubeJet T (fun s y t ↦ A₃ (s,t) y) i k q s y t‖ ≤
        J*S.ε*profileWeight (S.δ/S.ε) P y*‖y‖^(-(i:ℝ))) →
    (∀ i k q, i+k ≤ 3 → q ≤ 2 → ∀ s t, t ∈ Icc 0 T → ∀ y : ℝ², 4 ≤ ‖y‖ → ‖y‖ < S.R →
      ‖tubeJet T (fun s y t ↦ A₄ (s,t) y) i k q s y t‖ ≤ D₀*S.ε^2*‖y‖^(-(i:ℝ))) →
    (∀ i k q, i+k ≤ 3 → q ≤ 2 → ∀ s t, t ∈ Icc 0 T → ∀ y : ℝ², 4 ≤ ‖y‖ → ‖y‖ < S.R →
      ‖tubeJet T (fun s y t ↦ A₅ (s,t) y) i k q s y t‖ ≤
        if q=0 then 3*D₁*S.ε^2*‖y‖^(-(i:ℝ)) else 8*D₁*S.ε^(9/4-q:ℝ)*
          (‖y‖^(-2-i:ℝ)+(if i=0 then 1 else S.ε*‖y‖^(1-i:ℝ)))) →
    (C+B+D₀+3*D₁+J*(S.δ/S.ε)⁻¹*(1+Real.log (S.δ/S.ε))^P/S.ε)*S.ε^(1/8:ℝ) ≤ 1 →
    (B+8*D₁)*S.ε^(1/8:ℝ) ≤ 1 →
    ∀ i k q, i+k ≤ 3 → q ≤ 2 → ∀ s t, t ∈ Icc 0 T → ∀ y : ℝ², 4 ≤ ‖y‖ → ‖y‖ < ϱ/S.ε →
      ‖tubeJet T (slowLog hw L b S X Φ βₐ) i k q s y t‖ ≤
        J*S.ε*(1+Real.log ‖y‖)^P*‖y‖^(-1-i:ℝ) + S.ε^(15/8:ℝ)*‖y‖^(-(i:ℝ)) +
        if q=0 then 0 else S.ε^(17/8-q:ℝ)*(‖y‖^(-2-i:ℝ)+(if i=0 then 1 else S.ε*‖y‖^(1-i:ℝ))) := by
  intro V A₁ A₂ A₃ A₄ A₅ hs₁ hs₂ hs₃ hs₄ hs₅ h₁ h₂ h₃ h₄ h₅ hGate₀ hGate₁ i k q hik hq s t ht y hr hy
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hyV : y ∈ V := ⟨by linarith,hy⟩
  have hyR := hy.trans_le hRϱ
  have her : S.ε*‖y‖ ≤ 1 := (mul_le_mul_of_nonneg_left hyR.le hε.le).trans hεR
  let L₁ := Complex.ofRealCLM
  let L₂ := -Complex.ofRealCLM
  have hL₁ : ‖L₁‖ = 1 := Complex.ofRealCLM_norm
  have hL₂ : ‖L₂‖ = 1 := by dsimp [L₂]; simp
  have hs₁' : ContDiffOn ℝ ∞ (uncurry (fun p y ↦ A₁ p y)) (uSet (Icc 0 T) ×ˢ V) :=
    hs₁.mono (prod_mono_right fun _ hz ↦ mem_ball_zero_iff.mpr (hz.2.trans_le hRϱ))
  have hs₂' : ContDiffOn ℝ ∞ (uncurry (fun p y ↦ A₂ p y)) (uSet (Icc 0 T) ×ˢ V) :=
    hs₂.mono (prod_mono_right fun _ hz ↦ mem_ball_zero_iff.mpr hz.2)
  have h₁' := tubeJet_linear (s := s) hT ht hV hs₁' L₁ hyV i k q
  have h₂' := tubeJet_linear (s := s) hT ht hV hs₂' L₂ hyV i k q
  rw [hL₁,one_mul] at h₁'
  rw [hL₂,one_mul] at h₂'
  have hEq : EqOn (uncurry (fun p y ↦ slowLog hw L b S X Φ βₐ p.1 y p.2))
      (uncurry (fun p y ↦ (L₁ (A₁ p y)+L₂ (A₂ p y))+((A₃ p y+A₄ p y)+A₅ p y))) (uSet (Icc 0 T) ×ˢ V) := by
    intro p hp
    change slowLog hw L b S X Φ βₐ p.1.1 p.2 p.1.2 = _
    rw [slow_log_eq hw _ _ _ hp.2.1,he _ _ hp.1.2]
    simp only [A₁,A₂,A₃,A₄,A₅,L₁,L₂,uncurry,Complex.ofRealCLM_apply,Complex.ofReal_sub,add_div]
    rfl
  change ‖tubeJet T (fun s y t ↦ slowLog hw L b S X Φ βₐ s y t) i k q s y t‖ ≤ _
  exact modulus_sum (μ := fun p y ↦ slowLog hw L b S X Φ βₐ p.1 y p.2)
    (f₁ := fun p y ↦ L₁ (A₁ p y)) (f₂ := fun p y ↦ L₂ (A₂ p y))
    (f₃ := A₃) (f₄ := A₄) (f₅ := A₅) hT ht hε he₁ hJ hB hD₁ hV hyV hr her
    (L₁.contDiff.comp_contDiffOn hs₁') (L₂.contDiff.comp_contDiffOn hs₂') hs₃ hs₄ hs₅ hEq
    (h₁'.trans (h₁ i k q hik hq s t ht y hr hyR)) (h₂'.trans (h₂ i k q hik hq s t ht y (mem_ball_zero_iff.mpr hy)))
    (h₃ i k q hik hq s t ht y hyV.1 hyR) (h₄ i k q hik hq s t ht y hr hyR)
    (h₅ i k q hik hq s t ht y hr hyR) hGate₀ hGate₁

end GPFilament.TerminalTube
