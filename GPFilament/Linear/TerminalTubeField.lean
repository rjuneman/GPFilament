/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TubeBackground
public import GPFilament.Approximation.StageData
public import GPFilament.Approximation.UpdateDifferential
import GPFilament.Approximation.CycleField
import GPFilament.Approximation.ModulationTime
import GPFilament.Approximation.InnerFieldSmooth

/-! # Exact phase and amplitude of the rescaled terminal tube -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.TerminalTube

open SymbolCalculus ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {w : ℝ → ℝ} {L T₀ ϱ ρ₀ : ℝ} {b : ℝ → Background} {S : StageSetting} {X : StageData}
variable {Φ : ℝ → ℝ → ℝ² → ℝ} {βₐ : ℝ → ℝ → ℝ}

def slowTube (hw : IsVortexProfile w) (L T₀ ϱ : ℝ) (b : ℝ → Background) (S : StageSetting)
    (X : StageData) (Φ : ℝ → ℝ → ℝ² → ℝ) (βₐ : ℝ → ℝ → ℝ)
    (Y : ℝ³ → ℝ → ℝ³) (θ : ℝ³ → ℝ → ℝ) : FilamentData where
  L := L
  T := T₀
  ε := S.ε
  d := ϱ / 8
  r₁ := 4
  γ s t := (stageGeometry L b S X s (t / S.c)).1
  e₁ s t := (stageGeometry L b S X s (t / S.c)).2.1
  e₂ s t := (stageGeometry L b S X s (t / S.c)).2.2
  Θ s y t := (stageExponent w L b S X Φ βₐ (s, t / S.c) y).im
  v s y t := Complex.exp (stageExponent w L b S X Φ βₐ (s, t / S.c) y).re *
    innerFactor w (stageCorrection hw L b S X (s, t / S.c)) y
  V x t := X.U (S.ε • x) t
  Y := Y
  θ := θ

def slowLog (hw : IsVortexProfile w) (L : ℝ) (b : ℝ → Background) (S : StageSetting)
    (X : StageData) (Φ : ℝ → ℝ → ℝ² → ℝ) (βₐ : ℝ → ℝ → ℝ) (s : ℝ) (y : ℝ²) (t : ℝ) : ℂ :=
  ((stageExponent w L b S X Φ βₐ (s, t / S.c) y).re : ℂ) +
    logPart w (stageCorrection hw L b S X (s, t / S.c)) y

theorem point_eq (hw : IsVortexProfile w) (hε : 0 < S.ε) (Y : ℝ³ → ℝ → ℝ³)
    (θ : ℝ³ → ℝ → ℝ) (s t : ℝ) (y : ℝ²) :
    S.ε • (slowTube hw L T₀ ϱ b S X Φ βₐ Y θ).point t s y =
      stagePoint L b S X (s, t / S.c) y := by
  simp only [slowTube, FilamentData.point, FilamentData.curve, stagePoint, tubePoint,
    smul_add, smul_smul, mul_inv_cancel₀ hε.ne', one_smul]
  rfl

theorem tube_factorization (hw : IsVortexProfile w) (hε : 0 < S.ε) (hc : 0 < S.c)
    (hcT : S.c * S.T = T₀) (hϱ : S.ϱ = ϱ) (hϱ₀ : 0 < ϱ)
    (hField : IsStageField hw L b S X Φ βₐ X.U)
    (hSupp : ∀ v y, 15 / 32 * S.R ≤ ‖y‖ → X.Θ v y = 0)
    (Y : ℝ³ → ℝ → ℝ³) (θ : ℝ³ → ℝ → ℝ) :
    let B := slowTube hw L T₀ ϱ b S X Φ βₐ Y θ
    let μ := slowLog hw L b S X Φ βₐ
    ∀ t ∈ Icc 0 B.T, ∀ s, ∀ y ∈ Metric.ball (0 : ℝ²) (8 * B.d / B.ε),
      B.V (B.point t s y) t = Complex.exp (Complex.I * B.Θ s y t) * B.v s y t ∧
        (B.r₁ / 2 < ‖y‖ → B.v s y t = GLSolvability.vortex w y * Complex.exp (μ s y t)) ∧
        (19 / 4 * B.d / B.ε ≤ ‖y‖ → (μ s y t).im = 0) := by
  intro B μ t ht s y hy
  let τ := t / S.c
  let z := stageExponent w L b S X Φ βₐ (s, τ) y
  let Ξ := stageCorrection hw L b S X (s, τ)
  have hτ : τ ∈ Icc 0 S.T := ModulationTime.div_mem hc hcT ht
  have htτ : S.c * τ = t := mul_div_cancel₀ _ hc.ne'
  have hR : 0 < S.R := by
    unfold StageSetting.R
    rw [hϱ]
    positivity
  have hRad : ϱ / S.ε ≤ S.R := by
    unfold StageSetting.R
    rw [hϱ, div_le_div_iff₀ hε (by positivity)]
    nlinarith
  have hy₀ : ‖y‖ < ϱ / S.ε := by
    have H := mem_ball_zero_iff.mp hy
    change ‖y‖ < 8 * (ϱ / 8) / S.ε at H
    simpa only [show 8 * (ϱ / 8) = ϱ by ring] using H
  refine ⟨?_, ?_, ?_⟩
  · have H := hField (s, τ) ⟨mem_univ _, hτ⟩ y (mem_ball_zero_iff.mpr (hy₀.trans_le hRad))
    change X.U (stagePoint L b S X (s, τ) y) (S.c * τ) =
      Complex.exp z * innerFactor w Ξ y at H
    change X.U (S.ε • B.point t s y) t =
      Complex.exp (Complex.I * z.im) * (Complex.exp (z.re : ℂ) * innerFactor w Ξ y)
    rw [htτ] at H
    rw [point_eq hw hε Y θ, H, ← mul_assoc, ← Complex.exp_add]
    congr 2
    simpa only [add_comm, mul_comm] using z.re_add_im.symm
  · intro hy₂
    have hcut : coreCut y = 0 := ProfileUpdate.coreCut_zero (by
      change 4 / 2 < ‖y‖ at hy₂
      linarith)
    change Complex.exp (z.re : ℂ) * innerFactor w Ξ y =
      GLSolvability.vortex w y * Complex.exp ((z.re : ℂ) + logPart w Ξ y)
    rw [innerFactor, hcut, Complex.ofReal_zero, zero_mul, add_zero, Complex.exp_add]
    ring
  · intro hycut
    have hsupp : 15 / 32 * S.R ≤ ‖y‖ := by
      change 19 / 4 * (ϱ / 8) / S.ε ≤ ‖y‖ at hycut
      refine le_trans ?_ hycut
      unfold StageSetting.R
      rw [hϱ]
      field_simp [hε.ne']
      nlinarith
    have hΞ : Ξ y = 0 := by
      unfold Ξ stageCorrection cutProfile
      rw [Matching.cutoff_zero (show 0 < S.R / 2 by positivity)
        (by convert hsupp using 1; ring), hSupp _ _ hsupp]
      simp
    change (((z.re : ℂ) + logPart w Ξ y)).im = 0
    simp [logPart, hΞ]

theorem slow_phase_periodic (hw : IsVortexProfile w) (hε : 0 < S.ε) (hc : 0 < S.c)
    (hcT : S.c * S.T = T₀) (hsmall : ϱ ≤ ρ₀)
    (hPhase : IsRelativePhase L ρ₀ (Icc 0 S.T)
      (fun s t ↦ (stageGeometry L b S X s t).1)
      (fun s t ↦ (stageGeometry L b S X s t).2.1)
      (fun s t ↦ (stageGeometry L b S X s t).2.2) Φ βₐ)
    (hP : ∀ τ ∈ Icc 0 S.T, ∀ s y,
      stagePoint L b S X (s + L, τ) y = stagePoint L b S X (s, τ) y)
    (Y : ℝ³ → ℝ → ℝ³) (θ : ℝ³ → ℝ → ℝ) :
    let B := slowTube hw L T₀ ϱ b S X Φ βₐ Y θ
    ∀ t ∈ Icc 0 B.T, ∀ y ∈ Metric.ball (0 : ℝ²) (8 * B.d / B.ε),
      Periodic (fun s ↦ B.Θ s y t) B.L := by
  intro B t ht y hy s
  let τ := t / S.c
  have hτ : τ ∈ Icc 0 S.T := ModulationTime.div_mem hc hcT ht
  have hβ := (hPhase.periodic τ hτ s).1
  have he : ‖S.ε • y‖ < ρ₀ := by
    have H := mem_ball_zero_iff.mp hy
    change ‖y‖ < 8 * (ϱ / 8) / S.ε at H
    rw [norm_smul, Real.norm_of_nonneg hε.le, mul_comm, ← lt_div_iff₀ hε]
    rw [show 8 * (ϱ / 8) = ϱ by ring] at H
    exact H.trans_le (div_le_div_of_nonneg_right hsmall hε.le)
  by_cases hy₀ : y = 0
  · subst y
    have hcut : phaseCutoff (0 : ℝ²) = 0 := LeadingProfile.cutoff_zero (by simp)
    change (stageExponent w L b S X Φ βₐ (s + L, τ) 0).im =
      (stageExponent w L b S X Φ βₐ (s, τ) 0).im
    simp [stageExponent, innerExponent, hP τ hτ, hβ, hcut]
  · have hΦ := (hPhase.periodic τ hτ s).2 _ (norm_pos_iff.mpr (smul_ne_zero hε.ne' hy₀)) he
    change (stageExponent w L b S X Φ βₐ (s + L, τ) y).im =
      (stageExponent w L b S X Φ βₐ (s, τ) y).im
    simp [stageExponent, innerExponent, hP τ hτ, hβ, hΦ]

set_option maxHeartbeats 1500000 in
theorem slow_smooth (hw : IsVortexProfile w) (hc : 0 < S.c) (hcT : S.c * S.T = T₀)
    (hRad : ϱ / S.ε ≤ S.R) (hE : Smooth (Icc 0 S.T) (ball 0 S.R) (stageExponent w L b S X Φ βₐ))
    (hΞ : Smooth (Icc 0 S.T) (ball 0 S.R) (stageCorrection hw L b S X))
    (Y : ℝ³ → ℝ → ℝ³) (θ : ℝ³ → ℝ → ℝ) :
    let B := slowTube hw L T₀ ϱ b S X Φ βₐ Y θ
    let D := (univ ×ˢ ball (0 : ℝ²) (8 * B.d / B.ε)) ×ˢ Icc 0 B.T
    ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ²) × ℝ ↦ B.Θ p.1.1 p.1.2 p.2) D ∧
      ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ²) × ℝ ↦ B.v p.1.1 p.1.2 p.2) D ∧
      ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ²) × ℝ ↦ slowLog hw L b S X Φ βₐ p.1.1 p.1.2 p.2) D := by
  intro B D
  let f (p : (ℝ × ℝ²) × ℝ) : (ℝ × ℝ) × ℝ² := ((p.1.1, p.2 / S.c), p.1.2)
  have hf : ContDiff ℝ ∞ f := by unfold f; fun_prop
  have hm : MapsTo f D (uSet (Icc 0 S.T) ×ˢ ball (0 : ℝ²) S.R) := by
    intro p hp
    refine ⟨⟨mem_univ _, ModulationTime.div_mem hc hcT hp.2⟩, ?_⟩
    have H := mem_ball_zero_iff.mp hp.1.2
    change ‖p.1.2‖ < 8 * (ϱ / 8) / S.ε at H
    rw [show 8 * (ϱ / 8) = ϱ by ring] at H
    exact mem_ball_zero_iff.mpr (H.trans_le hRad)
  have hre : Smooth (Icc 0 S.T) (ball 0 S.R)
      (fun v y ↦ ((stageExponent w L b S X Φ βₐ v y).re : ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff).comp_contDiffOn hE
  exact ⟨(Complex.imCLM.contDiff.comp_contDiffOn hE).comp hf.contDiffOn hm,
    (GPFilament.Cycle.inner_value_smooth hw hre hΞ).comp hf.contDiffOn hm,
    (hre.add (ProfileUpdate.logFamily_smooth hw isOpen_ball hΞ)).comp hf.contDiffOn hm⟩

end GPFilament.TerminalTube
