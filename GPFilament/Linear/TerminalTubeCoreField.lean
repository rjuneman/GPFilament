/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TerminalTubeCoreAlgebra
import GPFilament.Approximation.UpdateResidual
import GPFilament.Approximation.InnerFieldSmooth

/-! # The amplitude of the terminal field on a fixed core disc -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.TerminalTube

open PhaseKernel ProfileUpdate ContinuousLinearMap

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "U" => Set.prod (univ : Set ℝ) (ball (0 : ℝ²) 9)

theorem core_normal_jet {f : ℝ² → ℂ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ∃ B ≥ 0, JetBound n U (fun p ↦ f p.2) B := by
  obtain ⟨B,hB,hJ⟩ := compact_model_bound (V := (univ : Set ℝ²)) (T := closedBall 0 9)
    isOpen_univ (isCompact_closedBall (0 : ℝ²) 9) (subset_univ _) hf.contDiffOn n
  let L : (ℝ × ℝ²) →L[ℝ] ℝ² := snd ℝ ℝ ℝ²
  have H : JetBound n (ball (0 : ℝ²) 9) f B := by
    refine ⟨hB,hf.contDiffOn,?_⟩
    intro i hi y hy
    rw [iteratedFDerivWithin_of_isOpen i isOpen_ball hy, ← iteratedFDerivWithin_univ]
    exact hJ i hi y (mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp hy).le)
  exact ⟨B,hB,H.affine L.toContinuousAffineMap isOpen_ball.uniqueDiffOn
    (uniqueDiffOn_univ.prod isOpen_ball.uniqueDiffOn) (fun _ hp ↦ hp.2)
    (norm_snd_le ..)⟩

private theorem fixed_log_smooth {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ContDiff ℝ ∞ (fun y ↦ logPart w 1 y) := by
  have h : Smooth (univ : Set ℝ) univ (fun _ _ ↦ (1:ℂ)) := contDiffOn_const
  have H := logFamily_smooth hw isOpen_univ h
  exact contDiffOn_univ.mp (SymbolCalculus.smooth_section_left H
    (show (0,0) ∈ uSet (univ : Set ℝ) from ⟨mem_univ _,mem_univ _⟩))

private theorem fixed_log_mul (w : ℝ → ℝ) (f : ℝ² → ℂ) (y : ℝ²) :
    logPart w 1 y * f y = logPart w f y := by
  unfold logPart
  simp only [Pi.one_apply,div_eq_mul_inv]
  ring

set_option maxHeartbeats 2400000 in
theorem core_field_timeJets {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ B ≥ 1, ∀ {T A₀ A₁ A₂ : ℝ} {β : ℝ × ℝ² → ℝ → ℝ} {ξ : ℝ × ℝ² → ℝ → ℂ},
      0 < T → A₀ ≤ B⁻¹ → A₁ ≤ B⁻¹ → A₂ ≤ B⁻¹ →
      TimeJets T U 3 β A₀ A₁ A₂ → TimeJets T U 3 ξ A₀ A₁ A₂ →
      TimeJets T U 3 (fun p t ↦ Complex.exp (-(β p t : ℂ)) *
        innerFactor w (fun z ↦ ξ (p.1,z) t) p.2 - GLSolvability.vortex w p.2)
        (B*A₀) (B*(A₀+A₁)) (B*(A₀+A₁+A₂)) := by
  obtain ⟨J,hJ,hLog⟩ := core_normal_jet (fixed_log_smooth hw) 3
  obtain ⟨Q,hQ,hCut⟩ := core_normal_jet
    (Complex.ofRealCLM.contDiff.comp coreCut_smooth) 3
  obtain ⟨W,hW,hVortex⟩ := core_normal_jet hw.toGL.contDiff_vortex 3
  obtain ⟨D,hD,hExp⟩ := exp_small_timeJets (H := ℝ × ℝ²) 3
  let L := -Complex.ofRealCLM
  let V := 8*J + ‖L‖
  let a := 8*Q
  let e := D*V
  let B := max (max 1 V) (8*((e+1)*a+e*W+3*a*e + 1))
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hB : 1 ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hVB : V ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨B,hB,?_⟩
  intro T A₀ A₁ A₂ β ξ hT h₀ h₁ h₂ hβ hξ
  have hU := (uniqueDiffOn_univ (𝕜 := ℝ) (E := ℝ)).prod (show IsOpen (ball (0:ℝ²) 9) from isOpen_ball).uniqueDiffOn
  have hA₀ := (hξ.value 0 (by simp [hT.le])).nonneg
  have hA₁ := (hξ.rate 0 (by simp [hT.le])).nonneg
  have hA₂ := (hξ.accel 0 (by simp [hT.le])).nonneg
  let C (p : ℝ × ℝ²) (t : ℝ) := (coreCut p.2 : ℂ) * ξ p t
  let F (p : ℝ × ℝ²) (t : ℝ) := logPart w 1 p.2 * ξ p t - (β p t : ℂ)
  have hC : TimeJets T U 3 C (a*A₀) (a*A₁) (a*A₂) := by
    simpa only [a,C,Function.comp_apply,Complex.ofRealCLM_apply,zero_mul,zero_add,mul_zero,add_zero,show (2:ℝ)^3 = 8 by norm_num,mul_assoc]
      using (TimeJets.const_time hCut).mul hξ hT hU
  have hF : TimeJets T U 3 F (V*A₀) (V*A₁) (V*A₂) := by
    have H := ((TimeJets.const_time hLog).mul hξ hT hU).add (hβ.map hT hU L) hT hU
    have e₀ (x : ℝ × ℝ²) (t : ℝ) : F x t = logPart w 1 x.2 * ξ x t + L (β x t) := rfl
    have hb (A : ℝ) : (2:ℝ)^3*(J*A)+‖L‖*A = V*A := by dsimp only [V]; ring
    have h₀m : (2:ℝ)^3*J*A₀+‖L‖*A₀ ≤ V*A₀ := by dsimp only [V]; ring_nf; exact le_rfl
    refine (H.mono h₀m ?_ ?_).congr (fun p _ ↦ e₀ p.1 p.2)
    · simpa only [zero_mul,zero_add,mul_zero,add_zero] using (hb A₁).le
    · simpa only [zero_mul,zero_add,mul_zero,add_zero] using (hb A₂).le
  have hlimit {A : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B⁻¹) : V*A ≤ 1 :=
    (mul_le_mul hVB hAB hA (by linarith)).trans_eq (mul_inv_cancel₀ (by linarith : B ≠ 0))
  have HE := hExp hT hU
    (hlimit hA₀ h₀) (hlimit hA₁ h₁) (hlimit hA₂ h₂) hF
  let G (p : ℝ × ℝ²) (t : ℝ) := Complex.exp (F p t)-1
  have hG : TimeJets T U 3 G (e*A₀) (e*A₁) (e*(A₁+A₂)) := by
    exact HE.mono (by dsimp [e]; ring_nf; exact le_rfl) (by dsimp [e]; ring_nf; exact le_rfl)
      (by dsimp [e]; ring_nf; exact le_rfl)
  have hG₁ := hG.add (TimeJets.const_time (JetBound.const (N := 3) (S := U) (1:ℂ))) hT hU
  have hCexp := hG₁.mul hC hT hU
  have hGW := hG.mul (TimeJets.const_time hVortex) hT hU
  have hTot := hCexp.add hGW hT hU
  have hA₀' : A₀ ≤ 1 := h₀.trans (inv_le_one_of_one_le₀ hB)
  have hA₁' : A₁ ≤ 1 := h₁.trans (inv_le_one_of_one_le₀ hB)
  have hSmall : 8*((e+1)*a+e*W+3*a*e + 1) ≤ B := le_max_right _ _
  have gbound : e*A₀ ≤ e := mul_le_of_le_one_right he hA₀'
  have h₀m : (2:ℝ)^3*(e*A₀+‖(1:ℂ)‖)*(a*A₀)+(2:ℝ)^3*(e*A₀)*W ≤ B*A₀ := by
    calc
      _ ≤ 8*(e+1)*(a*A₀)+8*(e*A₀)*W := by norm_num; gcongr
      _ = 8*((e+1)*a+e*W)*A₀ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        have h := mul_nonneg ha he
        linarith only [h,hSmall]) hA₀
  have h₁m : (2:ℝ)^3*((e*A₁+0)*(a*A₀)+(e*A₀+‖(1:ℂ)‖)*(a*A₁)) +
      (2:ℝ)^3*((e*A₁)*W+(e*A₀)*0) ≤ B*(A₀+A₁) := by
    calc
      _ ≤ 8*(e*(a*A₀)+(e+1)*(a*A₁))+8*((e*A₁)*W) := by
        simp only [mul_zero,add_zero]
        norm_num
        gcongr
        exact mul_le_of_le_one_right he hA₁'
      _ = (8*(e*a))*A₀ + (8*((e+1)*a+e*W))*A₁ := by ring
      _ ≤ _ := by
        have hU₀ : 8*(e*a) ≤ B := le_trans (by
          nlinarith only [mul_nonneg ha he,mul_nonneg he hW, ha]) hSmall
        have hU₁ : 8*((e+1)*a+e*W) ≤ B := le_trans (by
          nlinarith only [mul_nonneg ha he]) hSmall
        exact (add_le_add (mul_le_mul_of_nonneg_right hU₀ hA₀) (mul_le_mul_of_nonneg_right hU₁ hA₁)).trans_eq (by ring)
  have h₂m : (2:ℝ)^3*((e*(A₁+A₂)+0)*(a*A₀)+2*(e*A₁+0)*(a*A₁)+
      (e*A₀+‖(1:ℂ)‖)*(a*A₂)) + (2:ℝ)^3*((e*(A₁+A₂))*W+2*(e*A₁)*0+(e*A₀)*0) ≤
        B*(A₀+A₁+A₂) := by
    have h₀' : a*A₀ ≤ a := mul_le_of_le_one_right ha hA₀'
    have h₁' : e*A₁ ≤ e := mul_le_of_le_one_right he hA₁'
    calc
      _ ≤ 8*(e*(A₁+A₂)*a + 2*e*(a*A₁)+(e+1)*(a*A₂)) +
          8*(e*(A₁+A₂)*W) := by
        simp only [mul_zero,add_zero]
        norm_num
        gcongr
      _ = (8*(3*e*a+e*W))*A₁ + (8*(e*a+(e+1)*a+e*W))*A₂ := by ring
      _ ≤ _ := by
        have hU₁ : 8*(3*e*a+e*W) ≤ B := le_trans (by
          nlinarith only [mul_nonneg ha he,ha]) hSmall
        have hU₂ : 8*(e*a+(e+1)*a+e*W) ≤ B := le_trans (by
          nlinarith only [mul_nonneg ha he]) hSmall
        exact (add_le_add ((mul_le_mul_of_nonneg_right hU₁ hA₁).trans
          (le_add_of_nonneg_left (mul_nonneg (by linarith : 0 ≤ B) hA₀)))
          (mul_le_mul_of_nonneg_right hU₂ hA₂)).trans_eq (by ring)
  refine (hTot.mono h₀m h₁m h₂m).congr ?_
  intro p hp
  change Complex.exp (-(β p.1 p.2 : ℂ)) * innerFactor w (fun z ↦ ξ (p.1.1,z) p.2) p.1.2 -
    GLSolvability.vortex w p.1.2 = (G p.1 p.2+1)*C p.1 p.2 + G p.1 p.2 * GLSolvability.vortex w p.1.2
  have hfix := fixed_log_mul w (fun z ↦ ξ (p.1.1,z) p.2) p.1.2
  change logPart w 1 p.1.2 * ξ p.1 p.2 = _ at hfix
  simp only [G,C,F,innerFactor,hfix,sub_eq_add_neg,Complex.exp_add]
  ring

end GPFilament.TerminalTube
