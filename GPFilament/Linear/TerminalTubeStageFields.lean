/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TerminalTubePullback
import GPFilament.Approximation.InnerFieldSmooth
import GPFilament.Phase.SolidAngleFamily
import GPFilament.Approximation.WaveResidualBackground
import GPFilament.Approximation.InnerFieldCorrectionBounds

/-! # Smoothness of the terminal profiles and the pulled back outer phase -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.TerminalTube

open PhaseKernel ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => (ℝ × ℝ) × ℝ²
local notation "Slab" T => Set.prod (univ : Set ℝ³) (Icc (0 : ℝ) T)

section Stage

private theorem lower_tube {L : ℝ} {n m : ℕ} {M : ℕ → ℝ} {m₀ T : ℝ}
    {ell : ℝ → ℝ} {γ e₁ e₂ : ℝ → ℝ → ℝ³}
    (h : IsTubeFamily L m M m₀ (Icc 0 T) ell γ e₁ e₂) (hn : n ≤ m) :
    IsTubeFamily L n M m₀ (Icc 0 T) ell γ e₁ e₂ :=
  ⟨h.framed,h.periodic,h.chord,
    ⟨h.curve.smooth,fun i hi ↦ h.curve.bound i (hi.trans hn)⟩,
    ⟨h.fst.smooth,fun i hi ↦ h.fst.bound i (hi.trans hn)⟩,
    ⟨h.snd.smooth,fun i hi ↦ h.snd.bound i (hi.trans hn)⟩⟩

variable {L m₀ ρ₀ : ℝ} [Fact (0 < L)] {w : ℝ → ℝ} {S : StageSetting} {X : StageData}
variable {b : ℝ → Background} {j : ℕ} {M : ℕ → ℝ}
variable {Φ : ℝ → ℝ → ℝ² → ℝ} {βₐ : ℝ → ℝ → ℝ}

set_option maxHeartbeats 1500000 in
theorem stage_exponent_smooth (hw : IsVortexProfile w) (hm₀ : 0 < m₀) (hT : 0 < S.T)
    (hε : 0 < S.ε) (hR : 0 < S.R) (hρ : S.ε * S.R ≤ ρ₀) (hj : 4 ≤ j)
    (hF : IsTubeFamily L j M m₀ (Icc 0 S.T) X.lam
      (fun s t ↦ (stageGeometry L b S X s t).1)
      (fun s t ↦ (stageGeometry L b S X s t).2.1)
      (fun s t ↦ (stageGeometry L b S X s t).2.2))
    (hPhase : IsRelativePhase L ρ₀ (Icc 0 S.T)
      (fun s t ↦ (stageGeometry L b S X s t).1)
      (fun s t ↦ (stageGeometry L b S X s t).2.1)
      (fun s t ↦ (stageGeometry L b S X s t).2.2) Φ βₐ)
    {n : ℕ} {C : ℝ}
    (hPB : IsPhaseBounded L ρ₀ n C (Icc 0 S.T) X.lam
      (fun s t ↦ (stageGeometry L b S X s t).1)
      (fun s t ↦ (stageGeometry L b S X s t).2.1)
      (fun s t ↦ (stageGeometry L b S X s t).2.2) Φ βₐ)
    (hα : ContDiffOn ℝ ∞ (uncurry X.α) (Slab S.T))
    (hβ : ContDiffOn ℝ ∞ (uncurry X.β) (Slab S.T)) :
    Smooth (Icc 0 S.T) (ball 0 S.R) (stageExponent w L b S X Φ βₐ) := by
  let V := uSet (Icc 0 S.T) ×ˢ ball (0 : ℝ²) S.R
  have hΦ := InnerField.relative_phase_smooth (n := 0) hm₀ (convex_Icc 0 S.T)
    (uniqueDiffOn_Icc hT) (lower_tube hF (by simpa using hj)) hPhase hPB
  have hE := InnerField.exponent_smooth hw hε hR hρ hPhase.smooth_axis hΦ
  let A (p : Q) : ℝ³ × ℝ := (stagePoint L b S X p.1 p.2, p.1.2)
  have hFst : MapsTo (Prod.fst : Q → ℝ × ℝ) V (uSet (Icc 0 S.T)) := fun _ h ↦ h.1
  have hγ := hF.curve.smooth.comp contDiff_fst.contDiffOn hFst
  have h₁ := hF.fst.smooth.comp contDiff_fst.contDiffOn hFst
  have h₂ := hF.snd.smooth.comp contDiff_fst.contDiffOn hFst
  have hC (i : Fin 2) : ContDiff ℝ ∞ (fun p : Q ↦ (S.ε • p.2) i) :=
    (EuclideanSpace.proj i (𝕜 := ℝ)).contDiff.comp (contDiff_snd.const_smul S.ε)
  have hA : ContDiffOn ℝ ∞ A V := by
    refine ((hγ.add ((hC 0).contDiffOn.smul h₁)).add ((hC 1).contDiffOn.smul h₂)).prodMk ?_
    exact (contDiff_snd.comp contDiff_fst).contDiffOn
  have hm : MapsTo A V (Slab S.T) := fun _ h ↦ ⟨mem_univ _,h.1.2⟩
  have hα' := Complex.ofRealCLM.contDiff.comp_contDiffOn (hα.comp hA hm)
  have hβ' := Complex.ofRealCLM.contDiff.comp_contDiffOn (hβ.comp hA hm)
  exact hE.add ((contDiffOn_const.mul hα').sub hβ')

private theorem smooth_symbol (hw : IsVortexProfile w) {m : ℕ} {B a e R T : ℝ}
    {f : (ℝ × ℝ) → ℝ² → ℂ}
    (h : IsFieldSymbol w m B a e (uSet (Icc 0 T)) R f) :
    Smooth (Icc 0 T) (ball 0 R) f := by
  let V := {y : ℝ² | 1 < ‖y‖ ∧ ‖y‖ < R}
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hW : Smooth (Icc 0 T) V (fun _ y ↦ Complex.I * GLSolvability.vortex w y) :=
    (contDiff_const.mul (hw.toGL.contDiff_vortex.comp contDiff_snd)).contDiffOn
  have hψ : Smooth (Icc 0 T) V (psiFamily w f) := by
    refine ((Complex.ofRealCLM.contDiff.comp_contDiffOn h.phase.smooth).add
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn h.amplitude.smooth).const_smul Complex.I)).congr ?_
    intro z _
    change psiFamily w f z.1 z.2 = ((psiFamily w f z.1 z.2).re : ℂ) +
      Complex.I * ((psiFamily w f z.1 z.2).im : ℂ)
    simpa [mul_comm] using (Complex.re_add_im (psiFamily w f z.1 z.2)).symm
  have hf : Smooth (Icc 0 T) V f := by
    refine (hW.mul hψ).congr ?_
    intro z hz
    change f z.1 z.2 = Complex.I * GLSolvability.vortex w z.2 *
      (f z.1 z.2 / (Complex.I * GLSolvability.vortex w z.2))
    have hn : z.2 ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz.2.1)
    exact (mul_div_cancel₀ _ (mul_ne_zero Complex.I_ne_zero (hw.toGL.vortex_ne_zero hn))).symm
  refine (WaveResidual.local_union_smooth isOpen_ball hV h.core.smooth hf).mono (prod_mono_right ?_)
  intro y hy
  by_cases h : ‖y‖ < 5
  · exact Or.inl (mem_ball_zero_iff.mpr h)
  · exact Or.inr ⟨(by norm_num : (1:ℝ) < 5).trans_le (le_of_not_gt h),mem_ball_zero_iff.mp hy⟩

theorem stage_correction_smooth (hw : IsVortexProfile w) (hm₀ : 0 < m₀) (hT : 0 < S.T)
    (hε : 0 < S.ε) (hR : 20 ≤ S.R) (hδ : S.δ ≤ 1) (hRR₁ : S.R ≤ S.δ / S.ε)
    (hj : 4 ≤ j)
    (hF : IsTubeFamily L j M m₀ (Icc 0 S.T) X.lam
      (fun s t ↦ (stageGeometry L b S X s t).1)
      (fun s t ↦ (stageGeometry L b S X s t).2.1)
      (fun s t ↦ (stageGeometry L b S X s t).2.2))
    {m : ℕ} {G : ℝ}
    (hΘ : IsFieldSymbol w m G 0 0 (uSet (Icc 0 S.T)) S.R X.Θ) :
    Smooth (Icc 0 S.T) (ball 0 S.R) (stageCorrection hw L b S X) := by
  obtain ⟨C,hC,p,hFirst⟩ := InnerField.correction_bound (P := ℝ) (L := L) hw 0 hm₀ M
  let G₀ := 1 + |Real.log S.ε|
  have hG₀ : 1 ≤ G₀ := le_add_of_nonneg_right (abs_nonneg _)
  have hLog : |Real.log S.ε| ≤ G₀ := le_add_of_nonneg_left zero_le_one
  have hδε : S.ε * (S.δ / S.ε) ≤ 1 := (mul_div_cancel₀ _ hε.ne').trans_le hδ
  have hF' := hFirst hε hR hRR₁ hδε hG₀ hLog (convex_Icc 0 S.T) (uniqueDiffOn_Icc hT)
    (lower_tube hF (by simpa using hj))
  exact (smooth_symbol hw hF').add (smooth_symbol hw hΘ)

end Stage

end GPFilament.TerminalTube
