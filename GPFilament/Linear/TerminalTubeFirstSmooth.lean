/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TerminalTubeFirstCorrection
import GPFilament.Approximation.InnerFieldSmooth

/-! # Smoothness of the first matching correction in the slow variables -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.TerminalTube

open PhaseKernel ProfileUpdate InnerField LeadingProfile

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem first_frame_smooth {w : ℝ → ℝ} (hw : IsVortexProfile w) {T ε R R₁ : ℝ}
    (hR₁ : 8 ≤ R₁) {k b : ℝ → ℝ → ℝ²}
    (hk : ContDiffOn ℝ ∞ (uncurry k) (uSet (Icc 0 T)))
    (hb : ContDiffOn ℝ ∞ (uncurry b) (uSet (Icc 0 T))) :
    ContDiffOn ℝ ∞ (uncurry (correctionFromFrame hw ε R R₁ (uncurry k) (uncurry b)))
      (uSet (Icc 0 T) ×ˢ (univ : Set ℝ²)) := by
  let V := uSet (Icc 0 T) ×ˢ (univ : Set ℝ²)
  have hc : ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ) × ℝ² ↦
      (matchingCutoff (R/2) z.2 : ℂ)) V :=
    (Complex.ofRealCLM.contDiff.comp ((Matching.cutoff_smooth _).comp contDiff_snd)).contDiffOn
  have H (i : Fin 2) : ContDiffOn ℝ ∞
      (fun z : (ℝ × ℝ) × ℝ² ↦ (k z.1.1 z.1.2 i) • firstProfile hw R₁ i z.2) V := by
    obtain ⟨_,h,_⟩ := firstProfile_spec hw hR₁ i
    exact (((EuclideanSpace.proj i (𝕜 := ℝ)).contDiff.comp_contDiffOn hk).comp
      (s := V) contDiff_fst.contDiffOn (fun _ hz ↦ hz.1)).smul (h.1.comp contDiff_snd).contDiffOn
  have G (i : Fin 2) : ContDiffOn ℝ ∞
      (fun z : (ℝ × ℝ) × ℝ² ↦ (b z.1.1 z.1.2 i) • (-coreBasis w i z.2)) V := by
    exact (((EuclideanSpace.proj i (𝕜 := ℝ)).contDiff.comp_contDiffOn hb).comp
      (s := V) contDiff_fst.contDiffOn (fun _ hz ↦ hz.1)).smul
        ((core_slice_smooth hw (EuclideanSpace.single i 1)).neg.comp contDiff_snd).contDiffOn
  refine (hc.mul ((contDiffOn_const (c := (ε:ℂ))).mul (((H 0).add (H 1)).add ((G 0).add (G 1))))).congr ?_
  intro z _
  simp only [uncurry,correctionFromFrame,firstCorrection_sum,Fin.sum_univ_two]

end GPFilament.TerminalTube
