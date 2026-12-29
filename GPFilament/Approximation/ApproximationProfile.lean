/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Conclusion.StageTerminal
import GPFilament.Phase.Quantitative
import GPFilament.Approximation.ModulationTime

/-! # The uniform vortex jets and the normal restriction of the terminal profile -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.Approximation

open PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem vortex_jet_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (N : ℕ) :
    ∃ B ≥ 0, ∀ k ≤ N, ∀ s, ∀ y : ℝ², ‖y‖ ≤ 1 →
      ‖iteratedFDeriv ℝ k (fun z : ℝ × ℝ² ↦ vortex w z.2) (s,y)‖ ≤ B := by
  obtain ⟨B,hB,hJ⟩ := compact_model_bound isOpen_univ
    (isCompact_closedBall (0 : ℝ²) 1) (subset_univ _)
    hw.toGL.contDiff_vortex.contDiffOn N
  refine ⟨B,hB,?_⟩
  intro k hk s y hy
  let A := ContinuousLinearMap.snd ℝ ℝ ℝ²
  have H := affine_iterated_bound A.toContinuousAffineMap (f := vortex w) uniqueDiffOn_univ
    uniqueDiffOn_univ (mapsTo_univ _ _) (mem_univ (s,y))
    (hw.toGL.contDiff_vortex.contDiffOn.of_le (by simp : (k : ℕ∞ω) ≤ ∞))
  simp only [iteratedFDerivWithin_univ,ContinuousLinearMap.toContinuousAffineMap_contLinear] at H
  change ‖iteratedFDeriv ℝ k (fun z : ℝ × ℝ² ↦ vortex w z.2) (s,y)‖ ≤
    ‖iteratedFDeriv ℝ k (vortex w) y‖ * ‖A‖^k at H
  exact (H.trans (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ²)))).trans
    (by simpa only [iteratedFDerivWithin_univ, ← vortex_eq w] using hJ k hk y (mem_closedBall_zero_iff.mpr hy))

theorem profile_smooth {L T ε : ℝ} {D : TerminalStage} {t : ℝ} (ht : t ∈ Icc 0 T)
    (hu : IsSlabBounded T D.U) (hΓ : IsEmbeddedFamily L T D.Γ)
    (he : IsOrientedNormalFrame L T D.Γ D.e₁ D.e₂)
    (hβ : ContDiffOn ℝ ∞ (uncurry D.β) (univ ×ˢ Icc 0 T)) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ² ↦ D.profile ε z.1 t z.2) := by
  have hUs := ModulationTime.space_slice hu.1 ht
  have hΓs := (ModulationTime.space_slice hΓ.smooth ht).comp
    (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : ℝ × ℝ² → ℝ))
  have he₁ := (ModulationTime.space_slice he.smooth.1 ht).comp
    (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : ℝ × ℝ² → ℝ))
  have he₂ := (ModulationTime.space_slice he.smooth.2 ht).comp
    (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : ℝ × ℝ² → ℝ))
  have hy (i : Fin 2) : ContDiff ℝ ∞ (fun z : ℝ × ℝ² ↦ (ε • z.2 : ℝ²) i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (contDiff_snd.const_smul ε)
  have hP : ContDiff ℝ ∞ (fun z : ℝ × ℝ² ↦
      tubePoint (D.Γ · t) (D.e₁ · t) (D.e₂ · t) z.1 (ε • z.2)) :=
    (hΓs.add ((hy 0).smul he₁)).add ((hy 1).smul he₂)
  have hβs := Complex.ofRealCLM.contDiff.comp
    ((ModulationTime.space_slice hβ ht).comp
      (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : ℝ × ℝ² → ℝ)))
  exact (Complex.contDiff_exp.comp ((contDiff_const.mul hβs).neg)).mul (hUs.comp hP)

theorem profile_slice_error {w : ℝ → ℝ} {D : TerminalStage} {ε t s : ℝ}
    {y : ℝ²} {B : ℝ}
    (hDiff : DifferentiableAt ℝ (fun z : ℝ × ℝ² ↦ D.profile ε z.1 t z.2 - vortex w z.2) (s,y))
    (hU : DifferentiableAt ℝ (D.profile ε s t) y) (hw : DifferentiableAt ℝ (vortex w) y)
    (h₀ : ‖iteratedFDeriv ℝ 0 (fun z : ℝ × ℝ² ↦ D.profile ε z.1 t z.2 - vortex w z.2) (s,y)‖ ≤ B)
    (h₁ : ‖iteratedFDeriv ℝ 1 (fun z : ℝ × ℝ² ↦ D.profile ε z.1 t z.2 - vortex w z.2) (s,y)‖ ≤ B) :
    ‖D.profile ε s t y - vortex w y‖ +
      ‖fderiv ℝ (D.profile ε s t) y - fderiv ℝ (vortex w) y‖ ≤ 2*B := by
  let A := freezeLeft (J := ℝ²) s
  let f (z : ℝ × ℝ²) := D.profile ε z.1 t z.2 - vortex w z.2
  have hComp := (hDiff.hasFDerivAt.comp y A.hasFDerivAt).fderiv
  change fderiv ℝ (fun z ↦ D.profile ε s t z-vortex w z) y = _ at hComp
  have hEmb : ‖A.contLinear‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ ℝ ℝ²
  have hb : ‖fderiv ℝ f (s,y)‖ ≤ B := by
    rwa [← norm_iteratedFDeriv_one (f := f)]
  have hF : ‖fderiv ℝ (D.profile ε s t) y - fderiv ℝ (vortex w) y‖ ≤ B := by
    rw [← fderiv_sub hU hw]
    change ‖fderiv ℝ (fun z ↦ D.profile ε s t z-vortex w z) y‖ ≤ _
    rw [hComp]
    exact ((ContinuousLinearMap.opNorm_comp_le ..).trans
      (mul_le_of_le_one_right (norm_nonneg _) hEmb)).trans hb
  exact (add_le_add (by simpa only [norm_iteratedFDeriv_zero] using h₀) hF).trans_eq (by ring)

end GPFilament.Approximation
