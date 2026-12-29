/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.StaticLiftCutoffBounds
import GPFilament.Inner.LeadingProfileCommutator
import GPFilament.Approximation.CalculusJets
import GPFilament.Linear.LiftTube

/-! # The spatial jets of the frozen translation cutoff -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament.LiftRate

open LiftStatic LiftSize StaticLift

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²
local notation "e" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

theorem cutoff_vertical_jets (d : ℝ) (hd : 0 < d) :
    ∃ C ≥ 0, ∀ {w K P B μ t}, IsLiftBackground w K P B μ t → B.d = d →
      ∀ p : Q, let χ (p : Q) := (liftCutoff B p : ℂ)
      (∀ j : Fin 2, ‖along (vertical (e j)) χ p‖ ≤ C*B.ε ∧
        ‖along (vertical (e j)) (along (vertical (e j)) χ) p‖ ≤ C*B.ε^2) ∧
      (‖p.2‖ < 7/8*(B.R/4) → ∀ j : Fin 2, along (vertical (e j)) χ p = 0) := by
  obtain ⟨A,hA,hAB⟩ := LeadingProfile.cutoff_jets_complex 2
  let C := A/d+A/d^2
  refine ⟨C,by unfold C; positivity,?_⟩
  intro w K P B μ t H hBd p χ
  let x (y : ℝ²) := (matchingCutoff (B.R/4) y : ℂ)
  have he := H.scales.2.2.2.1
  have hR : 0 < B.R/4 := div_pos (LiftGeometry.radius_pos H.toIsMovingTube) (by norm_num)
  have hR₄ : B.R/4 = d/B.ε := by rw [FilamentData.R,hBd]; ring
  have hx : ContDiff ℝ ∞ x := Complex.ofRealCLM.contDiff.comp (Matching.cutoff_smooth _)
  have hχ : ContDiff ℝ ∞ χ := hx.comp contDiff_snd
  have h₁ (p : Q) (v : ℝ²) : along (vertical v) χ p = fderiv ℝ x p.2 v :=
    along_vertical_eq (g := fun _ y ↦ x y) (p := p) v (hχ.differentiable (by simp) p)
  have h₂ (v : ℝ²) : along (vertical v) (along (vertical v) χ) p = iteratedFDeriv ℝ 2 x p.2 (fun _ ↦ v) := by
    have H := along_vertical_eq (g := fun s y ↦ along (vertical v) χ (s,y)) (p := p) v
      ((along_smooth contDiffAt_const hχ.contDiffAt).differentiableAt (by simp))
    change _ = _ at H
    change along (vertical v) (along (vertical v) χ) p = fderiv ℝ (fun y ↦ along (vertical v) χ (p.1,y)) p.2 v at H
    rw [H]
    simp_rw [h₁]
    have h := SymbolCalculus.normalOp_iterated_apply isOpen_univ hx.contDiffOn
      (mem_univ p.2) (Fin.init (fun _ : Fin 2 ↦ v)) v
    rwa [iteratedFDeriv_one_apply,Fin.snoc_init_self] at h
  have hDx : ‖fderiv ℝ x p.2‖ ≤ (A/d)*B.ε := by
    have h := hAB hR 1 (by decide) p.2
    change ‖iteratedFDeriv ℝ 1 x p.2‖ ≤ A*(B.R/4)⁻¹^1 at h
    rw [norm_iteratedFDeriv_one,hR₄,inv_div,pow_one] at h
    exact h.trans_eq (by ring)
  have hD₂x : ‖iteratedFDeriv ℝ 2 x p.2‖ ≤ (A/d^2)*B.ε^2 := by
    have h := hAB hR 2 (by decide) p.2
    change ‖iteratedFDeriv ℝ 2 x p.2‖ ≤ A*(B.R/4)⁻¹^2 at h
    rw [hR₄,inv_div] at h
    exact h.trans_eq (by ring)
  refine ⟨?_,?_⟩
  · intro j
    have hunit : ‖e j‖ = 1 := by simp
    constructor
    · rw [h₁]
      refine ((fderiv ℝ x p.2).le_opNorm _).trans ?_
      rw [hunit,mul_one]
      exact hDx.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) he.le)
    · rw [h₂]
      refine ((iteratedFDeriv ℝ 2 x p.2).le_opNorm _).trans ?_
      simp only [hunit,Finset.prod_const_one,mul_one]
      exact hD₂x.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (sq_nonneg _))
  · intro hp j
    have hlocal : x =ᶠ[𝓝 p.2] fun _ ↦ (1:ℂ) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hp] with y hy
      change ((matchingCutoff (B.R/4) y : ℝ) : ℂ) = _
      rw [Matching.cutoff_one hR hy.le,Complex.ofReal_one]
    rw [h₁,hlocal.fderiv_eq]
    simp

end GPFilament.LiftRate

end
