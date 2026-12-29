/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftBackgroundMaterial
import GPFilament.Linear.MovingOperator
import GPFilament.Approximation.ModulationTime

/-! # Joint velocity regularity and derivatives of its divergence -/

@[expose] public noncomputable section

open Set Metric Function ContinuousLinearMap
open scoped ContDiff InnerProductSpace

namespace GPFilament.LiftBackground

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e" => fun i : Fin 3 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ³)

theorem velocity_smooth {B : FilamentData} {K t : ℝ} (h : IsGaugeBackground K B t) :
    ContDiffOn ℝ ∞ (uncurry B.Y) (univ ×ˢ Icc 0 B.T) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp_contDiffOn
  apply contDiffOn_pi.mpr
  intro i
  exact Complex.reCLM.contDiff.comp_contDiffOn (h.smooth.1 i).1

theorem gauge_smooth {B : FilamentData} {K t : ℝ} (h : IsGaugeBackground K B t) :
    ContDiffOn ℝ ∞ (uncurry B.θ) (univ ×ˢ Icc 0 B.T) :=
  Complex.reCLM.contDiff.comp_contDiffOn h.smooth.2.1

def traceMap : (ℝ³ →L[ℝ] ℝ³) →L[ℝ] ℝ :=
  ∑ i : Fin 3, (EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℝ ℝ³ (e i))

theorem traceMap_eq (A : ℝ³ →L[ℝ] ℝ³) : traceMap A = ∑ i : Fin 3, A (e i) i := by
  simp [traceMap]

theorem norm_traceMap : ‖traceMap‖ ≤ 3 := by
  refine traceMap.opNorm_le_bound (by norm_num) fun A ↦ ?_
  rw [traceMap_eq]
  refine (norm_sum_le _ _).trans ?_
  have h (i : Fin 3) : ‖A (e i) i‖ ≤ ‖A‖ :=
    (PiLp.norm_apply_le (A (e i)) i).trans ((A.le_opNorm _).trans_eq (by simp))
  simpa [Finset.card_univ, nsmul_eq_mul] using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ h i)

theorem divergence_spatial {B : FilamentData} {K t : ℝ} (h : IsGaugeBackground K B t)
    (ht : t ∈ Icc 0 B.T) (he : 0 < B.ε) (x : ℝ³) :
    |fieldDivergence (B.Y · t) x| ≤ 3 * K ∧
      ‖fderiv ℝ (fieldDivergence (B.Y · t)) x‖ ≤ 3 * K * B.ε := by
  have heq : fieldDivergence (B.Y · t) = traceMap ∘ fderiv ℝ (B.Y · t) :=
    funext fun _ ↦ (traceMap_eq _).symm
  have hY := ModulationTime.space_slice (velocity_smooth h) ht
  have hd := (hY.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have hK := (norm_nonneg _).trans (velocity_low h he x).2.1
  constructor
  · rw [heq,Function.comp_apply,← Real.norm_eq_abs]
    exact (traceMap.le_opNorm _).trans
      (mul_le_mul norm_traceMap (velocity_low h he x).2.1 (norm_nonneg _) (by norm_num))
  · rw [heq,(traceMap.hasFDerivAt.comp x hd.hasFDerivAt).fderiv]
    have H := velocity_low h he x
    have H' : ‖fderiv ℝ (fderiv ℝ (B.Y · t)) x‖ ≤ K * B.ε := by
      rw [← norm_iteratedFDeriv_one (𝕜 := ℝ) (f := fderiv ℝ (B.Y · t)),
        norm_iteratedFDeriv_fderiv]
      exact H.2.2.1
    exact ((traceMap.opNorm_comp_le _).trans
      (mul_le_mul norm_traceMap H' (norm_nonneg _) (by norm_num))).trans_eq (by ring)

theorem velocity_diff_bound {B : FilamentData} {K t : ℝ} (h : IsGaugeBackground K B t)
    (ht : t ∈ Icc 0 B.T) (he : 0 < B.ε) (x z : ℝ³) :
    ‖fderiv ℝ (B.Y · t) x - fderiv ℝ (B.Y · t) z‖ ≤ (K * B.ε) * ‖x - z‖ := by
  have hY := ModulationTime.space_slice (velocity_smooth h) ht
  have hd := (hY.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have he₂ (z : ℝ³) : ‖fderiv ℝ (fderiv ℝ (B.Y · t)) z‖ ≤ K * B.ε := by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ) (f := fderiv ℝ (B.Y · t)),
      norm_iteratedFDeriv_fderiv]
    exact (velocity_low h he z).2.2.1
  exact (convex_univ : Convex ℝ (univ : Set ℝ³)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hd z) (fun z _ ↦ he₂ z) (mem_univ z) (mem_univ x)

theorem point_rate {B : FilamentData} {K t : ℝ} (h : IsMovingTube K B) (ht : t ∈ Icc 0 B.T)
    (s : ℝ) (y : ℝ²) :
    HasDerivWithinAt (fun τ ↦ B.point τ s y)
      (B.ε⁻¹ • derivWithin (B.γ s) (Icc 0 B.T) t +
        y 0 • derivWithin (B.e₁ s) (Icc 0 B.T) t +
        y 1 • derivWithin (B.e₂ s) (Icc 0 B.T) t) (Icc 0 B.T) t := by
  have hDeriv (f : ℝ → ℝ → ℝ³) (hf : f ∈ ({B.γ,B.e₁,B.e₂} : Set (ℝ → ℝ → ℝ³))) :=
    ((ModulationTime.time_slice (h.frameSmooth f hf) s t ht).differentiableWithinAt
      (by simp)).hasDerivWithinAt
  exact (((hDeriv B.γ (by simp)).const_smul B.ε⁻¹).add
    ((hDeriv B.e₁ (by simp)).const_smul (y 0))).add ((hDeriv B.e₂ (by simp)).const_smul (y 1))

theorem material_velocity {B : FilamentData} {K t : ℝ} (h : IsMovingTube K B)
    (hg : IsGaugeBackground K B t) (ht : t ∈ Icc 0 B.T) (s : ℝ) {y : ℝ²}
    (hy : ‖y‖ < 5 * B.d / B.ε) :
    B.Y (B.point t s y) t = B.ε⁻¹ • derivWithin (B.γ s) (Icc 0 B.T) t +
      y 0 • derivWithin (B.e₁ s) (Icc 0 B.T) t + y 1 • derivWithin (B.e₂ s) (Icc 0 B.T) t :=
  ((hg.material t ht s y (mem_ball_zero_iff.mpr hy)).1.derivWithin (uniqueDiffOn_Icc h.positive.2.1 t ht)).symm.trans
    ((point_rate h ht s y).derivWithin (uniqueDiffOn_Icc h.positive.2.1 t ht))

end GPFilament.LiftBackground
