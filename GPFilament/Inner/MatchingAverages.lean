/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.InverseSource
public import GLSolvability.Proof.Fourier.LowModes
import GPFilament.Phase.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! # Smooth angular averages and their Cartesian jets -/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Function
open scoped ContDiff InnerProductSpace Real Topology Interval

namespace GPFilament.Matching

open EuclideanSpace GLSolvability PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

def circleAverage {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ² → ℝ → F) (x : ℝ²) : F :=
  (2 * π)⁻¹ • ∫ t in -π..π, f x t

theorem rotation_joint :
    ContDiff ℝ ∞ (fun z : ℝ² × ℝ ↦ planeRotation (-z.2) z.1) := by
  let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm
  have hc (i : Fin 2) : ContDiff ℝ ∞ (fun z : ℝ² × ℝ ↦ z.1 i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
      (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : ℝ² × ℝ → ℝ²))
  have h₀ : ContDiff ℝ ∞ (fun z : ℝ² × ℝ ↦
      Real.cos (-z.2) * z.1 0 - Real.sin (-z.2) * z.1 1) :=
    ((Real.contDiff_cos.comp contDiff_snd.neg).mul (hc 0)).sub
      ((Real.contDiff_sin.comp contDiff_snd.neg).mul (hc 1))
  have h₁ : ContDiff ℝ ∞ (fun z : ℝ² × ℝ ↦
      Real.sin (-z.2) * z.1 0 + Real.cos (-z.2) * z.1 1) :=
    ((Real.contDiff_sin.comp contDiff_snd.neg).mul (hc 0)).add
      ((Real.contDiff_cos.comp contDiff_snd.neg).mul (hc 1))
  simp_rw [planeRotation_apply]
  apply e.contDiff.comp
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact h₀
  · exact h₁

theorem rotation_maps_compl {z : ℝ² × ℝ} (hz : z.1 ∈ ({0}ᶜ : Set ℝ²)) :
    planeRotation (-z.2) z.1 ∈ ({0}ᶜ : Set ℝ²) := by
  have hz' : z.1 ≠ 0 := mem_compl_singleton_iff.mp hz
  exact mem_compl_singleton_iff.mpr (fun he ↦ hz' ((planeRotation (-z.2)).injective
    (he.trans ((planeRotation (-z.2)).map_zero).symm)))

theorem circleAverage_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : ℝ² → ℝ → F} {U : Set ℝ²} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ (uncurry f) (U ×ˢ univ)) :
    ContDiffOn ℝ ∞ (circleAverage f) U := by
  have hπ : -π < π := by linarith [Real.pi_pos]
  have h := interval_integral_contDiffOn (S := univ) (U := U) convex_univ hU
    (by simpa only [univ_inter] using hU.uniqueDiffOn) hπ
    (hf.mono (by simp only [univ_inter]; exact Set.prod_mono_right (subset_univ _)))
  have hh : ContDiffOn ℝ ∞ (fun x ↦ ∫ t in -π..π, f x t) U := by
    simpa only [univ_inter] using h
  change ContDiffOn ℝ ∞ (fun x ↦ (2*π)⁻¹ • ∫ t in -π..π, f x t) U
  exact hh.const_smul ((2 * π)⁻¹)

theorem circleAverage_jet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : ℝ² → ℝ → F} {U : Set ℝ²} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ (uncurry f) (U ×ˢ univ)) {x : ℝ²} (hx : x ∈ U)
    {j : ℕ} {M : ℝ} (hM : ∀ t, ‖iteratedFDeriv ℝ j (f · t) x‖ ≤ M) :
    ‖iteratedFDeriv ℝ j (circleAverage f) x‖ ≤ M := by
  have hπ : -π < π := by linarith [Real.pi_pos]
  have D := interval_integral_iterated (S := univ) (U := U) convex_univ hU
    (by simpa only [univ_inter] using hU.uniqueDiffOn) hπ (n := j)
    ((hf.of_le (by simp : (j:ℕ∞ω) ≤ ∞)).mono
      (by simp only [univ_inter]; exact Set.prod_mono_right (subset_univ _)))
    (show x ∈ univ ∩ U from ⟨mem_univ _,hx⟩)
  simp_rw [univ_inter,iteratedFDerivWithin_of_isOpen _ hU hx] at D
  let f' (x : ℝ²) := ∫ t in -π..π, f x t
  have hs : ContDiffAt ℝ ∞ f' x := by
    have H := interval_integral_contDiffOn (S := univ) (U := U) convex_univ hU
      (by simpa only [univ_inter] using hU.uniqueDiffOn) hπ
      (hf.mono (by simp only [univ_inter]; exact Set.prod_mono_right (subset_univ _)))
    have hh : ContDiffOn ℝ ∞ f' U := by simpa only [univ_inter] using H
    exact (hh x hx).contDiffAt (hU.mem_nhds hx)
  change ‖iteratedFDeriv ℝ j ((2*π)⁻¹ • f') x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply (hs.of_le (by simp)),norm_smul,
    Real.norm_of_nonneg (by positivity)]
  change iteratedFDeriv ℝ j f' x = _ at D
  rw [D]
  have H := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -π) (b := π) (fun t _ ↦ hM t)
  rw [show π - -π = 2*π by ring,abs_of_pos (by positivity)] at H
  exact (mul_le_mul_of_nonneg_left H (by positivity)).trans_eq (by field_simp [Real.pi_ne_zero])

theorem rotation_jet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ² → F} (t : ℝ) (x : ℝ²) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun y ↦ f (planeRotation t y)) x‖ =
      ‖iteratedFDeriv ℝ j f (planeRotation t x)‖ :=
  (planeRotation t).norm_iteratedFDeriv_comp_right f x j

def weightedRotation (h : ℝ² → ℂ) (x : ℝ²) (t : ℝ) : ℂ :=
  Complex.exp (t * Complex.I) * h (planeRotation (-t) x)

theorem weightedRotation_smooth {h : ℝ² → ℂ} (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (uncurry (weightedRotation h)) :=
  ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).cexp.mul
    (hh.comp rotation_joint)

theorem weightedRotation_jet {h : ℝ² → ℂ} (hh : ContDiff ℝ ∞ h)
    (x : ℝ²) (t : ℝ) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (weightedRotation h · t) x‖ =
      ‖iteratedFDeriv ℝ j h (planeRotation (-t) x)‖ := by
  have hf : ContDiff ℝ ∞ (fun y : ℝ² ↦ h (planeRotation (-t) y)) :=
    hh.comp (planeRotation (-t)).toContinuousLinearEquiv.contDiff
  change ‖iteratedFDeriv ℝ j (Complex.exp (t*Complex.I) • (fun y ↦ h (planeRotation (-t) y))) x‖ = _
  rw [iteratedFDeriv_const_smul_apply (hf.contDiffAt.of_le (by simp)),
    norm_smul,Complex.norm_exp_ofReal_mul_I,one_mul,rotation_jet]

theorem modeZero_average (h : ℝ² → ℂ) : modeZeroProjection h = circleAverage (weightedRotation h) := by
  funext x
  simp [modeZeroProjection,rotationAverage,circleAverage,weightedRotation]

end GPFilament.Matching

end
