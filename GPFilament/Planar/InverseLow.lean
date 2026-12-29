/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.InverseNormal
import GPFilament.Planar.InverseKernelWeights
import all GLSolvability.Proof.Assembly
import GLSolvability.Proof.ModeRemainder.FiniteDirichlet

/-! # The normalized inverse with low growth -/

@[expose] public section

open MeasureTheory Set Filter Function Metric
open scoped ContDiff Topology InnerProductSpace

set_option autoImplicit false

noncomputable section

namespace GPFilament

open GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The normalized solution with at most linear phase and bounded amplitude. -/
def IsNormalizedLowSolution (w : ℝ → ℝ) (h : planarSource) (u : ℝ² → ℂ) : Prop :=
  ContDiff ℝ ∞ u ∧ (∀ x, linearizedOp w u x = (h : ℝ² → ℂ) x) ∧
    HasLowGrowth w u ∧ PlanarNormalized w u

theorem IsNormalizedLowSolution.unique {w : ℝ → ℝ} (hw : IsVortexProfile w) {h : planarSource}
    {u v : ℝ² → ℂ} (hu : IsNormalizedLowSolution w h u) (hv : IsNormalizedLowSolution w h v) : u = v :=
  eq_of_normalized_low_solutions hw hu.1 hv.1 (fun x => (hu.2.1 x).trans (hv.2.1 x).symm)
    hu.2.2.1 hv.2.2.1 hu.2.2.2 hv.2.2.2

theorem exists_normalizedLowSolution {w : ℝ → ℝ} (hw : IsVortexProfile w) (h : planarSource) :
    ∃ u, IsNormalizedLowSolution w h u := by
  obtain ⟨u, hu, he, hl⟩ := PlanarSource.exists_low_solution h hw
  obtain ⟨a, b, hn⟩ := exists_normalizing_kernel hw hu.continuous
  have hk := contDiff_kernelField hw a b
  refine ⟨u - kernelField w a b, hu.sub hk, fun x => ?_, hl.sub (hasLowGrowth_kernelField hw a b), hn⟩
  rw [linearizedOp_sub_of_smooth hu hk, linearizedOp_kernelField hw, sub_zero, he]

/-- The linear inverse determined by the two normalizations and low growth. -/
def normalizedLowInverse {w : ℝ → ℝ} (hw : IsVortexProfile w) : planarSource →ₗ[ℝ] (ℝ² → ℂ) where
  toFun h := (exists_normalizedLowSolution hw h).choose
  map_add' h k := by
    have hh := (exists_normalizedLowSolution hw h).choose_spec
    have hk := (exists_normalizedLowSolution hw k).choose_spec
    apply ((exists_normalizedLowSolution hw (h + k)).choose_spec).unique hw
    refine ⟨hh.1.add hk.1, fun x => ?_, hh.2.2.1.add hk.2.2.1,
      hh.2.2.2.add hw hh.1.continuous hk.1.continuous hk.2.2.2⟩
    rw [linearizedOp_add (hh.1.of_le (by simp)) (hk.1.of_le (by simp)), hh.2.1, hk.2.1]
    rfl
  map_smul' c h := by
    have hh := (exists_normalizedLowSolution hw h).choose_spec
    change (exists_normalizedLowSolution hw (c • h)).choose = c • (exists_normalizedLowSolution hw h).choose
    apply ((exists_normalizedLowSolution hw (c • h)).choose_spec).unique hw
    refine ⟨hh.1.const_smul c, fun x => ?_, hh.2.2.1.smul c, hh.2.2.2.smul c⟩
    rw [linearizedOp_smul (hh.1.contDiffAt.of_le (by simp)) c, hh.2.1]
    rfl

theorem normalizedLowInverse_spec {w : ℝ → ℝ} (hw : IsVortexProfile w) (h : planarSource) :
    IsNormalizedLowSolution w h (normalizedLowInverse hw h) :=
  (exists_normalizedLowSolution hw h).choose_spec

end GPFilament
