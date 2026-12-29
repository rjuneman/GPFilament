/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.InverseLocal
public import GPFilament.Planar.InverseFamilies

/-! # Parameter dependence of the normalized low-growth inverse -/

@[expose] public noncomputable section

open Set
open scoped ContDiff Laplacian

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Matching

theorem lowInverse_localBounds {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    PlanarLocalBounds (normalizedLowInverse hw) := by
  intro R S m
  obtain ⟨B,hB,hvalue⟩ := exists_normalizedLowInverse_bound hw R (S + m)
  obtain ⟨D,hD,hjet⟩ := exists_core_derivative_bound (contDiff_linearizedPotential hw) m S
  refine ⟨D * max B 1, mul_nonneg hD (hB.trans (le_max_left ..)), ?_⟩
  intro h A hA hR hh j hj y hy
  have hv := normalizedLowInverse_spec hw h
  have hA' : 0 ≤ max B 1 * A := by positivity
  have hp : ∀ x, ‖(h : ℝ² → ℂ) x‖ ≤ A := by
    intro x
    simpa only [norm_iteratedFDeriv_zero] using hh 0 (Nat.zero_le _) x
  have hb : ∀ x, ‖x‖ ≤ S + m → ‖normalizedLowInverse hw h x‖ ≤ max B 1 * A :=
    fun x hx ↦ (hvalue h A hA hR hp x hx).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hA)
  have he x : Δ (normalizedLowInverse hw h) x +
      linearizedPotential w x (normalizedLowInverse hw h x) = (h : ℝ² → ℂ) x := by
    rw [← linearizedOp_eq]
    exact hv.2.1 x
  have hs : ∀ k ≤ m, ∀ x : ℝ², ‖x‖ ≤ S + m →
      ‖iteratedFDeriv ℝ k (h : ℝ² → ℂ) x‖ ≤ max B 1 * A :=
    fun k hk x _ ↦ (hh k hk x).trans (le_mul_of_one_le_left hA (le_max_right ..))
  calc
    _ ≤ D * (max B 1 * A) := hjet hA' hv.1 (PlanarSource.smooth h) he hb hs j hj y hy
    _ = _ := by ring

end Matching

/-- Smooth families commute with the linear normalized low-growth inverse. -/
theorem normalizedLowInverse_family {w : ℝ → ℝ} (hw : IsVortexProfile w)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P} {R : ℝ}
    {H : P → planarSource} (hconv : Convex ℝ U) (hU : UniqueDiffOn ℝ U)
    (hH : ContDiffOn ℝ ∞ (fun z : P × ℝ² ↦ (H z.1 : ℝ² → ℂ) z.2) (U ×ˢ univ))
    (hs : ∀ a ∈ U, ∀ y, R ≤ ‖y‖ → (H a : ℝ² → ℂ) y = 0) :
    ContDiffOn ℝ ∞ (fun z : P × ℝ² ↦ normalizedLowInverse hw (H z.1) z.2) (U ×ˢ univ) ∧
      ∀ a ∈ U, ∀ (v : P) (H' : planarSource),
        (∀ y, (H' : ℝ² → ℂ) y = fderivWithin ℝ (fun a ↦ (H a : ℝ² → ℂ) y) U a v) →
        ∀ y, fderivWithin ℝ (fun a ↦ normalizedLowInverse hw (H a) y) U a v =
          normalizedLowInverse hw H' y :=
  planarInverse_smooth_family (fun h ↦ (normalizedLowInverse_spec hw h).1)
    (Matching.lowInverse_localBounds hw) hconv hU hH hs

end GPFilament

end
