/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.InverseSource
public import GPFilament.Planar.InverseCompactCurry
public import Mathlib.Analysis.Normed.Module.Basic
import GPFilament.Planar.InverseClosedRange
import Mathlib.Analysis.Calculus.ContDiff.Comp
import all Mathlib.Analysis.Normed.Module.Multilinear.Curry

/-! # Finite jets of families with fixed compact support -/

@[expose] public section

open Set Filter Function Metric
open scoped ContDiff Topology

set_option autoImplicit false

noncomputable section

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {P F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem contDiffOn_iteratedFDeriv_spatialSlice {U : Set P} {G : P → ℝ² → F}
    (hG : ContDiffOn ℝ ∞ (fun z : P × ℝ² => G z.1 z.2) (U ×ˢ univ)) (j : ℕ) :
    ContDiffOn ℝ ∞ (fun z : P × ℝ² => iteratedFDeriv ℝ j (G z.1) z.2) (U ×ˢ univ) := by
  induction j with
  | zero =>
    let L := (continuousMultilinearCurryFin0 ℝ ℝ² F).symm.toContinuousLinearEquiv.toContinuousLinearMap
    exact (L.contDiff.comp_contDiffOn hG).congr (fun z _ => by rw [iteratedFDeriv_zero_eq_comp]; rfl)
  | succ j ih =>
    let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => ℝ²) F).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have h := ContDiffOn.fderiv_right (f := fun a => iteratedFDeriv ℝ j (G a)) isOpen_univ
      (show ContDiffOn ℝ (∞ + 1) _ (U ×ˢ univ) by simpa only [ENat.coe_top_add_one, Function.uncurry_def] using ih)
    exact (L.contDiff.comp_contDiffOn h).congr (fun z _ => by rw [iteratedFDeriv_succ_eq_comp_left]; rfl)

/-- Smooth compact sources whose support is contained in the fixed disk. -/
def supportedPlanarSource (R : ℝ) : Submodule ℝ planarSource where
  carrier := {h | ∀ x : ℝ², R < ‖x‖ → (h : ℝ² → ℂ) x = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' ha hb x hx := by change _ + _ = (0 : ℂ); rw [ha x hx, hb x hx, add_zero]
  smul_mem' c h hh x hx := by change c • (h : ℝ² → ℂ) x = 0; rw [hh x hx, smul_zero]

theorem supportedPlanarSource_zero {R : ℝ} (h : supportedPlanarSource R) {x : ℝ²} (hx : R < ‖x‖) :
    ((h : planarSource) : ℝ² → ℂ) x = 0 :=
  h.2 x hx

theorem supportedPlanarSource_iteratedFDeriv_zero {R : ℝ} (h : supportedPlanarSource R)
    {x : ℝ²} (hx : R < ‖x‖) (j : ℕ) : iteratedFDeriv ℝ j ((h : planarSource) : ℝ² → ℂ) x = 0 := by
  have he : ((h : planarSource) : ℝ² → ℂ) =ᶠ[𝓝 x] 0 := by
    filter_upwards [isOpen_lt continuous_const continuous_norm |>.mem_nhds hx] with y hy
    exact supportedPlanarSource_zero h hy
  rw [(he.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply]

/-- The spatial derivatives through a fixed order on the closed disk. -/
abbrev PlanarJet (R : ℝ) (m : ℕ) :=
  (j : Fin (m + 1)) → C(closedBall (0 : ℝ²) R, ℝ² [×(j : ℕ)]→L[ℝ] ℂ)

instance compact_closedPlanarDisk (R : ℝ) : CompactSpace (closedBall (0 : ℝ²) R) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)

def planarJet {R : ℝ} (m : ℕ) : supportedPlanarSource R →ₗ[ℝ] PlanarJet R m where
  toFun h j :=
    ⟨fun x => iteratedFDeriv ℝ j ((h : planarSource) : ℝ² → ℂ) x,
      ((PlanarSource.smooth h).continuous_iteratedFDeriv (by simp)).comp continuous_subtypeVal⟩
  map_add' h k := by
    ext j x u
    change iteratedFDeriv ℝ (j : ℕ) (((h : planarSource) : ℝ² → ℂ) + ((k : planarSource) : ℝ² → ℂ)) x u = _
    rw [iteratedFDeriv_add_apply (PlanarSource.smooth h |>.contDiffAt.of_le (by simp))
      (PlanarSource.smooth k |>.contDiffAt.of_le (by simp))]
    rfl
  map_smul' c h := by
    ext j x u
    change iteratedFDeriv ℝ (j : ℕ) (c • ((h : planarSource) : ℝ² → ℂ)) x u = _
    rw [iteratedFDeriv_const_smul_apply (PlanarSource.smooth h |>.contDiffAt.of_le (by simp))]
    rfl

theorem norm_iteratedFDeriv_le_planarJet {R : ℝ} {m : ℕ} (h : supportedPlanarSource R)
    (j : ℕ) (hj : j ≤ m) (x : ℝ²) :
    ‖iteratedFDeriv ℝ j ((h : planarSource) : ℝ² → ℂ) x‖ ≤ ‖planarJet m h‖ := by
  by_cases hx : x ∈ closedBall (0 : ℝ²) R
  · let i : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    exact (ContinuousMap.norm_coe_le_norm (planarJet m h i) ⟨x, hx⟩).trans (norm_le_pi_norm (planarJet m h) i)
  · rw [supportedPlanarSource_iteratedFDeriv_zero h (lt_of_not_ge (fun hx' => hx (mem_closedBall_zero_iff.mpr hx'))) j, norm_zero]
    exact norm_nonneg _

abbrev ClosedPlanarJet (R : ℝ) (m : ℕ) : Submodule ℝ (PlanarJet R m) :=
  (LinearMap.range (planarJet (R := R) m)).topologicalClosure

set_option synthInstance.maxHeartbeats 150000 in
instance normedAddCommGroup_closedPlanarJet (R : ℝ) (m : ℕ) :
    NormedAddCommGroup ↥(ClosedPlanarJet R m) :=
  Submodule.normedAddCommGroup (𝕜 := ℝ) (E := PlanarJet R m) (ClosedPlanarJet R m)

set_option synthInstance.maxHeartbeats 150000 in
instance normedSpace_closedPlanarJet (R : ℝ) (m : ℕ) : NormedSpace ℝ ↥(ClosedPlanarJet R m) :=
  Submodule.normedSpace (R := ℝ) (E := PlanarJet R m) (ClosedPlanarJet R m)

/-- The closure of the finite source jets, with the norm inherited from the jet space. -/
abbrev ClosedPlanarJetSpace (R : ℝ) (m : ℕ) : Type := ULift.{0} ↥(ClosedPlanarJet R m)

def closedPlanarJetEquiv (R : ℝ) (m : ℕ) : ClosedPlanarJetSpace R m ≃L[ℝ] ↥(ClosedPlanarJet R m) :=
  ContinuousLinearEquiv.ulift

def closedPlanarJetRaw {R : ℝ} (m : ℕ) : supportedPlanarSource R →ₗ[ℝ] ClosedPlanarJet R m :=
  (planarJet m).codRestrict _ (fun h => Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ h))

def closedPlanarJet {R : ℝ} (m : ℕ) : supportedPlanarSource R →ₗ[ℝ] ClosedPlanarJetSpace R m :=
  (closedPlanarJetEquiv R m).symm.toLinearEquiv.toLinearMap.comp (closedPlanarJetRaw m)

theorem denseRange_closedPlanarJet {R : ℝ} (m : ℕ) : DenseRange (closedPlanarJet (R := R) m) := by
  let J := LinearMap.range (planarJet (R := R) m)
  have h : DenseRange (Set.inclusion (Submodule.le_topologicalClosure J)) :=
    (denseRange_inclusion_iff (Submodule.le_topologicalClosure J)).2 (fun _ hx => hx)
  have hd : DenseRange (closedPlanarJetRaw (R := R) m) :=
    h.comp (Set.rangeFactorization_surjective (f := planarJet (R := R) m)).denseRange (continuous_inclusion _)
  let F := (closedPlanarJetEquiv R m).symm
  exact F.surjective.denseRange.comp hd F.continuous

theorem contDiffOn_closedPlanarJet_family {U : Set P} {R : ℝ} (hR : 0 < R)
    (hU : Convex ℝ U) (hu : UniqueDiffOn ℝ U) (m : ℕ) {H : P → supportedPlanarSource R}
    (hH : ContDiffOn ℝ ∞ (fun z : P × ℝ² => ((H z.1 : planarSource) : ℝ² → ℂ) z.2) (U ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun a => closedPlanarJet m (H a)) U := by
  let V := closedBall (0 : ℝ²) R
  have hdi : UniqueDiffOn ℝ V := uniqueDiffOn_convex (convex_closedBall (0 : ℝ²) R) (by
    rw [interior_closedBall _ hR.ne']
    exact ⟨0, mem_ball_self hR⟩)
  have hJ (j : Fin (m + 1)) : ContDiffOn ℝ ∞
      (fun z : P × ℝ² => iteratedFDeriv ℝ j ((H z.1 : planarSource) : ℝ² → ℂ) z.2) (U ×ˢ V) :=
    (contDiffOn_iteratedFDeriv_spatialSlice (G := fun a => ((H a : planarSource) : ℝ² → ℂ)) hH j).mono
      (prod_mono_right (subset_univ _))
  have hs : ContDiffOn ℝ ∞ (fun a => planarJet m (H a)) U := by
    rw [contDiffOn_pi]
    intro j
    refine (contDiffOn_compactCurry hU hu (isCompact_closedBall _ _) hdi (hJ j)).congr (fun a ha => ?_)
    ext x v
    rw [compactCurry_apply _ ha]
    rfl
  rw [contDiffOn_infty]
  intro n
  have ht := contDiffOn_closedSubmodule (ClosedPlanarJet R m) isClosed_closure hu n
    (f := fun a => planarJet m (H a)) (g := fun a => closedPlanarJetRaw m (H a))
    (hs.of_le (by simp)) (fun _ _ => rfl)
  exact (closedPlanarJetEquiv R m).symm.contDiff.comp_contDiffOn ht

end GPFilament
