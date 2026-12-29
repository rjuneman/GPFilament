/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateCoefficientJets
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.MetricSpace.Thickening

/-! # Closed margins for coefficient domains -/

@[expose] public noncomputable section

open Function Set Metric
open scoped ContDiff

namespace GPFilament.Coordinate

variable {L : ℝ} [Fact (0 < L)]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A bound for the spatial derivative lifts to a Lipschitz bound in the circle metric. -/
theorem lipschitz_circle_of_deriv {f : ℝ → E} (hf : IsSmoothPeriodic L f) {B : NNReal}
    (hB : ∀ s, ‖deriv f s‖ ≤ B) : LipschitzWith B (toCircle L f) := by
  have hL : 0 < L := Fact.out
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  obtain ⟨a,ha,ha'⟩ := AddCircle.eq_coe_Ico (x-y)
  let d := if a ≤ L/2 then a else a-L
  have hrep : (d : AddCircle L) = x-y := by
    by_cases h : a ≤ L/2
    · simpa only [d, ite_eq_left h] using ha'
    · simpa [d, h, AddCircle.coe_sub, AddCircle.coe_period] using ha'
  have hd : |d| ≤ L/2 := by
    rw [abs_le]
    by_cases h : a ≤ L/2
    · simpa only [d, ite_eq_left h] using And.intro (by linarith [ha.1]) h
    · have hlt : L / 2 < a := lt_of_not_ge h
      simp only [d, ite_eq_right h]
      exact ⟨by linarith, by linarith [ha.2]⟩
  have hdist : dist x y = |d| := by
    rw [dist_eq_norm, ← hrep]
    exact (AddCircle.norm_coe_eq_abs_iff L hL.ne').2 (by simpa [abs_of_pos hL] using hd)
  obtain ⟨s,_,hs⟩ := AddCircle.eq_coe_Ico y
  have hx : ((s+d : ℝ) : AddCircle L) = x := by
    rw [AddCircle.coe_add,hs,hrep]
    abel
  have hbound := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun a _ ↦ ((hf.smooth.differentiable (by simp) a).hasDerivAt).hasDerivWithinAt)
    (fun a _ ↦ hB a) (mem_univ s) (mem_univ (s+d))
  rw [hdist, ← hx, ← hs, dist_eq_norm, toCircle_apply hf.smooth.continuous hf.periodic,
    toCircle_apply hf.smooth.continuous hf.periodic]
  simpa only [add_sub_cancel_left, Real.norm_eq_abs] using hbound

omit [Fact (0 < L)] in
/-- Uniform bounds and a common Lipschitz constant place circle fields in a compact set. -/
theorem compact_lipschitz_circle [FiniteDimensional ℝ E] (B : NNReal) :
    IsCompact {u : C(AddCircle L, E) | (∀ x, ‖u x‖ ≤ B) ∧ LipschitzWith B u} := by
  let D : Set C(AddCircle L, E) := {u | (∀ x, ‖u x‖ ≤ B) ∧ LipschitzWith B u}
  refine ArzelaAscoli.isCompact_of_equicontinuous D ?_ ?_
  · have he : ContinuousMap.toFun '' D =
        (Set.univ.pi fun _ : AddCircle L ↦ Metric.closedBall (0 : E) B) ∩
          {f : AddCircle L → E | LipschitzWith B f} := by
      ext f
      constructor
      · rintro ⟨u,⟨hu,hl⟩,rfl⟩
        exact ⟨fun x _ ↦ by simpa [Metric.mem_closedBall,dist_zero_right] using hu x,hl⟩
      · rintro ⟨hf,hl⟩
        have hf' (x : AddCircle L) : ‖f x‖ ≤ B := by
          simpa [Metric.mem_closedBall,dist_zero_right] using hf x (mem_univ x)
        exact ⟨⟨f,hl.continuous⟩,⟨hf',hl⟩,rfl⟩
    rw [he]
    exact (isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _).inter_right
      (isClosed_setOfPred_lipschitzWith B)
  · exact (LipschitzWith.uniformEquicontinuous (fun u : D ↦ (u : C(AddCircle L, E))) B
      (fun u ↦ u.property.2)).equicontinuous

/-- A continuous coefficient equal to zero on a compact set is uniformly small on a closed neighbourhood. -/
theorem compact_coefficient_margin {X M : Type*} [PseudoMetricSpace X] [NormedAddCommGroup M]
    {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) {A : X → M}
    (hA : ContinuousOn A U) (hzero : ∀ u ∈ K, A u = 0) {b : ℝ} (hb : 0 < b) :
    ∃ r > 0, cthickening r K ⊆ U ∩ {u | ‖A u‖ < b} := by
  have hO : IsOpen (U ∩ {u | ‖A u‖ < b}) :=
    hA.norm.isOpen_inter_preimage hU isOpen_Iio
  exact hK.exists_cthickening_subset_open hO fun u hu ↦ ⟨hKU hu,by
    change ‖A u‖ < b
    rw [hzero u hu,norm_zero]
    exact hb⟩

end GPFilament.Coordinate
