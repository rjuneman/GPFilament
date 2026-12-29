/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageResidualFamilyChartBackground
public import GPFilament.Approximation.StageResidualFamilyGeometry
import GPFilament.Approximation.DefectIncrementBounds

/-! # The joint directional rates required by the chart estimates -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.StageResidualFamily

open PhaseKernel CurveStep ModulationTime

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A unit direction is split into its time and parameter components. -/
theorem directional_rate_bound {V : Set P} {T c a B D : ℝ} {k : ℕ}
    (hV : UniqueDiffOn ℝ V) (hT : 0 < T) (hc : 0 < c) (hca : c ≤ a)
    {f : ℝ → ℝ × P → E} {e : ℝ × P} (he : ‖e‖ ≤ 1) (hB : 0 ≤ B)
    (_hD : 0 ≤ D)
    (ht : JetBound k (univ ×ˢ (Icc 0 T ×ˢ V))
      (uncurry (familyDirectionalRate (Icc 0 T ×ˢ V) c (1,0) f)) B)
    (hp : JetBound k (univ ×ˢ (Icc 0 T ×ˢ V))
      (uncurry (fun s z ↦ fderivWithin ℝ (f s) (Icc 0 T ×ˢ V) z (0,e.2))) (a*D)) :
    JetBound k (univ ×ˢ (Icc 0 T ×ˢ V))
      (uncurry (familyDirectionalRate (Icc 0 T ×ˢ V) a e f)) (B+D) := by
  let K := Icc 0 T ×ˢ V
  have hK : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc hT).prod hV
  have ha : 0 < a := hc.trans_le hca
  let x := a⁻¹ * e.1 * c
  have hex : |e.1| ≤ 1 := (Real.norm_eq_abs e.1 ▸ norm_fst_le e).trans he
  have hx : |x| ≤ 1 := by
    simp only [x,abs_mul,abs_inv,abs_of_pos ha,abs_of_pos hc]
    rw [show a⁻¹ * |e.1| * c = (c/a)*|e.1| by rw [div_eq_mul_inv]; ring]
    exact (mul_le_mul_of_nonneg_right ((div_le_one ha).mpr hca) (abs_nonneg _)).trans (by simpa using hex)
  have h₁ := (DefectIncrement.scale_jet (uniqueDiffOn_univ.prod hK) ht x).mono
    (mul_le_of_le_one_left hB hx)
  have h₂ := DefectIncrement.scale_jet (uniqueDiffOn_univ.prod hK) hp a⁻¹
  rw [abs_of_pos (inv_pos.mpr ha), ← mul_assoc, inv_mul_cancel₀ ha.ne',one_mul] at h₂
  refine (h₁.add h₂ (uniqueDiffOn_univ.prod hK)).congr ?_
  intro z _
  symm
  change x • (c⁻¹ • fderivWithin ℝ (f z.1) K z.2 (1,0)) +
    a⁻¹ • fderivWithin ℝ (f z.1) K z.2 (0,e.2) =
    a⁻¹ • fderivWithin ℝ (f z.1) K z.2 e
  have hE : e = e.1 • ((1,0) : ℝ × P) + (0,e.2) := by
    ext <;> simp
  have hD₁ := congrArg (fderivWithin ℝ (f z.1) K z.2) hE
  rw [map_add,map_smul] at hD₁
  rw [hD₁, smul_add]
  simp only [smul_smul,x]
  congr 2
  rw [mul_assoc, mul_inv_cancel₀ hc.ne', mul_one]

end GPFilament.StageResidualFamily

end
