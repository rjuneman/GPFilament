/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Geometry.CurveFamilies

/-! # The cross product as a continuous bilinear map -/

@[expose] public section

open scoped InnerProductSpace Matrix

noncomputable section

namespace GPFilament.Prelim

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private theorem cross_coord (a b : ℝ³) (i : Fin 3) :
    cross a b i = ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2,
      a 0 * b 1 - a 1 * b 0] i := by
  rfl

private theorem cross_bound (a b : ℝ³) : ‖cross a b‖ ≤ ‖a‖ * ‖b‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow]
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, cross_coord,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  nlinarith [sq_nonneg (a 0 * b 0 + a 1 * b 1 + a 2 * b 2)]

private theorem cross_bounded : IsBoundedBilinearMap ℝ (fun p : ℝ³ × ℝ³ => cross p.1 p.2) := by
  refine ⟨?_, ?_, ?_, ?_, ⟨1, one_pos, fun a b => by simpa using cross_bound a b⟩⟩
  · intro a b c
    exact congrArg (WithLp.toLp 2) (crossProduct.map_add₂ a.ofLp b.ofLp c.ofLp)
  · intro r a b
    exact congrArg (WithLp.toLp 2) (crossProduct.map_smul₂ r a.ofLp b.ofLp)
  · intro a b c
    exact congrArg (WithLp.toLp 2) ((crossProduct a.ofLp).map_add b.ofLp c.ofLp)
  · intro r a b
    exact congrArg (WithLp.toLp 2) ((crossProduct a.ofLp).map_smul r b.ofLp)

/-- The cross product as a continuous bilinear map. -/
def crossCLM : ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ³ :=
  IsBoundedBilinearMap.toContinuousLinearMap (f := fun p => cross p.1 p.2) (by
    exact cross_bounded)

/-- The continuous bilinear map computes the cross product. -/
theorem crossCLM_apply (a b : ℝ³) : crossCLM a b = cross a b := rfl

end GPFilament.Prelim
