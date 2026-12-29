/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateFourierTime

/-! # The transformed time derivative of the direction -/

@[expose] public noncomputable section

open Function Filter Set
open scoped ContDiff ENNReal

namespace GPFilament.Coordinate

open FieldChart FieldRecovery FieldMaps
open OpMatrix

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)
local notation "Mat" => OpMatrix ℂ³

variable {L T R a δ 𝔠 : ℝ} [Fact (0 < L)]
variable {r σ K : ℝ} (S : Solver L r σ (R+1) K)
variable {b : ℝ → Background} {f : ℝ → ℝ → ℝ²} {β : ℝ → ℝ}

set_option maxHeartbeats 650000 in
/-- Variation of the coordinate matrix contributes an order-zero matrix in loop coordinates. -/
theorem coordinatePath_matrix_deriv (hT : 0 < T) (hb : IsBackgroundPath L T R a δ 𝔠 b)
    (hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (f p.1 p.2,β p.2)) (univ ×ˢ Icc 0 T))
    (hp : ∀ t ∈ Icc 0 T, Periodic (f · t) L) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hD : coordinatePathInput (toCircle L (linearJet T δ 𝔠 b f β t)) ∈ coordinateDomain S) :
    let u τ := toCircle L (linearJet T δ 𝔠 b f β τ)
    let p τ := coordinatePathInput (u τ)
    let v := coordinatePathRate (u t)
    HasDerivWithinAt (fun τ ↦ toLoop S (p τ)) (fderiv ℝ (toLoop S) (p t) v) (Icc 0 T) t := by
  intro u p v
  have h := (((toLoop_smooth S).differentiableOn (by simp) _ hD).differentiableAt
    ((coordinateDomain_open S).mem_nhds hD)).hasFDerivAt
  exact h.comp_hasDerivWithinAt t (coordinatePathInput_deriv hT hb hf hp ht)

/-- The transformed derivative under the chart equation, before decomposing the field matrix. -/
theorem coordinate_direction_equation (hT : 0 < T) (hb : IsBackgroundPath L T R a δ 𝔠 b)
    (hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (f p.1 p.2,β p.2)) (univ ×ˢ Icc 0 T))
    (hp : ∀ t ∈ Icc 0 T, Periodic (f · t) L)
    {y r : ℝ → ℝ → ℝ²} {βy βr : ℝ → ℝ}
    (hy : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (y p.1 p.2,βy p.2)) (univ ×ˢ Icc 0 T))
    (hyp : ∀ t ∈ Icc 0 T, Periodic (y · t) L)
    {t : ℝ} (ht : t ∈ Icc 0 T)
    (hr : IsSmoothPeriodic L (r · t))
    (hD : coordinatePathInput (toCircle L (linearJet T δ 𝔠 b f β t)) ∈ coordinateDomain S)
    {D : Path L (ℝ² × ℝ)}
    (hEq : toCircle L (fun s ↦ (derivWithin (y s) (Icc 0 T) t,derivWithin βy (Icc 0 T) t)) =
      D + toCircle L (fun s ↦ (r s t,βr t))) (n : ℤ) :
    let u τ := toCircle L (linearJet T δ 𝔠 b f β τ)
    let p τ := coordinatePathInput (u τ)
    let W := (toLoop S (p t)).apply (directionCoeff L (y · t) (βy t))
    HasDerivWithinAt (fun τ ↦ (toLoop S (p τ)).apply (directionCoeff L (y · τ) (βy τ)) n)
      ((toLoop S (p t)).apply (directionFourier D) n +
        (timeCoordinateTerm S (p t) (coordinatePathRate (u t))).apply W n +
        (toLoop S (p t)).apply (directionCoeff L (r · t) (βr t)) n) (Icc 0 T) t := by
  intro u p W
  have hy₀ : IsSmoothPeriodic L (y · t) := by
    have hs : ContDiffOn ℝ ∞ (y · t) univ := hy.fst.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun x _ ↦ show (x,t) ∈ univ ×ˢ Icc 0 T from ⟨mem_univ _,ht⟩)
    exact ⟨contDiffOn_univ.mp hs,hyp t ht⟩
  have hprime := matrixDirection_deriv hT ht (coordinatePath_matrix_deriv S hT hb hf hp ht hD) hy hyp n
  have hY := directionCoeff_rapid hy₀ (βy t)
  let V := directionFourier (toCircle L fun s ↦ (y s t,βy t))
  have heV : ⇑V = directionCoeff L (y · t) (βy t) := funext (directionFourier_coeff hy₀ _)
  have hBV (n : ℤ) : ‖directionCoeff L (y · t) (βy t) n‖ ≤ ‖V‖ := by
    rw [← heV]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero V n
  have hBW := apply_bound (toLoop S (p t)) hBV
  have hcoord : (timeCoordinateTerm S (p t) (coordinatePathRate (u t))).apply W =
      (fderiv ℝ (toLoop S) (p t) (coordinatePathRate (u t))).apply (directionCoeff L (y · t) (βy t)) := by
    rw [timeCoordinateTerm,composition_action _ _ hBW]
    exact congrArg _ (coordinates_inverse S hD (directionCoeff_meanMode _ _) hY).2.2.2
  have hf' := timeSlice_derivative_smooth hT hy.fst hyp ht
  let w := directionFourier D
  let z := directionFourier (toCircle L (fun s ↦ (r s t,βr t)))
  have hZ : ⇑z = directionCoeff L (r · t) (βr t) := funext (directionFourier_coeff hr _)
  have hWt : directionCoeff L (fun s ↦ derivWithin (y s) (Icc 0 T) t)
      (derivWithin βy (Icc 0 T) t) = ⇑(w+z) := by
    funext k
    rw [← directionFourier_coeff hf',hEq,map_add]
  refine hprime.congr_deriv ?_
  rw [← congrFun hcoord n, hWt]
  change (evaluateAction n (toLoop S (p t)) (w+z)) + _ = _
  rw [map_add]
  change (toLoop S (p t)).apply w n + (toLoop S (p t)).apply z n + _ = _
  rw [hZ]
  abel

end GPFilament.Coordinate
