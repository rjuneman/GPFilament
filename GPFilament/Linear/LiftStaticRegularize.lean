/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftStaticTubeOperator
import GPFilament.Linear.ExteriorGeometry
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Smooth extensions for the longitudinal integration by parts -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.LiftStatic

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²

/-- A positive smooth scalar equal to its argument above a positive threshold. -/
def positiveFloor (d x : ℝ) : ℝ :=
  Real.smoothTransition (2 * x / d - 1) * x +
    (1 - Real.smoothTransition (2 * x / d - 1)) * d

theorem positiveFloor_smooth (d : ℝ) : ContDiff ℝ ∞ (positiveFloor d) := by
  let f (x : ℝ) := Real.smoothTransition (2 * x / d - 1)
  have hI : ContDiff ℝ ∞ (fun x : ℝ ↦ x) := contDiff_id
  have hm : ContDiff ℝ ∞ (fun x : ℝ ↦ 2 * x) := contDiff_const.mul hI
  have hf : ContDiff ℝ ∞ f :=
    Real.smoothTransition.contDiff.comp ((hm.div_const d).sub contDiff_const)
  exact (hf.mul contDiff_id).add ((contDiff_const.sub hf).mul contDiff_const)

theorem positiveFloor_eq {d x : ℝ} (hd : 0 < d) (hx : d ≤ x) : positiveFloor d x = x := by
  unfold positiveFloor
  rw [Real.smoothTransition.one_of_one_le]
  · ring
  · have hh := (le_div_iff₀ hd).2 (show 2 * d ≤ 2 * x by linarith)
    linarith only [hh]

theorem positiveFloor_pos {d : ℝ} (hd : 0 < d) (x : ℝ) : 0 < positiveFloor d x := by
  by_cases hx : x ≤ d / 2
  · unfold positiveFloor
    rw [Real.smoothTransition.zero_of_nonpos]
    · simpa using hd
    · have h := (div_le_iff₀ hd).2 (show 2 * x ≤ 1 * d by linarith)
      linarith only [h]
  · let z := Real.smoothTransition (2 * x / d - 1)
    have hz : z ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
    have hh : 0 < min x d := lt_min (by linarith only [hd,lt_of_not_ge hx]) hd
    change 0 < z * x + (1 - z) * d
    calc
      0 < min x d := hh
      _ = z * min x d + (1 - z) * min x d := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hz.1)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr hz.2))

/-- The extension of the reciprocal of the background in the quotient square. -/
def smoothReciprocal (m : ℝ) (z : ℂ) : ℂ :=
  (star z) / (positiveFloor (m ^ 2) (‖z‖ ^ 2) : ℂ)

theorem smoothReciprocal_smooth {m : ℝ} (hm : 0 < m) : ContDiff ℝ ∞ (smoothReciprocal m) := by
  have hn := (positiveFloor_smooth (m ^ 2)).comp (contDiff_norm_sq (𝕜 := ℝ) (E := ℂ))
  have hD : ContDiff ℝ ∞ (fun z : ℂ ↦ (positiveFloor (m ^ 2) (‖z‖ ^ 2) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hn
  have hC : ContDiff ℝ ∞ (fun z : ℂ ↦ star z) := Complex.conjCLE.contDiff
  have hD' : ContDiff ℝ ∞ (fun z : ℂ ↦ ((positiveFloor (m ^ 2) (‖z‖ ^ 2) : ℂ)⁻¹)) :=
    hD.inv fun z ↦ Complex.ofReal_ne_zero.mpr (positiveFloor_pos (sq_pos_of_pos hm) _).ne'
  unfold smoothReciprocal
  simp_rw [div_eq_mul_inv]
  exact hC.mul hD' 

theorem smoothReciprocal_eq {m : ℝ} (hm : 0 < m) {z : ℂ} (hz : m ≤ ‖z‖) :
    smoothReciprocal m z = z⁻¹ := by
  unfold smoothReciprocal
  rw [positiveFloor_eq (sq_pos_of_pos hm) (pow_le_pow_left₀ hm.le hz 2),
    ← Complex.normSq_eq_norm_sq,Complex.inv_def]
  rw [div_eq_mul_inv,Complex.ofReal_inv]
  rfl

/-- A globally defined direction that agrees with the tangent throughout the tube. -/
def smoothTangentDirection (B : FilamentData) (t : ℝ) (p : Q) : Q :=
  (Regional.lam B t * positiveFloor (1 / 2) (tubeMetric B t p))⁻¹ •
    horizontal (B.e₁ · t) (B.e₂ · t) p

theorem smoothTangentDirection_eq {w K B t} (H : IsStaticBackground w K B t)
    {p : Q} (hp : ‖p.2‖ ≤ Regional.radius B) :
    smoothTangentDirection B t p = tangentDirection B t p := by
  unfold smoothTangentDirection tangentDirection
  have h : 1 / 2 ≤ tubeMetric B t p := (Exterior.tubeFactor_bounds H.tube p.1 hp).1
  rw [positiveFloor_eq (by norm_num) h]

end GPFilament.LiftStatic

end
