/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CurveMapSegment

/-! # Exact first and second increments of the derivatives of a field map -/

@[expose] public noncomputable section

open Set Filter Function MeasureTheory
open scoped Topology ContDiff InnerProductSpace Matrix Interval

namespace GPFilament.CurveMap

section Segment

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- Evaluation of an iterated Fréchet derivative along an affine line. -/
def along {q : ℕ} (H : X → Y) (x v : X) (w : Fin q → X) (τ : ℝ) : Y :=
  iteratedFDeriv ℝ q H (x+τ • v) w

omit [CompleteSpace Y] in
theorem along_smooth {q : ℕ} {U : Set X} (hU : IsOpen U) {H : X → Y}
    (hH : ContDiffOn ℝ ∞ H U) {x v : X} {w : Fin q → X}
    (hx : ∀ τ ∈ Icc (0:ℝ) 1, x+τ • v ∈ U) :
    ContDiffOn ℝ ∞ (along H x v w) (Icc 0 1) := by
  let A : (X [×q]→L[ℝ] Y) →L[ℝ] Y :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin q ↦ X) Y w
  have Hq := PhaseKernel.iterated_smooth hU.uniqueDiffOn hH q
  have Hq' : ContDiffOn ℝ ∞ (iteratedFDeriv ℝ q H) U :=
    Hq.congr (fun _ hx ↦ (iteratedFDerivWithin_of_isOpen q hU hx).symm)
  exact (A.contDiff.comp_contDiffOn Hq').comp
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn hx

omit [CompleteSpace Y] in
theorem along_deriv {q : ℕ} {U : Set X} (hU : IsOpen U) {H : X → Y}
    (hH : ContDiffOn ℝ ∞ H U) {x v : X} {w : Fin q → X}
    {τ : ℝ} (hx : x+τ • v ∈ U) :
    HasDerivAt (along H x v w) (along H x v (Fin.cons v w) τ) τ := by
  let A : (X [×q]→L[ℝ] Y) →L[ℝ] Y :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin q ↦ X) Y w
  have Hq := (PhaseKernel.iterated_smooth hU.uniqueDiffOn hH q).congr
    (fun _ hy ↦ (iteratedFDerivWithin_of_isOpen q hU hy).symm)
  have hd := ((Hq _ hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hl : HasDerivAt (fun τ : ℝ ↦ x+τ • v) v τ := by
    simpa only [one_smul,id_eq] using ((hasDerivAt_id τ).smul_const v).const_add x
  have hg := A.hasFDerivAt.comp_hasDerivAt τ (hd.hasFDerivAt.comp_hasDerivAt τ hl)
  convert hg using 1
  · rfl
  · simp only [along,iteratedFDeriv_succ_apply_left,Fin.cons_zero,Fin.tail_cons,A,
      ContinuousMultilinearMap.apply_apply]

theorem along_first {q : ℕ} {U : Set X} (hU : IsOpen U) {H : X → Y}
    (hH : ContDiffOn ℝ ∞ H U) {x v : X} {w : Fin q → X}
    (hx : ∀ τ ∈ Icc (0:ℝ) 1, x+τ • v ∈ U) :
    along H x v w 1 - along H x v w 0 = ∫ τ in (0:ℝ)..1, along H x v (Fin.cons v w) τ :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (by rw [uIcc_of_le zero_le_one]; exact fun τ hτ ↦ along_deriv hU hH (hx τ hτ))
    ((along_smooth (w := Fin.cons v w) hU hH hx).continuousOn.intervalIntegrable_of_Icc zero_le_one)).symm

theorem along_second {q : ℕ} {U : Set X} (hU : IsOpen U) {H : X → Y}
    (hH : ContDiffOn ℝ ∞ H U) {x v : X} {w : Fin q → X}
    (hx : ∀ τ ∈ Icc (0:ℝ) 1, x+τ • v ∈ U) :
    along H x v w 1 - along H x v w 0 - along H x v (Fin.cons v w) 0 =
      ∫ τ in (0:ℝ)..1, (1-τ) • along H x v (Fin.cons v (Fin.cons v w)) τ := by
  let f (τ : ℝ) := (1-τ) • along H x v (Fin.cons v w) τ + along H x v w τ
  have Hf (τ : ℝ) (hτ : τ ∈ Icc 0 1) :
      HasDerivAt f ((1-τ) • along H x v (Fin.cons v (Fin.cons v w)) τ) τ := by
    have H₁ := along_deriv (w := w) hU hH (hx τ hτ)
    have H₂ := along_deriv (w := Fin.cons v w) hU hH (hx τ hτ)
    have H₃ : HasDerivAt (fun t : ℝ ↦ 1-t) (-1) τ := by
      exact (hasDerivAt_id' τ).const_sub (1:ℝ)
    convert (H₃.smul H₂).add H₁ using 1
    simp only [neg_one_smul]
    abel
  have hi : IntervalIntegrable (fun τ : ℝ ↦ (1-τ) • along H x v (Fin.cons v (Fin.cons v w)) τ)
      volume 0 1 :=
    ((continuous_const.sub continuous_id).continuousOn.smul
      (along_smooth hU hH hx).continuousOn).intervalIntegrable_of_Icc zero_le_one
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (by rw [uIcc_of_le zero_le_one]; exact Hf) hi]
  simp only [f,sub_self,zero_smul,zero_add,sub_zero,one_smul]
  abel

end Segment

end GPFilament.CurveMap

end
