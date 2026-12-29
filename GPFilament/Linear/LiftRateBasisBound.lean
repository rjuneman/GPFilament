/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateBasisFormula
public import GPFilament.Linear.LiftRateCorrectionBound
public import GPFilament.Linear.LiftRateCutoffSource
import GPFilament.Linear.LiftGramExterior

/-! # The bound for the material derivative of the transverse basis source -/

@[expose] public noncomputable section

open Set Metric Function

namespace GPFilament.LiftRate

open StaticLift LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²
local notation "e" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

set_option maxHeartbeats 650000 in
theorem centered_basis_source_time_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ)
    (d : ℝ) (hd : d ∈ Ioc 0 (1/4)) :
    ∃ C ≥ 0, ∀ {B μ} (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ},
      t ∈ Icc 0 B.T → B.d = d → B.ε ≤ 1 → B.c ≤ B.ε → 1 ≤ |Real.log B.ε| →
      K*B.ε*|Real.log B.ε| ≤ 1 → B.ε^(3/4:ℝ) ≤ 1/2 → B.ε^(1/8:ℝ)*|Real.log B.ε| ≤ 1 →
      ∀ s (y : ℝ²), y ∈ ball 0 B.R → ∀ i : Fin 2,
        TimeBound (Icc 0 B.T) t (centeredBasisSource B i (s,y)) (C*B.c/(1+‖y‖)) := by
  obtain ⟨A,hA,hAB⟩ := centered_curvature_comm_time_bound hw K P d hd
  obtain ⟨E,hE,hEB⟩ := centered_tangent_square_time_bound hw K P d hd
  obtain ⟨G,hG,hGB⟩ := centered_cutoff_time_bound hw K P d hd
  obtain ⟨J,hJ,hJB⟩ := centered_correction_time_bound hw K P d hd
  obtain ⟨M,hM,hMB⟩ := centered_frame_source_time_bound hw K P d hd
  refine ⟨A+E+G+J+M,by positivity,?_⟩
  intro B μ H t ht hBd he hc hl hs hm hpow s y hy i
  let p : Q := (s,y)
  let S := Icc 0 B.T
  let δ := 1+‖y‖
  let F (r : ℝ) := (centeredField B p · r)
  let T (r : ℝ) := LiftStatic.tangentDirection B r
  let N := LiftStatic.vertical (e i)
  let K₀ (r : ℝ) := LiftStatic.curvatureDirection B r
  have hε := (H t ht).scales.2.2.2.1
  have hχ : ‖(liftCutoff B p : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact gram_cutoff_abs_le B y
  have h₀ := hAB H ht hBd he hc hl hs hm hpow s y hy i
  have h₁ := hEB H ht hBd he hc hl hs hm hpow s y (e i) hy (by simp)
  have h₂ := hGB H ht hBd he hc hl hs hm hpow s y hy i
  have h₃ := hJB H ht hBd he hc hl hs hm hpow s y hy i
  have h₄ := hMB H ht hBd he hc hl hs hm hpow s y hy i
  have h := ((((h₀.add h₁).const_mul (liftCutoff B p:ℂ)).sub h₂).add h₃).add h₄
  have hEq (r : ℝ) (hr : r ∈ S) : centeredBasisSource B i p r = (liftCutoff B p : ℂ)*
      (LiftStatic.along (LiftStatic.directionBracket N (K₀ r)) (F r) p+
        LiftStatic.along N (LiftStatic.along (T r) (LiftStatic.along (T r) (F r))) p)-
      StaticLift.liftCutoffError B r (LiftStatic.along N (F r)) p+
      centeredCorrection B i p r+centeredFrameSource B i p r := by
    exact centered_basis_source_formula (H r hr) (p := p) hy i
  refine (h.congr ht hEq).mono ?_
  have hδ : 0 < δ := by unfold δ; positivity
  change ‖(liftCutoff B p : ℂ)‖*(A*B.ε^2/δ+E*B.ε^2/δ)+G*B.ε^2/δ+J*B.ε^2/δ+M*B.c/δ ≤ _
  have hc' : B.ε^2 ≤ B.c := le_mul_of_one_le_right (sq_nonneg _) hl
  calc
    _ ≤ (A*B.ε^2/δ+E*B.ε^2/δ)+G*B.ε^2/δ+J*B.ε^2/δ+M*B.c/δ :=
      add_le_add (add_le_add (add_le_add (mul_le_of_le_one_left (by positivity) hχ) le_rfl) le_rfl) le_rfl
    _ = (A+E+G+J)*B.ε^2/δ+M*B.c/δ := by simp only [div_eq_mul_inv]; ring
    _ ≤ (A+E+G+J)*B.c/δ+M*B.c/δ := add_le_add
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc' (by positivity)) hδ.le) le_rfl
    _ = _ := by change _ = (A+E+G+J+M)*B.c/δ; simp only [div_eq_mul_inv]; ring

end GPFilament.LiftRate

end
