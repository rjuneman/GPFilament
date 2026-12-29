/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftBackgroundResidual
public import GPFilament.Linear.LiftBackgroundLogModulus
import GPFilament.Linear.PhaseFormJets

/-! # Size of the material derivatives of the normalized residual -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.LiftBackground

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ³ × ℝ
local notation "Slab" T => Set.prod (univ : Set ℝ³) (Icc (0 : ℝ) T)

theorem residual_ratio_material_bound {B : FilamentData} {t : ℝ} {x : ℝ³}
    (hT : 0 < B.T) (ht : t ∈ Icc 0 B.T)
    (hV : ContDiffOn ℝ ∞ (uncurry B.V) (Slab B.T))
    (he : 0 < B.ε) (he₁ : B.ε ≤ 1) {a K M : ℝ}
    (ha : 0 < a) (hv : a ≤ ‖B.V x t‖)
    (hY : ‖B.Y x t‖ ≤ K / B.ε)
    (hM : ‖fderivWithin ℝ (uncurry B.V) (Slab B.T) (x,t) (B.Y x t,1) / B.V x t‖ ≤ M)
    (hR : ∀ i ≤ 1, ‖iteratedFDerivWithin ℝ i (uncurry (rescaledResidual B.c B.T B.V))
      (Slab B.T) (x,t)‖ ≤ B.ε ^ 10) :
    let C := (max K 1 + M) / a
    |scalarMotion B.T B.Y (residualReal B.c B.T B.V) x t| ≤ C * B.ε ^ 9 ∧
      |scalarMotion B.T B.Y (residualImag B.c B.T B.V) x t| ≤ C * B.ε ^ 9 := by
  intro C
  let R := rescaledResidual B.c B.T B.V
  let S := Slab B.T
  let p : Q := (x,t)
  let u : Q := (B.Y x t,1)
  have hn := norm_pos_iff.mp (ha.trans_le hv)
  have hU : UniqueDiffWithinAt ℝ S p :=
    (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)) p ⟨mem_univ _,ht⟩
  have H := material_quotient hT ht (residual_smooth hT hV) hV (x := x) (y := B.Y) (F := R) hn
  change _ ∧ _ at H
  have h₀ : ‖R x t‖ ≤ B.ε ^ 10 := by
    have H := hR 0 (by decide)
    rw [norm_iteratedFDerivWithin_zero] at H
    exact H
  have h₁ : ‖fderivWithin ℝ (uncurry R) S p‖ ≤ B.ε ^ 10 := by
    have H := hR 1 (by decide)
    change ‖iteratedFDerivWithin ℝ 1 (uncurry R) S p‖ ≤ _ at H
    rwa [norm_iteratedFDerivWithin_one _ hU] at H
  have hu : ‖u‖ ≤ max K 1 / B.ε := by
    rw [Prod.norm_def,norm_one]
    exact max_le (hY.trans (div_le_div_of_nonneg_right (le_max_left _ _) he.le))
      ((one_le_div he).mpr (he₁.trans (le_max_right _ _)))
  have hA : ‖fderivWithin ℝ (uncurry R) S p u / B.V x t‖ ≤ max K 1 / a * B.ε ^ 9 := by
    rw [norm_div]
    refine (div_le_div₀ (c := B.ε^10 * (max K 1 / B.ε)) (by positivity) ?_ ha hv).trans_eq ?_
    · exact ((fderivWithin ℝ (uncurry R) S p).le_opNorm u).trans
        (mul_le_mul h₁ hu (norm_nonneg _) (by positivity))
    · field_simp
  have hB : ‖(R x t / B.V x t) *
      (fderivWithin ℝ (uncurry B.V) S p u / B.V x t)‖ ≤ M / a * B.ε ^ 9 := by
    rw [norm_mul,norm_div]
    have hM₀ := (norm_nonneg _).trans hM
    have hPow : B.ε ^ 10 ≤ B.ε ^ 9 := pow_le_pow_of_le_one he.le he₁ (by decide)
    exact (mul_le_mul (div_le_div₀ (by positivity) (h₀.trans hPow) ha hv)
      hM (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hBound : ‖fderivWithin ℝ (uncurry R) S p u / B.V x t -
      (R x t / B.V x t) * (fderivWithin ℝ (uncurry B.V) S p u / B.V x t)‖ ≤ C * B.ε ^ 9 :=
    ((norm_sub_le ..).trans (add_le_add hA hB)).trans_eq (by dsimp only [C]; ring)
  have hr : residualReal B.c B.T B.V = fun x t ↦ (R x t / B.V x t).re := by
    funext x t
    rw [residualReal,← PhaseForm.real_div]
  have hi : residualImag B.c B.T B.V = fun x t ↦ (R x t / B.V x t).im := by
    funext x t
    rw [residualImag,← PhaseForm.imag_div]
  rw [hr,hi,H.1,H.2]
  exact ⟨(Complex.abs_re_le_norm _).trans hBound,(Complex.abs_im_le_norm _).trans hBound⟩

end GPFilament.LiftBackground
