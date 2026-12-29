/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftBackgroundScalar
import GPFilament.Approximation.CutSourceCalculus
import GPFilament.Linear.PhaseFormJets

/-! # Residual ratios and their first material derivatives -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff Laplacian

namespace GPFilament.LiftBackground

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ³ × ℝ
local notation "Slab" T => Set.prod (univ : Set ℝ³) (Icc (0 : ℝ) T)

theorem residual_smooth {c T : ℝ} (hT : 0 < T) {v : ℝ³ → ℝ → ℂ}
    (hv : ContDiffOn ℝ ∞ (uncurry v) (Slab T)) :
    ContDiffOn ℝ ∞ (uncurry (rescaledResidual c T v)) (Slab T) := by
  have hn := (contDiff_norm_sq (𝕜 := ℝ) (E := ℂ)).comp_contDiffOn hv
  exact ((contDiffOn_const.mul (CutSource.rate_smooth hT hv)).add
    (CutSource.laplacian_smooth hT hv)).add ((contDiffOn_const.sub hn).smul hv)

theorem residual_ratio_value {B : FilamentData} {t : ℝ} {x : ℝ³}
    {a : ℝ} (ha : 0 < a) (hv : a ≤ ‖B.V x t‖)
    (hR : ‖iteratedFDerivWithin ℝ 0 (uncurry (rescaledResidual B.c B.T B.V))
      (Slab B.T) (x,t)‖ ≤ B.ε ^ 10) :
    |residualReal B.c B.T B.V x t| ≤ B.ε ^ 10 / a ∧
      |residualImag B.c B.T B.V x t| ≤ B.ε ^ 10 / a := by
  rw [norm_iteratedFDerivWithin_zero] at hR
  have H := calc
    ‖rescaledResidual B.c B.T B.V x t / B.V x t‖ =
      ‖rescaledResidual B.c B.T B.V x t‖ / ‖B.V x t‖ := norm_div .. 
    _ ≤ B.ε ^ 10 / a := div_le_div₀ (by positivity) hR ha hv
  exact ⟨by rw [residualReal,← PhaseForm.real_div]; exact (Complex.abs_re_le_norm _).trans H,
    by rw [residualImag,← PhaseForm.imag_div]; exact (Complex.abs_im_le_norm _).trans H⟩

theorem material_quotient {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc 0 T)
    {x : ℝ³} {y : ℝ³ → ℝ → ℝ³} {F V : ℝ³ → ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ (uncurry F) (Slab T))
    (hv : ContDiffOn ℝ ∞ (uncurry V) (Slab T)) (hV : V x t ≠ 0) :
    let S := Slab T
    let p : Q := (x,t)
    let w : Q := (y x t,1)
    let D := fderivWithin ℝ (uncurry F) S p
    let M := fderivWithin ℝ (uncurry V) S p
    let R := D w / V x t - (F x t / V x t) * (M w / V x t)
    scalarMotion T y (fun x t ↦ (F x t / V x t).re) x t = R.re ∧
      scalarMotion T y (fun x t ↦ (F x t / V x t).im) x t = R.im := by
  intro S p w D M R
  have hp : p ∈ S := ⟨mem_univ _,ht⟩
  have hu := (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)) p hp
  have hd := (hf p hp).differentiableWithinAt (by simp) |>.hasFDerivWithinAt
  have hm := (hv p hp).differentiableWithinAt (by simp) |>.hasFDerivWithinAt
  have hi := ((hasDerivAt_inv hV).hasFDerivAt.restrictScalars ℝ).comp_hasFDerivWithinAt p hm
  let g (x : ℝ³) (t : ℝ) := F x t / V x t
  have hQ : ContDiffWithinAt ℝ ∞ (uncurry g) S p := by
    change ContDiffWithinAt ℝ ∞ (fun p ↦ uncurry F p / uncurry V p) S p
    simp only [div_eq_mul_inv]
    exact (hf p hp).mul ((hv p hp).inv hV)
  have he : fderivWithin ℝ (uncurry g) S p w = R := by
    have H := (hd.mul' hi).fderivWithin hu
    change fderivWithin ℝ (uncurry g) S p = _ at H
    rw [H]
    have H' : (ContinuousLinearMap.toSpanSingleton ℂ (-(V x t ^ 2)⁻¹)) (M w) =
        M w * -(V x t ^ 2)⁻¹ := rfl
    change F x t * (ContinuousLinearMap.toSpanSingleton ℂ (-(V x t ^ 2)⁻¹)) (M w) +
      (D w * (V x t)⁻¹) = R
    rw [H']
    dsimp only [R]
    field_simp
    ring
  have hrSmooth := Complex.reCLM.contDiff.contDiffAt.comp_contDiffWithinAt p hQ
  have hiSmooth := Complex.imCLM.contDiff.contDiffAt.comp_contDiffWithinAt p hQ
  have hr := (Complex.reCLM.hasFDerivAt.comp_hasFDerivWithinAt p
    (hQ.differentiableWithinAt (by simp)).hasFDerivWithinAt).fderivWithin hu
  have hi := (Complex.imCLM.hasFDerivAt.comp_hasFDerivWithinAt p
    (hQ.differentiableWithinAt (by simp)).hasFDerivWithinAt).fderivWithin hu
  constructor
  · rw [scalarMotion,← material_direction (g := fun x t ↦ (g x t).re) hT ht hrSmooth]
    change fderivWithin ℝ (Complex.reCLM ∘ uncurry g) S p w = _
    rw [hr]
    change (fderivWithin ℝ (uncurry g) S p w).re = _
    rw [he]
  · rw [scalarMotion,← material_direction (g := fun x t ↦ (g x t).im) hT ht hiSmooth]
    change fderivWithin ℝ (Complex.imCLM ∘ uncurry g) S p w = _
    rw [hi]
    change (fderivWithin ℝ (uncurry g) S p w).im = _
    rw [he]

end GPFilament.LiftBackground
