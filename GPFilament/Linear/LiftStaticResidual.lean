/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftData
public import GPFilament.Conclusion.NonlinearAlgebra
import GPFilament.Approximation.CutSourceCalculus

/-! # The residual derivative in the Jacobi source -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff Laplacian

namespace GPFilament.LiftStatic

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem rescaledResidual_smooth {c T : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ}
    (hV : ContDiffOn ℝ ∞ (uncurry V) (univ ×ˢ Icc 0 T)) :
    ContDiffOn ℝ ∞ (uncurry (rescaledResidual c T V)) (univ ×ˢ Icc 0 T) := by
  have hn := (contDiff_norm_sq (𝕜 := ℝ) (E := ℂ)).comp_contDiffOn hV
  have hD : ContDiffOn ℝ ∞ (fun p : ℝ³ × ℝ ↦ derivWithin (V p.1) (Icc 0 T) p.2)
      (univ ×ˢ Icc 0 T) := CutSource.rate_smooth hT hV
  have hLap : ContDiffOn ℝ ∞ (fun p : ℝ³ × ℝ ↦ (Δ (V · p.2)) p.1)
      (univ ×ˢ Icc 0 T) := CutSource.laplacian_smooth hT hV
  change ContDiffOn ℝ ∞ (fun p : ℝ³ × ℝ ↦
    (Complex.I * (c : ℂ)) * derivWithin (V p.1) (Icc 0 T) p.2 +
      (Δ (V · p.2)) p.1 + (1 - ‖V p.1 p.2‖ ^ 2) • V p.1 p.2) _
  exact (((contDiffOn_const (c := Complex.I * (c : ℂ))).mul hD).add hLap).add ((contDiffOn_const.sub hn).smul hV)

theorem residual_spatial_bound {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (x v : ℝ³) : ‖fderiv ℝ (rescaledResidual B.c B.T B.V · t) x v‖ ≤ B.ε ^ 10 * ‖v‖ := by
  let R := rescaledResidual B.c B.T B.V
  let S := (univ : Set ℝ³) ×ˢ Icc 0 B.T
  let J := fderivWithin ℝ (uncurry R) S (x,t)
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hT := H.toIsMovingTube.positive.2.1
  have hS : UniqueDiffWithinAt ℝ S (x,t) :=
    (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)) (x,t) ⟨mem_univ _,ht⟩
  have hR : CutSource.Smooth B.T R :=
    rescaledResidual_smooth hT H.toIsMovingTube.fieldSmooth
  have hJ : ‖J‖ ≤ B.ε ^ 10 := by
    have h := H.residual 1 (by norm_num) x
    rwa [norm_iteratedFDerivWithin_one _ hS] at h
  have h := (J.le_opNorm (v,0)).trans
    (mul_le_mul_of_nonneg_right hJ (norm_nonneg _))
  rwa [show J (v,0) = fderiv ℝ (R · t) x v from CutSource.partial_space hR x v ht,
    Prod.norm_def,norm_zero,max_eq_left (norm_nonneg v)] at h

theorem residual_value_le {w K P B μ t} (H : IsLiftBackground w K P B μ t) (x : ℝ³) :
    ‖rescaledResidual B.c B.T B.V x t‖ ≤ B.ε ^ 10 := by
  have hh := H.residual 0 (by decide) x
  rw [norm_iteratedFDerivWithin_zero] at hh
  change ‖rescaledResidual B.c B.T B.V x t‖ ≤ _ at hh
  exact hh

theorem laplacian_log_imag_le {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {x : ℝ³} (hV : B.V x t ≠ 0) :
    |((Δ (B.V · t)) x / B.V x t).im| ≤
      B.ε ^ 10 / ‖B.V x t‖ +
        B.c * |(derivWithin (B.V x) (Icc 0 B.T) t / B.V x t).re| := by
  let v := B.V x t
  let d := derivWithin (B.V x) (Icc 0 B.T) t
  let l := (Δ (B.V · t)) x
  let R := rescaledResidual B.c B.T B.V x t
  have he : R / v = Complex.I * (B.c : ℂ) * (d / v) + l / v +
      (1 - ‖v‖ ^ 2 : ℝ) := by
    unfold R rescaledResidual
    change (Complex.I * (B.c : ℂ) * d + l + (1 - ‖v‖ ^ 2) • v) / v = _
    rw [Complex.real_smul]
    field_simp [v,hV]
  have hi := congrArg Complex.im he
  simp only [Complex.add_im,Complex.mul_im,Complex.mul_re,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,one_mul,sub_zero,add_zero,zero_add] at hi
  change |(l / v).im| ≤ _
  rw [show (l / v).im = (R / v).im - B.c * (d / v).re by linarith only [hi]]
  have hc : 0 ≤ B.c := by unfold FilamentData.c; positivity
  calc
    _ ≤ |(R / v).im| + |B.c * (d / v).re| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul,abs_of_nonneg hc]
      refine add_le_add ((Complex.abs_im_le_norm _).trans ?_) le_rfl
      rw [norm_div]
      exact div_le_div_of_nonneg_right (residual_value_le H x) (norm_nonneg _)

end GPFilament.LiftStatic

end
