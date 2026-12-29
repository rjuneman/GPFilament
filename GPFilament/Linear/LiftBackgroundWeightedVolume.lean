/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftBackgroundVolume
import GPFilament.Linear.ExteriorIntegral
import GPFilament.Linear.ExteriorEnergy
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Integrability of the decaying coefficient envelope -/

@[expose] public noncomputable section

open Set Metric Function MeasureTheory
open scoped ENNReal Interval

namespace GPFilament.LiftBackground

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def decay : ℝ → ℝ := fun r ↦ (max (1/2) r) ^ (-9/4 : ℝ)

theorem decay_continuous : Continuous decay :=
  (continuous_const.max continuous_id).rpow_const (fun x ↦ Or.inl
    (ne_of_gt ((by norm_num : (0:ℝ) < 1/2).trans_le (le_max_left _ _))))

theorem decay_nonneg (r : ℝ) : 0 ≤ decay r :=
  Real.rpow_nonneg (by positivity) _

private theorem radial_decay_integral {b : ℝ} (hb : 1/2 < b) :
    (∫ y in Exterior.annulus (1/2) b, decay ‖(y : ℝ²)‖) ≤
      (2*Real.pi) * ((1/2 : ℝ)^(-1/4:ℝ) / (1/4)) := by
  let f (z : ℝ²) := decay ‖z‖
  have hf : Continuous f := decay_continuous.comp continuous_norm
  have hInt : IntegrableOn f (Exterior.annulus (1/2) b) :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0:ℝ²) b)).mono_set
      (fun z hz ↦ mem_closedBall_zero_iff.mpr hz.2.le)
  rw [Exterior.integral_annulus (by norm_num) hb hInt]
  have hEq : (∫ r in (1/2:ℝ)..b, r * ∫ θ in -Real.pi..Real.pi, f (EuclideanSpace.polar r θ)) =
      (2*Real.pi) * ∫ r in (1/2:ℝ)..b, r ^ (-5/4:ℝ) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hb.le] at hr
    have hr₀ := (by norm_num : (0:ℝ) < 1/2).trans_le hr.1
    have hF (θ : ℝ) : f (EuclideanSpace.polar r θ) = r ^ (-9/4:ℝ) := by
      change decay ‖EuclideanSpace.polar r θ‖ = _
      rw [EuclideanSpace.norm_polar_of_pos hr₀,decay,max_eq_right hr.1]
    simp_rw [hF]
    have hProduct : r * r^(-9/4:ℝ) = r ^ (-5/4:ℝ) := by
      nth_rw 1 [← Real.rpow_one r]
      rw [← Real.rpow_add hr₀]
      norm_num
    rw [intervalIntegral.integral_const,smul_eq_mul,sub_neg_eq_add,← two_mul,
      mul_comm (2*Real.pi),← mul_assoc,hProduct,mul_comm]
  rw [hEq,intervalIntegral.integral_of_le hb.le]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity [Real.pi_pos])
  have hInt := integrableOn_Ioi_rpow_of_lt (by norm_num : (-5/4:ℝ) < -1)
    (by norm_num : (0:ℝ) < 1/2)
  have H := setIntegral_mono_set (s := Ioc (1/2:ℝ) b) hInt
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        exact Real.rpow_nonneg ((by norm_num : (0:ℝ) ≤ 1/2).trans hr.le) _)
    (Filter.Eventually.of_forall Ioc_subset_Ioi_self)
  rw [integral_Ioi_rpow_of_lt (by norm_num : (-5/4:ℝ) < -1) (by norm_num : (0:ℝ) < 1/2)] at H
  norm_num at H ⊢
  exact H

theorem tube_decay_integral {w : ℝ → ℝ} {K : ℝ} {P : ℕ} {B : FilamentData}
    {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ} (h : IsTubeBackground w K P B μ t)
    (hb : 1/2 < 8*B.d/B.ε) :
    let U := {x : ℝ³ | 1/2 < B.dist t x ∧ B.dist t x < 8*B.d/B.ε}
    let C := (3*Real.pi)*(K*K)*((1/2 : ℝ)^(-1/4:ℝ) / (1/4))
    IntegrableOn (fun x ↦ decay (B.dist t x)) U ∧
      (∫ x in U, decay (B.dist t x)) ≤ C/B.ε := by
  intro U C
  let b := 8*B.d/B.ε
  let K₀ := (2*Real.pi)*((1/2 : ℝ)^(-1/4:ℝ) / (1/4))
  let lam := speed B.γ t / B.ε
  let f (x : ℝ³) := decay (B.dist t x)
  let H (p : ℝ × ℝ²) := Exterior.tubeJacobian lam (B.curve t) (B.e₁ · t) (B.e₂ · t) p
  let F (p : ℝ × ℝ²) := H p * f (B.point t p.1 p.2)
  have he := h.positive.2.2.1
  have hb₀ : 0 < b := (by norm_num : (0:ℝ) < 1/2).trans hb
  have ht := h.scales.2.2.2
  have hTube := h.tubes t ht
  have hK := h.positive.1.le.trans h.scales.1
  have hf : Continuous f := decay_continuous.comp (Exterior.continuous_axisDist (B.curve t))
  have hF : Continuous F := (Exterior.tubeJacobian_continuous hTube.framed).mul
    (hf.comp (Exterior.tubePoint_smooth hTube.framed).continuous)
  have hInt : IntegrableOn F (Ico 0 B.L ×ˢ Exterior.annulus (1/2) b) :=
    Exterior.integrableOn_annularBlock hF.continuousOn
  have hInt' : IntegrableOn f U := (Exterior.integrableOn_tube_of_continuous hTube le_rfl hf).mono_set
    (fun _ hx ↦ hx.2)
  refine ⟨hInt',?_⟩
  have hEq := Exterior.integral_shell_nested hTube hb₀ le_rfl hInt
  rw [show (∫ x in U, decay (B.dist t x)) = ∫ s in Ico 0 B.L,
    ∫ y in Exterior.annulus (1/2) b, F (s,y) from hEq]
  have hOut : IntegrableOn (fun s ↦ ∫ y in Exterior.annulus (1/2) b, F (s,y)) (Ico 0 B.L) := by
    rw [IntegrableOn, Measure.volume_eq_prod,← Measure.prod_restrict] at hInt
    exact hInt.integral_prod_left
  have hRow (s : ℝ) : IntegrableOn (fun y ↦ F (s,y)) (Exterior.annulus (1/2) b) :=
    (((hF.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
      (isCompact_closedBall (0:ℝ²) b))).mono_set (fun _ hy ↦ mem_closedBall_zero_iff.mpr hy.2.le)
  have hDec : IntegrableOn (fun y : ℝ² ↦ decay ‖y‖) (Exterior.annulus (1/2) b) :=
    ((decay_continuous.comp continuous_norm).continuousOn.integrableOn_compact
      (isCompact_closedBall (0:ℝ²) b)).mono_set (fun _ hy ↦ mem_closedBall_zero_iff.mpr hy.2.le)
  have hRow_le (s : ℝ) : (∫ y in Exterior.annulus (1/2) b, F (s,y)) ≤ (3/2)*lam*K₀ := by
    have H := setIntegral_mono_on (hRow s) (hDec.const_mul ((3/2)*lam))
      (Exterior.isOpen_annulus _ _).measurableSet
      (fun y hy ↦ by
        change H (s,y) * decay (B.dist t (B.point t s y)) ≤ ((3/2)*lam)*decay ‖y‖
        rw [distance_at h.toIsMovingTube ht hy.2]
        exact mul_le_mul_of_nonneg_right (Exterior.tubeJacobian_bounds hTube (s,y) hy.2.le).2
          (decay_nonneg _))
    rw [integral_const_mul] at H
    exact H.trans (mul_le_mul_of_nonneg_left (radial_decay_integral hb) (by positivity [hTube.framed.pos]))
  calc
    _ ≤ ∫ s in Ico 0 B.L, (3/2)*lam*K₀ := setIntegral_mono_on hOut
      (integrable_const _) measurableSet_Ico (fun s _ ↦ hRow_le s)
    _ = B.L * ((3/2)*lam*K₀) := by
      rw [integral_const,smul_eq_mul,measureReal_restrict_apply_univ,Measure.real,Real.volume_Ico,
        sub_zero,ENNReal.toReal_ofReal h.positive.1.le]
    _ ≤ K * ((3/2)*(K/B.ε)*K₀) := by
      have hC₀ : 0 ≤ K₀ := by
        dsimp [K₀]
        positivity [Real.pi_pos]
      exact mul_le_mul h.scales.1 (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h.speed_mem.2 he.le) (by norm_num))
        hC₀) (mul_nonneg (mul_nonneg (by norm_num) hTube.framed.pos.le) hC₀) hK
    _ = _ := by unfold K₀ C; ring

end GPFilament.LiftBackground
