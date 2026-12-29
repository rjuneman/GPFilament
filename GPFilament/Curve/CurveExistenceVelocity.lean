/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CurveExistenceBackground
import all GPFilament.Curve.Field
import GPFilament.Curve.FinitePart
import all GPFilament.Curve.FinitePartIntegrals
import all GPFilament.Curve.FinitePartIdentities
import all GPFilament.Curve.Frame
import Mathlib.MeasureTheory.Integral.IntervalAverage

/-! # The constant-speed lift and the refined law -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace Matrix Interval

namespace GPFilament.CurveExistence

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation:74 v:74 " ×ₑ " w:75 => WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp w)

variable {L T : ℝ} [Fact (0 < L)] {γ : ℝ → ℝ → ℝ³}

omit [Fact (0 < L)] in
theorem mean_eq_average (f : ℝ → ℝ) :
    circleMean L f = ⨍ s in (0:ℝ)..L, f s := by
  rw [interval_average_eq]
  simp [circleMean]

theorem finitePart_eq_loopField (hγ : IsConstantSpeedFamily L T γ) {t : ℝ}
    (ht : t ∈ Icc 0 T) (s : ℝ) : finitePart L γ s t = loopField L (γ · t) s := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with h hh hmem
  have hL : 0 < L := Fact.out
  have hm : h ∈ Icc (-(L/2)) (L/2) := by
    simpa only [uIcc_of_le (by linarith : -(L/2) ≤ L/2)] using (uIoc_subset_uIcc hmem)
  exact (finitePartIntegrand_eq hL hγ ht s).1 h hh (abs_le.mpr hm)

theorem loopField_smooth (hT : 0 < T) (hγ : IsEmbeddedFamily L T γ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ loopField L (γ · p.2) p.1) (timeSlab T) := by
  have hslice (t : ℝ) (ht : t ∈ Icc 0 T) : IsSmoothPeriodic L (γ · t) :=
    ⟨contDiff_slice hγ.smooth ht,hγ.periodic t ht⟩
  let f (s t : ℝ) := fieldJet (γ · t) s
  have hf : ContDiffOn ℝ ∞ (uncurry f) (timeSlab T) := by
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 × Fin 3 ↦ ℝ)).symm.contDiff.comp_contDiffOn
    apply contDiffOn_pi.mpr
    intro i
    exact ((EuclideanSpace.proj i.2).contDiff.comp_contDiffOn
      (contDiffOn_spaceJet hT hγ.smooth (i.1.val+1)))
  have hp (t : ℝ) (ht : t ∈ Icc 0 T) : Periodic (f · t) L := by
    intro s
    apply WithLp.ofLp_injective
    funext i
    exact congrFun (congrArg WithLp.ofLp (periodic_iterated (hγ.periodic t ht) (i.1.val+1) s)) i.2
  let z := CurveMap.cutPath f hf hp
  have hz (t : ℝ) (ht : t ∈ Icc 0 T) : CurveMap.circleAt z t = toCircle L (fieldJet (γ · t)) := by
    ext x
    obtain ⟨s,rfl⟩ := Quotient.exists_rep x
    rw [CurveMap.circleAt_apply,CurveMap.cutPath_apply,ite_eq_left ht,
      toCircle_apply (contDiff_slice hf ht).continuous (hp t ht)]
  obtain ⟨A,_,hA,hAe,hAS⟩ := finite_part_variation (L := L)
  have hc (t : ℝ) (ht : t ∈ Icc 0 T) (s h : ℝ) (hh : h ∈ Icc (-(L/2)) (L/2)) :
      dividedDiff (γ · t) s h ≠ 0 := Field.diff_ne_zero (Fact.out : 0 < L) hγ ht s (abs_le.mpr hh)
  have he (t : ℝ) (ht : t ∈ Icc 0 T) := hAS (hslice t ht) (hc t ht)
  refine (smooth_eval_circle (z := z) hT hA hAe
    (fun t ht ↦ by rw [hz t ht]; exact (he t ht).1)).congr ?_
  intro p hp'
  rw [hz p.2 hp'.2,(he p.2 hp'.2).2.1]
  exact (loopField_eval (hslice p.2 hp'.2) (hc p.2 hp'.2) p.1).symm

theorem loopField_periodic (hγ : IsEmbeddedFamily L T γ) {t : ℝ}
    (ht : t ∈ Icc 0 T) : Periodic (loopField L (γ · t)) L := by
  have hsp : IsSmoothPeriodic L (γ · t) := ⟨contDiff_slice hγ.smooth ht,hγ.periodic t ht⟩
  have he := loopField_eval hsp (fun s h hh ↦ Field.diff_ne_zero (Fact.out : 0 < L) hγ ht s (abs_le.mpr hh))
  intro s
  rw [← he,← he,AddCircle.coe_add,AddCircle.coe_period,add_zero]

theorem corrected_eq_loopVelocity {δ ε : ℝ} {w : ℝ → ℝ} (hγ : IsConstantSpeedFamily L T γ)
    {t : ℝ} (ht : t ∈ Icc 0 T) (s : ℝ) :
    correctedVelocity L δ ε w γ s t =
      loopVelocity L |Real.log ε|⁻¹ (coreConstant w (δ/ε)) (speed γ t) (γ · t) s := by
  let lam := speed γ t
  let X := deriv (γ · t) s
  let K := deriv (deriv (γ · t)) s
  let N := loopField L (γ · t) s
  have hc : ((lam⁻¹ • X) ×ₑ ((lam^2)⁻¹ • K)) = (lam^3)⁻¹ • (X ×ₑ K) := by
    simp only [← Field.cross_apply,map_smul,smul_apply,smul_smul,← mul_inv]
    congr 1
  unfold correctedVelocity loopVelocity tangentialField
  rw [finitePart_eq_loopField hγ ht]
  change ((lam⁻¹ • X) ×ₑ ((lam^2)⁻¹ • K)) + |Real.log ε|⁻¹ •
     ((Real.log (L*lam)+coreConstant w (δ/ε)) • ((lam⁻¹ • X) ×ₑ ((lam^2)⁻¹ • K)) +
       (N - ⟪lam⁻¹ • X,N⟫_ℝ • (lam⁻¹ • X))) =
    ((1+|Real.log ε|⁻¹*(Real.log (L*lam)+coreConstant w (δ/ε)))*(lam^3)⁻¹) • (X ×ₑ K) +
        |Real.log ε|⁻¹ • (N - (⟪N,lam⁻¹ • X⟫_ℝ / lam) • X)
  rw [hc,real_inner_comm (lam⁻¹ • X) N,smul_smul,div_eq_mul_inv]
  module

omit [Fact (0 < L)] in
theorem loopVelocity_normal {Γ : ℝ → ℝ³} {α c lam : ℝ} (hlam : 0 < lam)
    (hs : ∀ s, ‖deriv Γ s‖ = lam) (s : ℝ) :
    ⟪deriv Γ s,loopVelocity L α c lam Γ s⟫_ℝ = 0 := by
  unfold loopVelocity tangentialField
  rw [inner_add_right,real_inner_smul_right,inner_cross_left,mul_zero,zero_add,real_inner_smul_right,
    inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hs,real_inner_smul_right,
    real_inner_comm (loopField L Γ s) (deriv Γ s)]
  field_simp [hlam.ne']
  ring

end GPFilament.CurveExistence

end
