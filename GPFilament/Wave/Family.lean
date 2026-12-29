/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Wave.KirchhoffFormula
import all GPFilament.Wave.KirchhoffFormula
import all GPFilament.Wave.FamilyIntegral

/-! # Smooth families of Kirchhoff solutions -/

@[expose] public section

open MeasureTheory Set Metric Function
open scoped ContDiff

noncomputable section

namespace GPFilament

open Wave

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "𝕊²" => sphere (0 : ℝ³) 1
local notation "μs" => sphereMeasure

private theorem family_rescale (F : ℝ³ → ℝ → ℝ) (x : ℝ³) (t : ℝ) :
    kirchhoff F x t = (-(4 * Real.pi)⁻¹ * t) *
      ∫ r in Ioc (0:ℝ) 1, (t*r) * ∫ z in 𝕊², F (x + (t*r) • z) (t - t*r) ∂μs := by
  unfold kirchhoff
  have h := (intervalIntegral.smul_integral_comp_mul_left
    (f := fun r ↦ r * ∫ z : 𝕊², F (x+r•(z:ℝ³)) (t-r) ∂(volume : Measure ℝ³).toSphere)
    (a := 0) (b := 1) t).symm
  simp only [smul_eq_mul,mul_zero,mul_one] at h
  rw [h, ← mul_assoc, intervalIntegral.integral_of_le zero_le_one]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  exact congrArg (t*r * ·) (integral_sphere_to_set (fun z ↦ F (x+(t*r)•z) (t-t*r)))

/-- Kirchhoff's solution is smooth in the parameters, and parameter derivatives fall on the source. -/
theorem kirchhoff_family {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P}
    (hU : Convex ℝ U) (hd : UniqueDiffOn ℝ U) {T : ℝ} (hT : 0 < T)
    {F : P → ℝ³ → ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ (fun z : P × ℝ³ × ℝ ↦ F z.1 z.2.1 z.2.2) (U ×ˢ univ ×ˢ Icc 0 T)) :
    ContDiffOn ℝ ∞ (fun z : P × ℝ³ × ℝ ↦ kirchhoff (F z.1) z.2.1 z.2.2) (U ×ˢ univ ×ˢ Icc 0 T) ∧
      ∀ a ∈ U, ∀ v x, ∀ t ∈ Icc 0 T, fderivWithin ℝ (fun a ↦ kirchhoff (F a) x t) U a v =
        kirchhoff (fun x t ↦ fderivWithin ℝ (fun a ↦ F a x t) U a v) x t := by
  let S : Set (P × ℝ³ × ℝ) := U ×ˢ univ ×ˢ Icc 0 T
  let I := Icc (0:ℝ) 1
  let B := closedBall (0 : ℝ³) 1
  let J (p : P × ℝ³ × ℝ) (r : ℝ) (z : ℝ³) := F p.1 (p.2.1+(p.2.2*r)•z) (p.2.2-p.2.2*r)
  let A (p : P × ℝ³ × ℝ) (r : ℝ) := ∫ z in 𝕊², J p r z ∂μs
  let K (p : P × ℝ³ × ℝ) (r : ℝ) := (p.2.2*r) * A p r
  let c (t : ℝ) := -(4 * Real.pi)⁻¹*t
  have hS : Convex ℝ S := hU.prod (convex_univ.prod (convex_Icc _ _))
  have hdS : UniqueDiffOn ℝ S := hd.prod (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT))
  have hI : Convex ℝ I := convex_Icc _ _
  have hdI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc zero_lt_one
  have hB := isCompact_closedBall (0 : ℝ³) 1
  have hdB : UniqueDiffOn ℝ B := uniqueDiffOn_convex (convex_closedBall _ _) (by
    change (interior (closedBall (0 : ℝ³) (1:ℝ))).Nonempty
    rw [interior_closedBall _ one_ne_zero]
    exact ⟨0,mem_ball_self zero_lt_one⟩)
  have hSB : 𝕊² ⊆ B := sphere_subset_closedBall
  have hJ : ContDiffOn ℝ ∞ (fun w : ((P × ℝ³ × ℝ) × ℝ) × ℝ³ ↦ J w.1.1 w.1.2 w.2) ((S ×ˢ I) ×ˢ B) := by
    apply hF.comp (f := fun w : ((P × ℝ³ × ℝ) × ℝ) × ℝ³ ↦
      (w.1.1.1, w.1.1.2.1 + (w.1.1.2.2*w.1.2) • w.2, w.1.1.2.2-w.1.1.2.2*w.1.2)) (by fun_prop)
    intro w hw
    have ht := hw.1.1.2.2
    have hr := hw.1.2
    refine ⟨hw.1.1.1,mem_univ _, ?_⟩
    exact ⟨sub_nonneg.mpr (mul_le_of_le_one_right ht.1 hr.2),
      (sub_le_self _ (mul_nonneg ht.1 hr.1)).trans ht.2⟩
  have hA : ContDiffOn ℝ ∞ (fun q : (P × ℝ³ × ℝ) × ℝ ↦ A q.1 q.2) (S ×ˢ I) :=
    smooth_setIntegral_within (hS.prod hI) (hdS.prod hdI) hB hdB hSB hJ
  have hK : ContDiffOn ℝ ∞ (fun q : (P × ℝ³ × ℝ) × ℝ ↦ K q.1 q.2) (S ×ˢ I) :=
    (by fun_prop : ContDiffOn ℝ ∞ (fun q : (P × ℝ³ × ℝ) × ℝ ↦ q.1.2.2*q.2) (S ×ˢ I)).mul hA
  have hc : ContDiff ℝ ∞ c := by dsimp [c]; fun_prop
  constructor
  · have hh := smooth_setIntegral_within (μ := volume) hS hdS isCompact_Icc hdI Ioc_subset_Icc_self hK
    refine ((hc.comp (contDiff_snd.comp contDiff_snd)).contDiffOn.mul hh).congr ?_
    intro z _
    exact family_rescale (F z.1) z.2.1 z.2.2
  · intro a ha v x t ht
    let l (r : ℝ) := t*r
    have hpt : MapsTo (fun q : P × ℝ ↦ ((q.1,x,t),q.2)) (U ×ˢ I) (S ×ˢ I) :=
      fun q hq ↦ ⟨⟨hq.1,mem_univ _,ht⟩,hq.2⟩
    have hK' : ContDiffOn ℝ ∞ (fun q : P × ℝ ↦ K (q.1,x,t) q.2) (U ×ˢ I) :=
      hK.comp (by fun_prop) hpt
    have he (r : ℝ) (hr : r ∈ Ioc (0:ℝ) 1) :
        fderivWithin ℝ (fun a ↦ K (a,x,t) r) U a v =
          l r * ∫ z in 𝕊², fderivWithin ℝ (fun a ↦ F a (x+(l r)•z) (t-l r)) U a v ∂μs := by
      have hJ' : ContDiffOn ℝ ∞ (fun q : P × ℝ³ ↦ J (q.1,x,t) r q.2) (U ×ˢ B) :=
        hJ.comp (f := fun q : P × ℝ³ ↦ (((q.1,x,t),r),q.2)) (by fun_prop)
          (fun q hq ↦ ⟨hpt (x := (q.1,r)) ⟨hq.1,Ioc_subset_Icc_self hr⟩,hq.2⟩)
      have hA' := smooth_setIntegral_within (μ := μs) hU hd hB hdB hSB hJ'
      change fderivWithin ℝ (fun a ↦ l r * A (a,x,t) r) U a v = _
      rw [fderivWithin_const_mul (hd a ha) ((hA' a ha).differentiableWithinAt (by simp))]
      change l r * fderivWithin ℝ (fun a ↦ A (a,x,t) r) U a v = _
      rw [fderivWithin_setIntegral_apply hU hd hB hdB hSB hJ' ha v]
    have hh := smooth_setIntegral_within (μ := volume) hU hd isCompact_Icc hdI Ioc_subset_Icc_self hK'
    simp_rw [family_rescale]
    change fderivWithin ℝ (fun a ↦ c t * ∫ r in Ioc (0:ℝ) 1, K (a,x,t) r) U a v = _
    rw [fderivWithin_const_mul (hd a ha) ((hh a ha).differentiableWithinAt (by simp))]
    change c t * fderivWithin ℝ (fun a ↦ ∫ r in Ioc (0:ℝ) 1, K (a,x,t) r) U a v = _
    rw [fderivWithin_setIntegral_apply (μ := volume) hU hd isCompact_Icc hdI Ioc_subset_Icc_self hK' ha v]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioc he

end GPFilament

end
