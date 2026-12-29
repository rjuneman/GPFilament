/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.RelativePhaseBase
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # Integrating the normal remainder along a ray -/

@[expose] public noncomputable section

open MeasureTheory Set Function Filter
open scoped ContDiff InnerProductSpace Real Topology Interval

namespace GPFilament.RelativePhase

open PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def radialIntegrand (g : H × ℝ² → ℝ²) (p : H) (z : ℝ²) (t : ℝ) : ℝ :=
  if t = 0 then 0 else ⟪g (p,t • z),z⟫_ℝ

def radialRemainder (g : H × ℝ² → ℝ²) (p : H) (z : ℝ²) : ℝ :=
  ∫ t in (0:ℝ)..1, radialIntegrand g p z t

def logWeight (r : ℝ) : ℝ := 1 + |Real.log r|

theorem logWeight_nonneg (r : ℝ) : 0 ≤ logWeight r := by unfold logWeight; positivity

theorem mul_logWeight_bound {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (ht₁ : t ≤ 1) :
    t * logWeight (t*r) ≤ 2*logWeight r := by
  have H := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [Real.log_inv] at H
  have htlog : t * |Real.log t| ≤ 1 := by
    rw [abs_of_nonpos (Real.log_nonpos ht.le ht₁)]
    have HH := mul_le_mul_of_nonneg_left H ht.le
    rw [mul_sub,mul_inv_cancel₀ ht.ne',mul_one] at HH
    linarith
  have hx := abs_add_le (Real.log t) (Real.log r)
  calc
    _ ≤ t*(1+|Real.log t|+|Real.log r|) := by
      unfold logWeight
      rw [Real.log_mul ht.ne' hr.ne']
      exact mul_le_mul_of_nonneg_left (by linarith) ht.le
    _ ≤ 2*logWeight r := by
      unfold logWeight
      nlinarith [mul_le_of_le_one_left (abs_nonneg (Real.log r)) ht₁,abs_nonneg (Real.log r)]

theorem continuous_mul_logWeight : Continuous (fun t : ℝ ↦ t * logWeight t) := by
  have h : Continuous (fun t : ℝ ↦ t * Real.log t) := Real.continuous_mul_log
  have hs : ContinuousOn (fun t : ℝ ↦ t*logWeight t) ({0}ᶜ : Set ℝ) := by
    unfold logWeight
    exact continuousOn_id.mul (continuousOn_const.add Real.continuousOn_log.abs)
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t = 0
  · subst t
    have H : Tendsto (fun t : ℝ ↦ |t * logWeight t|) (𝓝 0) (𝓝 0) := by
      have he (t : ℝ) : |t * logWeight t| = |t| + |t * Real.log t| := by
        rw [abs_mul,abs_mul,abs_of_nonneg (logWeight_nonneg _),logWeight,mul_add,mul_one]
      simp_rw [he]
      simpa only [zero_mul,abs_zero,add_zero] using
        (continuous_abs.continuousAt (x := (0:ℝ))).tendsto.add (h.abs.continuousAt (x := (0:ℝ))).tendsto
    simpa only [ContinuousAt,zero_mul,← Real.norm_eq_abs] using tendsto_zero_iff_norm_tendsto_zero.mpr H
  · exact (hs t (mem_compl_singleton_iff.mpr ht)).continuousAt
      (isClosed_singleton.isOpen_compl.mem_nhds (mem_compl_singleton_iff.mpr ht))

theorem radial_weight_limit (r : ℝ) :
    Tendsto (fun t : ℝ ↦ (t*r)*logWeight (t*r)) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (fun t : ℝ ↦ t*r) := continuous_id.mul continuous_const
  have H := (continuous_mul_logWeight.comp hc).continuousAt (x := (0:ℝ))
  simpa only [Function.comp_def,zero_mul,ContinuousAt] using H

/-- Base derivatives of a radial integral. The integrand and all of its base
derivatives extend continuously by zero at the lower endpoint. -/
theorem radialRemainder_base {S : Set H} (hS : Convex ℝ S) (hSd : UniqueDiffOn ℝ S)
    {V : Set ℝ²} (hV : IsOpen V) {g : H × ℝ² → ℝ²}
    (hg : ContDiffOn ℝ ∞ g (S ×ˢ V)) {z : ℝ²} (hz : 0 < ‖z‖)
    (hzV : ∀ t ∈ Ioc (0:ℝ) 1, t • z ∈ V) {N : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ j ≤ N, ∀ p ∈ S, ∀ t ∈ Ioc (0:ℝ) 1,
      ‖iteratedFDerivWithin ℝ j (fun q ↦ g (q,t • z)) S p‖ ≤ C*(t*‖z‖)*logWeight (t*‖z‖)) :
    ContDiffOn ℝ N (fun p ↦ radialRemainder g p z) S ∧
      ∀ j ≤ N, ∀ p ∈ S, ‖iteratedFDerivWithin ℝ j (fun q ↦ radialRemainder g q z) S p‖ ≤
        2*C*‖z‖^2*logWeight ‖z‖ := by
  let I := Icc (0:ℝ) 1
  let μ : Measure I := Field.intervalMeasure
  let T (p : H) (t : I) := radialIntegrand g p z t
  let D (p : H) (t : I) (j : ℕ) := iteratedFDerivWithin ℝ j (T · t) S p
  let B : ℝ² →L[ℝ] ℝ := innerSL ℝ z
  have hS' : UniqueDiffOn ℝ (S ∩ univ) := by simpa only [inter_univ] using hSd
  have hT (t : I) : ContDiffOn ℝ ∞ (T · t) S := by
    by_cases ht : t.val = 0
    · simpa only [T,radialIntegrand,ht,ite_true] using
        (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : H ↦ (0:ℝ)) S)
    · have ht' : t.val ∈ Ioc (0:ℝ) 1 := ⟨lt_of_le_of_ne t.property.1 (Ne.symm ht),t.property.2⟩
      have hc := hg.comp (freezeRight (t.val • z)).contDiff.contDiffOn (fun q hq ↦ ⟨hq,hzV _ ht'⟩)
      change ContDiffOn ℝ ∞ (fun q ↦ g (q,t.val • z)) S at hc
      simpa only [T,radialIntegrand,ht,ite_false,Function.comp_def,
        B,innerSL_apply_apply,real_inner_comm z] using B.contDiff.comp_contDiffOn hc
  have hDj (j : ℕ) (hj : j ≤ N) (p : H) (hp : p ∈ S) (t : I) :
      ‖D p t j‖ ≤ ‖z‖ * (C * (t.val*‖z‖) * logWeight (t.val*‖z‖)) := by
    by_cases ht : t.val = 0
    · have he : (T · t) = 0 := by
        funext q
        change radialIntegrand g q z (t.val) = 0
        rw [radialIntegrand,ite_eq_left ht]
      simp [D,he,ht]
    · have ht' : t.val ∈ Ioc (0:ℝ) 1 := ⟨lt_of_le_of_ne t.property.1 (Ne.symm ht),t.property.2⟩
      have he : (T · t) = B ∘ (fun q ↦ g (q,t.val • z)) := by
        funext q
        simp only [T,radialIntegrand,ht,ite_false,Function.comp_apply,B,innerSL_apply_apply,
          real_inner_comm z]
      have h := (hg.comp (freezeRight (t.val • z)).contDiff.contDiffOn (fun q hq ↦ ⟨hq,hzV _ ht'⟩)) p hp
      change ContDiffWithinAt ℝ ∞ (fun q ↦ g (q,t.val • z)) S p at h
      change ‖iteratedFDerivWithin ℝ j (T · t) S p‖ ≤ _
      rw [he]
      refine (B.norm_iteratedFDerivWithin_comp_left h hSd hp (by simp : (j:ℕ∞ω) ≤ ∞)).trans ?_
      rw [show ‖B‖ = ‖z‖ from innerSL_apply_norm ℝ z]
      exact mul_le_mul_of_nonneg_left (hbound j hj p hp _ ht') (norm_nonneg _)
  have hc (j : ℕ) (hj : j ≤ N) : ContinuousOn (uncurry fun p t ↦ D p t j) (S ×ˢ (univ : Set I)) := by
    intro x hx
    by_cases ht : x.2.val = 0
    · have hzero : (uncurry fun p t ↦ D p t j) x = 0 := by
        have he : (T · x.2) = 0 := by
          funext q
          change radialIntegrand g q z x.2.val = 0
          rw [radialIntegrand,ite_eq_left ht]
        change iteratedFDerivWithin ℝ j (T · x.2) S x.1 = 0
        simp only [he,iteratedFDerivWithin_zero,Pi.zero_apply]
      rw [ContinuousWithinAt,hzero,tendsto_zero_iff_norm_tendsto_zero]
      have hlim : Tendsto (fun w : H × I ↦ ‖z‖ * (C * (w.2.val*‖z‖) * logWeight (w.2.val*‖z‖)))
          (𝓝[S ×ˢ (univ : Set I)] x) (𝓝 0) := by
        have hx₀ : Tendsto (fun w : H × I ↦ w.2.val) (𝓝[S ×ˢ (univ : Set I)] x) (𝓝 0) := by
          have hxc : ContinuousWithinAt (fun w : H × I ↦ w.2.val) (S ×ˢ univ) x :=
            (continuous_subtypeVal.comp continuous_snd).continuousAt.continuousWithinAt
          rwa [ContinuousWithinAt, ht] at hxc
        have hlimMul := ((radial_weight_limit ‖z‖).comp hx₀).const_mul (‖z‖*C)
        have H' : Tendsto (fun w : H × I ↦ (‖z‖*C) * ((w.2.val*‖z‖)*logWeight (w.2.val*‖z‖)))
            (𝓝[S ×ˢ (univ : Set I)] x) (𝓝 0) := by simpa only [mul_zero,Function.comp_def] using hlimMul
        refine H'.congr (fun w ↦ ?_)
        ring
      refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact hDj j hj w.1 hw.1 w.2
    · let W : Set (H × I) := {w | 0 < w.2.val}
      have hW : IsOpen W := isOpen_lt continuous_const (continuous_subtypeVal.comp continuous_snd)
      have hxW : x ∈ W := lt_of_le_of_ne x.2.property.1 (Ne.symm ht)
      let E : ((H × ℝ²) [×j]→L[ℝ] ℝ²) →L[ℝ] (H [×j]→L[ℝ] ℝ²) :=
        ContinuousMultilinearMap.compContinuousLinearMapL (fun _ ↦ ContinuousLinearMap.inl ℝ H ℝ²)
      let E' : (H [×j]→L[ℝ] ℝ²) →L[ℝ] (H [×j]→L[ℝ] ℝ) :=
        ContinuousLinearMap.compContinuousMultilinearMapL ℝ _ _ _ B
      let F (w : H × I) := (w.1,w.2.val • z)
      have hF : Continuous F := continuous_fst.prodMk ((continuous_subtypeVal.comp continuous_snd).smul continuous_const)
      have hmap : MapsTo F ((S ×ˢ univ) ∩ W) (S ×ˢ V) :=
        fun w hw ↦ ⟨hw.1.1,hzV _ ⟨hw.2,w.2.property.2⟩⟩
      have HS := (E'.continuous.comp_continuousOn (E.continuous.comp_continuousOn
        ((iterated_smooth (hSd.prod hV.uniqueDiffOn) hg j).continuousOn.comp hF.continuousOn hmap)))
      have HE : EqOn (uncurry fun p t ↦ D p t j)
          (fun w ↦ E' (E (iteratedFDerivWithin ℝ j g (S ×ˢ V) (F w)))) ((S ×ˢ univ) ∩ W) := by
        intro w hw
        have he : (T · w.2) = B ∘ (fun q ↦ g (q,w.2.val • z)) := by
          funext q
          simp only [T,radialIntegrand,(show 0 < w.2.val from hw.2).ne',ite_false,
            Function.comp_apply,B,innerSL_apply_apply,real_inner_comm z]
        have hsl := hg.comp (freezeRight (w.2.val • z)).contDiff.contDiffOn
          (fun q hq ↦ ⟨hq,(hmap hw).2⟩)
        change ContDiffOn ℝ ∞ (fun q ↦ g (q,w.2.val • z)) S at hsl
        change iteratedFDerivWithin ℝ j (T · w.2) S w.1 = _
        rw [he,B.iteratedFDerivWithin_comp_left (hsl w.1 hw.1.1) hSd hw.1.1 (by simp)]
        change B.compContinuousMultilinearMap
          (iteratedFDerivWithin ℝ j (g ∘ freezeRight (w.2.val • z)) S w.1) = _
        rw [affine_iterated (freezeRight (w.2.val • z)) (hSd.prod hV.uniqueDiffOn) hSd
          (fun q hq ↦ ⟨hq,(hmap hw).2⟩) hw.1.1 (hg.of_le (by simp))]
        rfl
      have hh := (HS.congr HE) x ⟨hx,hxW⟩
      exact hh.congr_set (mem_nhdsWithin_iff_eventuallyEqSet.mp
        (nhdsWithin_le_nhds (hW.mem_nhds hxW))).symm
  have hTaylor (t : I) : HasFTaylorSeriesUpToOn (N:ℕ∞ω) (T · t) (fun p ↦ D p t) S :=
    ((hT t).of_le (show (N:ℕ∞ω) ≤ ∞ by simp)).ftaylorSeriesWithin hSd
  have hInt := integral_taylor μ hS isOpen_univ
    (F := T) (p := D) (N := (N:ℕ∞ω))
    (fun t ↦ (by simpa only [inter_univ] using hTaylor t))
    (fun j hj ↦ by simpa only [inter_univ] using hc j (by exact_mod_cast hj))
  have hEq (p : H) : (∫ t, T p t ∂μ) = radialRemainder g p z :=
    Field.integral_intervalMeasure zero_le_one (radialIntegrand g p z)
  have hTaylor' : HasFTaylorSeriesUpToOn (N:ℕ∞ω) (fun p ↦ radialRemainder g p z)
      (fun p n ↦ ∫ t, D p t n ∂μ) (S ∩ univ) := hInt.congr (fun p _ ↦ (hEq p).symm)
  simp only [inter_univ] at hTaylor'
  refine ⟨hTaylor'.contDiffOn,fun j hj p hp ↦ ?_⟩
  rw [← hTaylor'.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hj) hSd hp]
  have hnorm (t : I) : ‖D p t j‖ ≤ 2*C*‖z‖^2*logWeight ‖z‖ := by
    by_cases ht : t.val = 0
    · exact (hDj j hj p hp t).trans (by simpa only [ht,zero_mul,mul_zero] using
        (show 0 ≤ 2*C*‖z‖^2*logWeight ‖z‖ from by positivity [logWeight_nonneg ‖z‖]))
    · have he := mul_logWeight_bound hz (lt_of_le_of_ne t.property.1 (Ne.symm ht)) t.property.2
      refine (hDj j hj p hp t).trans ?_
      calc
        _ = C*‖z‖^2*(t.val*logWeight (t.val*‖z‖)) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring)
  -- The compact integration measure has mass one.
  have hm : μ.real univ = 1 := by
    have H := Field.integral_intervalMeasure zero_le_one (fun _ ↦ (1:ℝ))
    change (∫ _ : I, (1:ℝ) ∂μ) = ∫ t in (0:ℝ)..1, (1:ℝ) at H
    simpa [integral_const,intervalIntegral.integral_const] using H
  exact (norm_integral_le_of_norm_le_const (μ := μ) (.of_forall hnorm)).trans_eq (by rw [hm,mul_one])

end GPFilament.RelativePhase

end
