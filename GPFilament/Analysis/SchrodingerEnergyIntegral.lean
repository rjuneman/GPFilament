/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.SchrodingerJets
import all GPFilament.Analysis.SchrodingerJets
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Integration of the squared norm in the Schrödinger energy estimate -/

@[expose] public section

open MeasureTheory Set Function Filter
open scoped ContDiff Topology ComplexConjugate Interval

noncomputable section

namespace GPFilament.Schrodinger

open Sobolev SobolevEmbedding

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => ℝ³ × ℝ
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Set.Icc (0 : ℝ) T)
private abbrev spaceMeasure : Measure ℝ³ := volume

private abbrev timeMeasure (t : ℝ) : Measure ℝ := Measure.restrict volume (Icc 0 t)

private theorem prod_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t B : ℝ} {f : P → E} (hf : ContinuousOn f (slab t))
    (hB : ∀ s ∈ Icc 0 t, Integrable (fun x ↦ f (x,s)) spaceMeasure ∧ ∫ x, ‖f (x,s)‖ ∂spaceMeasure ≤ B) :
    Integrable f (Measure.prod spaceMeasure (timeMeasure t)) := by
  have hm : AEStronglyMeasurable f (Measure.prod spaceMeasure (timeMeasure t)) := by
    have hh := hf.aestronglyMeasurable (μ := Measure.prod spaceMeasure (volume : Measure ℝ))
      (MeasurableSet.univ.prod measurableSet_Icc)
    change AEStronglyMeasurable f ((spaceMeasure.prod volume).restrict (univ ×ˢ Icc (0:ℝ) t)) at hh
    rw [← Measure.prod_restrict, Measure.restrict_univ] at hh
    exact hh
  have hi : ∀ᵐ s ∂(timeMeasure t), s ∈ Icc 0 t := ae_restrict_mem measurableSet_Icc
  refine (integrable_prod_iff' hm).2 ⟨hi.mono fun s hs ↦ (hB s hs).1, ?_⟩
  exact (integrable_const B).mono' hm.prod_swap.norm.integral_prod_right' (hi.mono fun s hs ↦ by
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact (hB s hs).2)

private theorem ftc_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T t : ℝ} (ht : t ∈ Icc 0 T) {g d : ℝ → E}
    (hd : ContinuousOn d (Icc 0 T)) (hg : ∀ s ∈ Icc 0 T, HasDerivWithinAt g (d s) (Icc 0 T) s) :
    (∫ s in 0..t, d s) = g t - g 0 := by
  have hs : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
    (fun s hs' ↦ (hg s (hs hs')).continuousWithinAt.mono hs)
    (fun s hs' ↦ ?_) ((hd.mono hs).intervalIntegrable_of_Icc ht.1)
  have ho : Icc 0 T ∈ 𝓝 s := mem_of_superset (Ioo_mem_nhds hs'.1 (hs'.2.trans_le ht.2)) Ioo_subset_Icc_self
  exact ((hg s (hs (Ioo_subset_Icc_self hs'))).hasDerivAt ho).hasDerivWithinAt

private theorem sq_deriv {g : ℝ → ℂ} {s : Set ℝ} {t : ℝ} {w : ℂ}
    (h : HasDerivWithinAt g w s t) :
    HasDerivWithinAt (fun r ↦ ‖g r‖^2) (2 * (w * conj (g t)).re) s t := by
  have hc : HasDerivWithinAt (fun r ↦ conj (g r)) (conj w) s t :=
    Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t h
  have hm := h.mul hc
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t hm
  convert hr using 1
  · funext r
    have hh := congrArg Complex.re (Complex.normSq_eq_conj_mul_self (z := g r))
    exact (Complex.normSq_eq_norm_sq (g r)).symm.trans (by
      change Complex.normSq (g r) = (g r * conj (g r)).re
      simpa only [Complex.ofReal_re, mul_comm] using hh)
  · simp [Complex.mul_re]
    ring

private theorem real_work_le (z w : ℂ) : |2 * (z * conj w).re| ≤ ‖z‖^2 + ‖w‖^2 := by
  rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  calc
    _ ≤ 2 * (‖z‖ * ‖w‖) := by
      have hh := Complex.abs_re_le_norm (z * conj w)
      rw [norm_mul, Complex.norm_conj] at hh
      linarith
    _ ≤ _ := by nlinarith [sq_nonneg (‖z‖ - ‖w‖)]

private theorem square_on_product {T : ℝ} (_hT : 0 < T) {F : ℝ³ → ℝ → ℂ}
    (hF : IsSlabSobolev T F) :
    Integrable (fun p : P ↦ ‖F p.1 p.2‖^2) (Measure.prod spaceMeasure (timeMeasure T)) := by
  obtain ⟨A,hA⟩ := hF.2 0
  apply prod_integrable (B := A) (hF.1.continuousOn.norm.pow 2)
  intro s hs
  have hnorm (x : ℝ³) : ‖slabJet T 0 F x s‖ = ‖F x s‖ := norm_iteratedFDerivWithin_zero
  have he : (fun x ↦ ‖slabJet T 0 F x s‖^2) = (fun x ↦ ‖F x s‖^2) :=
    funext fun x ↦ congrArg (fun r : ℝ ↦ r^2) (hnorm x)
  obtain ⟨hi,hb⟩ := hA s hs
  rw [he] at hi hb
  refine ⟨hi, ?_⟩
  have he' (x : ℝ³) : ‖‖F x s‖^2‖ = ‖F x s‖^2 := Real.norm_of_nonneg (sq_nonneg _)
  change (∫ x, ‖‖F x s‖^2‖ ∂spaceMeasure) ≤ A
  simpa only [he'] using hb

private theorem square_envelope {T : ℝ} (hT : 0 < T) {F : ℝ³ → ℝ → ℂ}
    (hF : IsSlabSobolev T F) : ∃ K : ℝ³ → ℝ, Integrable K ∧
      ∀ x t, t ∈ Icc 0 T → ‖F x t‖^2 ≤ K x := by
  let G := dir T timeDir F
  have hG := dir_sobolev hT timeDir timeDir_norm.le hF
  let q (p : P) := ‖F p.1 p.2‖^2 + ‖G p.1 p.2‖^2
  let v (p : P) := 2 * (G p.1 p.2 * conj (F p.1 p.2)).re
  have hq : Integrable q (Measure.prod spaceMeasure (timeMeasure T)) := (square_on_product hT hF).add (square_on_product hT hG)
  let K (x : ℝ³) := ‖F x 0‖^2 + ∫ s in Icc (0:ℝ) T, q (x,s)
  have hinit := ((hF.2 0).choose_spec 0 ⟨le_rfl,hT.le⟩).1
  have he : (fun x ↦ ‖slabJet T 0 F x 0‖^2) = (fun x ↦ ‖F x 0‖^2) :=
    funext fun x ↦ congrArg (fun r : ℝ ↦ r^2) norm_iteratedFDerivWithin_zero
  rw [he] at hinit
  refine ⟨K,hinit.add hq.integral_prod_left,fun x t ht ↦ ?_⟩
  have hx : MapsTo (fun s : ℝ ↦ (x,s)) (Icc 0 T) (slab T) := fun s hs ↦ ⟨mem_univ _,hs⟩
  have hcont {h : P → ℝ} (hh : ContinuousOn h (slab T)) :
      ContinuousOn (fun s ↦ h (x,s)) (Icc 0 T) :=
    hh.comp (continuous_const.prodMk continuous_id).continuousOn hx
  have hvc : ContinuousOn (fun s ↦ v (x,s)) (Icc 0 T) := by
    apply hcont
    exact (Complex.reCLM.continuous.comp_continuousOn
      (hG.1.continuousOn.mul (Complex.conjLIE.continuous.comp_continuousOn hF.1.continuousOn))).const_mul 2
  have hqc : ContinuousOn (fun s ↦ q (x,s)) (Icc 0 T) :=
    hcont ((hF.1.continuousOn.norm.pow 2).add (hG.1.continuousOn.norm.pow 2))
  have hs : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hf := ftc_on ht hvc (fun s hs' ↦ sq_deriv (time_hasDeriv hT hF.1 x hs'))
  have hb : (∫ s in 0..t, v (x,s)) ≤ ∫ s in Icc (0:ℝ) T, q (x,s) := by
    rw [intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc]
    have hle : (∫ s in Icc (0:ℝ) t, v (x,s)) ≤ ∫ s in Icc (0:ℝ) t, q (x,s) :=
      setIntegral_mono_on ((hvc.mono hs).integrableOn_compact isCompact_Icc)
        ((hqc.mono hs).integrableOn_compact isCompact_Icc) measurableSet_Icc (fun s _ ↦
          (le_abs_self _).trans (by simpa only [add_comm] using real_work_le (G x s) (F x s)))
    exact hle.trans (setIntegral_mono_set (hqc.integrableOn_compact isCompact_Icc)
      (.of_forall fun _ ↦ by dsimp [q]; positivity) (.of_forall hs))
  change ‖F x t‖^2 ≤ K x
  dsimp only [K]
  linarith

private def energy (F : ℝ³ → ℝ → ℂ) (t : ℝ) : ℝ := ∫ x, ‖F x t‖^2

private theorem energy_nonneg (F : ℝ³ → ℝ → ℂ) (t : ℝ) : 0 ≤ energy F t :=
  integral_nonneg fun _ ↦ sq_nonneg _

private theorem energy_slice_integrable {T : ℝ} {F : ℝ³ → ℝ → ℂ} (hF : IsSlabSobolev T F)
    {t : ℝ} (ht : t ∈ Icc 0 T) : Integrable (fun x ↦ ‖F x t‖^2) := by
  have he : (fun x ↦ ‖slabJet T 0 F x t‖^2) = (fun x ↦ ‖F x t‖^2) :=
    funext fun _ ↦ congrArg (fun r : ℝ ↦ r^2) norm_iteratedFDerivWithin_zero
  rw [← he]
  exact ((hF.2 0).choose_spec t ht).1

private theorem energy_continuous {T : ℝ} (hT : 0 < T) {F : ℝ³ → ℝ → ℂ} (hF : IsSlabSobolev T F) :
    ContinuousOn (energy F) (Icc 0 T) := by
  obtain ⟨K,hK,hb⟩ := square_envelope hT hF
  intro t ht
  change Tendsto (energy F) (𝓝[Icc 0 T] t) (𝓝 (energy F t))
  refine tendsto_integral_filter_of_dominated_convergence K ?_ ?_ hK ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs using (energy_slice_integrable hF hs).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact .of_forall fun x ↦ (Real.norm_of_nonneg (sq_nonneg ‖F x s‖)).trans_le (hb x s hs)
  · exact .of_forall fun x ↦ ((hF.1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun r hr ↦ show (x,r) ∈ slab T from ⟨mem_univ _,hr⟩)).norm.pow 2) t ht

private def work (G F : ℝ³ → ℝ → ℂ) (t : ℝ) : ℝ := ∫ x, 2 * (G x t * conj (F x t)).re

private theorem work_continuous {T : ℝ} (hT : 0 < T) {G F : ℝ³ → ℝ → ℂ}
    (hG : IsSlabSobolev T G) (hF : IsSlabSobolev T F) : ContinuousOn (work G F) (Icc 0 T) := by
  obtain ⟨K,hK,hb⟩ := square_envelope hT hG
  obtain ⟨L,hL,hb'⟩ := square_envelope hT hF
  let v (p : P) := 2 * (G p.1 p.2 * conj (F p.1 p.2)).re
  have hv : ContinuousOn v (slab T) :=
    (Complex.reCLM.continuous.comp_continuousOn
      (hG.1.continuousOn.mul (Complex.conjLIE.continuous.comp_continuousOn hF.1.continuousOn))).const_mul 2
  intro t ht
  change Tendsto (work G F) (𝓝[Icc 0 T] t) (𝓝 (work G F t))
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ K x + L x) ?_ ?_ (hK.add hL) ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact ((hv.comp_continuous (continuous_id.prodMk continuous_const)
      (fun x ↦ show (x,s) ∈ slab T from ⟨mem_univ _,hs⟩)).aestronglyMeasurable)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact .of_forall fun x ↦ (real_work_le (G x s) (F x s)).trans (add_le_add (hb x s hs) (hb' x s hs))
  · exact .of_forall fun x ↦ (hv.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun r hr ↦ show (x,r) ∈ slab T from ⟨mem_univ _,hr⟩)) t ht

private theorem energy_balance {T : ℝ} (hT : 0 < T) {F : ℝ³ → ℝ → ℂ}
    (hF : IsSlabSobolev T F) {t : ℝ} (ht : t ∈ Icc 0 T) :
    energy F t - energy F 0 = ∫ s in 0..t, work (dir T timeDir F) F s := by
  let G := dir T timeDir F
  have hG := dir_sobolev hT timeDir timeDir_norm.le hF
  let v (p : P) := 2 * (G p.1 p.2 * conj (F p.1 p.2)).re
  have hv : ContinuousOn v (slab T) :=
    (Complex.reCLM.continuous.comp_continuousOn
      (hG.1.continuousOn.mul (Complex.conjLIE.continuous.comp_continuousOn hF.1.continuousOn))).const_mul 2
  obtain ⟨K,hK,hb⟩ := square_envelope hT hG
  obtain ⟨L,hL,hb'⟩ := square_envelope hT hF
  have hs : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hp : (slab t) ⊆ (slab T) := fun _ h ↦ ⟨h.1, hs h.2⟩
  have hi : Integrable v (Measure.prod spaceMeasure (timeMeasure t)) := by
    refine prod_integrable (B := ∫ x, K x + L x) (hv.mono hp) fun s hs' ↦ ?_
    have hvs : Continuous (fun x ↦ v (x,s)) := hv.comp_continuous
      (continuous_id.prodMk continuous_const) (fun x ↦ ⟨mem_univ _,hs hs'⟩)
    have hbound (x : ℝ³) : ‖v (x,s)‖ ≤ K x + L x :=
      (real_work_le (G x s) (F x s)).trans (add_le_add (hb x s (hs hs')) (hb' x s (hs hs')))
    have hvi := (hK.add hL).mono' hvs.aestronglyMeasurable (.of_forall hbound)
    exact ⟨hvi, integral_mono hvi.norm (hK.add hL) hbound⟩
  rw [energy, energy, ← integral_sub (energy_slice_integrable hF ht)
    (energy_slice_integrable hF ⟨le_rfl,hT.le⟩)]
  change (∫ x, ‖F x t‖^2 - ‖F x 0‖^2) = ∫ s in 0..t, ∫ x, v (x,s)
  rw [intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc, ← integral_prod_symm v hi,
    integral_prod v hi]
  apply integral_congr_ae
  exact .of_forall fun x ↦ by
    change ‖F x t‖^2 - ‖F x 0‖^2 = ∫ s in Icc (0:ℝ) t, v (x,s)
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.1]
    have hvc := hv.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun s hs' ↦ show (x,s) ∈ slab T from ⟨mem_univ _,hs'⟩)
    exact (ftc_on ht hvc (fun s h ↦ sq_deriv (time_hasDeriv hT hF.1 x h))).symm

end GPFilament.Schrodinger

end
