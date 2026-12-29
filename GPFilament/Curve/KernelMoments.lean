/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.SymbolSampling
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Integrating continuous kernel values and their spatial derivatives -/

@[expose] public section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff

set_option autoImplicit false

noncomputable section

namespace GPFilament.NormalKernel

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {L : ℝ} [Fact (0 < L)]

def signedMoment : C(Field.OffsetSpace L, E) →L[ℝ] C(AddCircle L, E) :=
  Field.integrate (Field.intervalMeasure.restrict {h : Field.HalfPeriod L | 0 ≤ h.val}) -
    Field.integrate (Field.intervalMeasure.restrict {h : Field.HalfPeriod L | h.val < 0})

theorem signedMoment_apply (u : C(Field.OffsetSpace L, E)) (s : AddCircle L) :
    signedMoment u s = ∫ h : Field.HalfPeriod L, h.val.sign • u (s,h) ∂Field.intervalMeasure := by
  let μ : Measure (Field.HalfPeriod L) := Field.intervalMeasure
  let A : Set (Field.HalfPeriod L) := {h | 0 ≤ h.val}
  have hA : MeasurableSet A := measurableSet_le measurable_const measurable_subtypeVal
  have hneg : {h : Field.HalfPeriod L | h.val < 0} = Aᶜ := by ext h; simp [A, not_le]
  have hzero : ∀ᵐ h : Field.HalfPeriod L ∂μ, h.val ≠ 0 := by
    rw [ae_iff]
    have e : μ {h : Field.HalfPeriod L | h.val = 0} = 0 := by
      rw [show μ = Measure.comap Subtype.val volume from rfl,
        Measure.comap_apply Subtype.val Subtype.val_injective
          (fun _ => (MeasurableEmbedding.subtypeVal measurableSet_Icc).measurableSet_image.mpr) _
          (measurableSet_eq_fun measurable_subtypeVal measurable_const)]
      exact measure_mono_null (by rintro _ ⟨_, hx, rfl⟩; exact hx) (measure_singleton 0)
    simpa only [not_not] using e
  have hp : ∀ᵐ h ∂μ.restrict A, u (s,h) = h.val.sign • u (s,h) := by
    filter_upwards [ae_restrict_mem hA, ae_restrict_of_ae hzero] with h hh hn
    rw [Real.sign_of_pos (lt_of_le_of_ne hh hn.symm), one_smul]
  have hm : ∀ᵐ h ∂μ.restrict Aᶜ, -u (s,h) = h.val.sign • u (s,h) := by
    filter_upwards [ae_restrict_mem hA.compl] with h hh
    rw [Real.sign_of_neg (lt_of_not_ge hh), neg_one_smul]
  have hi : Integrable (fun h : Field.HalfPeriod L => u (s,h)) μ :=
    (u.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpos : IntegrableOn (fun h : Field.HalfPeriod L => h.val.sign • u (s,h)) A μ := hi.integrableOn.congr hp
  have hminus : IntegrableOn (fun h : Field.HalfPeriod L => h.val.sign • u (s,h)) Aᶜ μ := hi.neg.integrableOn.congr hm
  have hg : Integrable (fun h : Field.HalfPeriod L => h.val.sign • u (s,h)) μ :=
    integrableOn_univ.mp ((hpos.union hminus).mono_set (by simp))
  change (∫ h in A, u (s,h) ∂μ) - (∫ h in {h : Field.HalfPeriod L | h.val < 0}, u (s,h) ∂μ) = _
  rw [hneg, sub_eq_add_neg, ← integral_neg, integral_congr_ae hp, integral_congr_ae hm, integral_add_compl hA hg]

theorem signedMoment_translate {u u' : C(Field.OffsetSpace L, E)} (a : ℝ)
    (h : ∀ p : Field.OffsetSpace L, u' p = u (p.1 + (a : AddCircle L), p.2)) :
    signedMoment u' = translateCircle a (signedMoment u) := by
  ext s
  rw [translateCircle_apply, signedMoment_apply, signedMoment_apply]
  simp_rw [h]

theorem signedMoment_map [CompleteSpace E] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (A : E →L[ℝ] F) (u : C(Field.OffsetSpace L, E)) (s : AddCircle L) :
    signedMoment (ContinuousLinearMap.compLeftContinuous ℝ _ A u) s = A (signedMoment u s) := by
  have hi (μ : Measure (Field.HalfPeriod L)) [IsFiniteMeasure μ] :
      Integrable (fun r : Field.HalfPeriod L => u (s,r)) μ :=
    (u.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let μ₁ := Field.intervalMeasure.restrict {h : Field.HalfPeriod L | 0 ≤ h.val}
  let μ₂ := Field.intervalMeasure.restrict {h : Field.HalfPeriod L | h.val < 0}
  change (∫ r, A (u (s,r)) ∂μ₁) - (∫ r, A (u (s,r)) ∂μ₂) =
    A ((∫ r, u (s,r) ∂μ₁) - (∫ r, u (s,r) ∂μ₂))
  rw [A.integral_comp_comm (hi μ₁), A.integral_comp_comm (hi μ₂), map_sub]

variable [CompleteSpace E]

private theorem integratedKernelPair_hasDerivAt (μ : Measure (Field.HalfPeriod L)) [IsFiniteMeasure μ]
    (v : C(Field.OffsetSpace L, E × E))
    (hd : ∀ (t : ℝ) (r : Field.HalfPeriod L), HasDerivAt
      (fun t' : ℝ => (v ((t' : AddCircle L), r)).1) (v ((t : AddCircle L), r)).2 t)
    (s : ℝ) :
    HasDerivAt (fun t : ℝ => (Field.integrate μ v (t : AddCircle L)).1)
      (Field.integrate μ v (s : AddCircle L)).2 s := by
  let g (t : ℝ) (r : Field.HalfPeriod L) := (v ((t : AddCircle L), r)).1
  let d (t : ℝ) (r : Field.HalfPeriod L) := (v ((t : AddCircle L), r)).2
  have hv : Continuous (fun p : ℝ × Field.HalfPeriod L => v ((p.1 : AddCircle L), p.2)) :=
    v.continuous.comp (((AddCircle.continuous_mk' L).comp continuous_fst).prodMk continuous_snd)
  have hderiv : Continuous (fun p : ℝ × Field.HalfPeriod L => fderiv ℝ (g · p.2) p.1) := by
    change Continuous (fun p : ℝ × Field.HalfPeriod L => fderiv ℝ (fun t : ℝ => (v ((t : AddCircle L),p.2)).1) p.1)
    simp_rw [(hd _ _).hasFDerivAt.fderiv]
    exact (ContinuousLinearMap.toSpanSingletonLIE ℝ E).continuous.comp hv.snd
  have hF := hasFDerivAt_integral_of_continuousOn_fderiv (F := g) (μ := μ) (k := univ) (s := univ)
    (univ_mem (f := 𝓝 s)) isCompact_univ MeasurableSet.univ (measure_ne_top μ _) (subset_refl _)
    hv.fst.continuousOn (fun a _ t _ => (hd t a).differentiableAt.differentiableWithinAt) hderiv.continuousOn
  simp only [Measure.restrict_univ] at hF
  let first := ContinuousLinearMap.fst ℝ E E
  let second := ContinuousLinearMap.snd ℝ E E
  have hi (t : ℝ) : Integrable (fun r : Field.HalfPeriod L => v ((t : AddCircle L), r)) μ :=
    (v.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he (t : ℝ) : (Field.integrate μ v (t : AddCircle L)).1 = ∫ r, g t r ∂μ :=
    (first.integral_comp_comm (hi t)).symm
  have he' : (Field.integrate μ v (s : AddCircle L)).2 = ∫ r, d s r ∂μ :=
    (second.integral_comp_comm (hi s)).symm
  simp_rw [he, he']
  let ev := ContinuousLinearMap.apply ℝ E (1 : ℝ)
  have hint : Integrable (fun r => fderiv ℝ (g · r) s) μ :=
    (hderiv.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  convert hF.hasDerivAt using 1
  change (∫ r, d s r ∂μ) = ev (∫ r, fderiv ℝ (g · r) s ∂μ)
  rw [← ev.integral_comp_comm hint]
  apply integral_congr_ae
  exact Eventually.of_forall fun r => by
    change d s r = ev (fderiv ℝ (g · r) s)
    rw [(hd s r).hasFDerivAt.fderiv]
    simp [ev, d]

theorem signedMoment_hasDerivAt (v : C(Field.OffsetSpace L, E × E))
    (hd : ∀ (t : ℝ) (r : Field.HalfPeriod L), HasDerivAt
      (fun t' : ℝ => (v ((t' : AddCircle L), r)).1) (v ((t : AddCircle L), r)).2 t)
    (s : ℝ) :
    HasDerivAt (fun t : ℝ => (signedMoment v (t : AddCircle L)).1) (signedMoment v (s : AddCircle L)).2 s := by
  unfold signedMoment
  exact (integratedKernelPair_hasDerivAt _ v hd s).sub (integratedKernelPair_hasDerivAt _ v hd s)

end GPFilament.NormalKernel
