/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.FinitePartIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Smoothness and variation of the finite-part map -/

@[expose] public section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace Matrix Interval

noncomputable section

namespace GPFilament

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "J" => ℝ³ × ℝ³ × ℝ³

open _root_.GPFilament.Field

private def signedIntegral (L : ℝ) [Fact (0 < L)] : C(OffsetSpace L,ℝ³) →L[ℝ] C(AddCircle L,ℝ³) :=
  integrate (intervalMeasure.restrict {h : HalfPeriod L | 0 ≤ h.val}) -
    integrate (intervalMeasure.restrict {h : HalfPeriod L | h.val < 0})

private theorem scale_sub_eq {L : ℝ} (hL : 0 < L) {f f' : ℝ → ℝ³}
    (hd : ∀ r ∈ Icc (-(L/2)) (L/2), HasDerivAt f (f' r) r)
    (hc : ContinuousOn f' (Icc (-(L/2)) (L/2))) (h : HalfPeriod L) :
    h.val • (∫ r in (0 : ℝ)..1, f' (r * h.val)) = f h.val - f 0 := by
  have hsub : uIcc 0 h.val ⊆ Icc (-(L/2)) (L/2) := by
    change Icc (min 0 h.val) (max 0 h.val) ⊆ _
    exact Icc_subset_Icc (le_min (by linarith) h.property.1) (max_le (by linarith) h.property.2)
  have hi : (∫ r in (0 : ℝ)..h.val, f' r) = f h.val - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr => hd r (hsub hr))
      ((hc.mono hsub).intervalIntegrable)
  calc
    _ = ∫ r in (0 : ℝ)..h.val, f' r := by
      simpa only [zero_mul, one_mul] using intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1) f' h.val
    _ = _ := hi

private theorem signedIntegral_eq {L : ℝ} [Fact (0 < L)] (u : C(OffsetSpace L,ℝ³)) (x : AddCircle L)
    (g : ℝ → ℝ³) (hg : ∀ h : HalfPeriod L, h.val ≠ 0 →
      g h.val = |h.val|⁻¹ • h.val • u (x,h)) :
    signedIntegral L u x = ∫ h : HalfPeriod L, g h.val ∂intervalMeasure := by
  let μ : Measure (HalfPeriod L) := intervalMeasure
  let A : Set (HalfPeriod L) := {h | 0 ≤ h.val}
  have hA : MeasurableSet A := measurableSet_le measurable_const measurable_subtypeVal
  have hneg : {h : HalfPeriod L | h.val < 0} = Aᶜ := by
    ext h
    simp [A, not_le]
  have hib : Integrable (fun h : HalfPeriod L ↦ u (x,h)) μ :=
    (u.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : ∀ᵐ h : HalfPeriod L ∂μ, h.val ≠ 0 := by
    have e : μ {h : HalfPeriod L | h.val = 0} = 0 := by
      rw [show μ = Measure.comap Subtype.val volume from rfl,
        Measure.comap_apply Subtype.val Subtype.val_injective
          (fun _ ↦ (MeasurableEmbedding.subtypeVal measurableSet_Icc).measurableSet_image.mpr) _
          (measurableSet_eq_fun measurable_subtypeVal measurable_const)]
      exact measure_mono_null (by rintro _ ⟨_, hx, rfl⟩; exact hx) (measure_singleton 0)
    simpa [ae_iff] using e
  have epos : ∀ᵐ h ∂μ.restrict A, u (x,h) = g h.val := by
    filter_upwards [ae_restrict_mem hA, ae_restrict_of_ae he] with h hh hne
    have hpos : 0 < h.val := lt_of_le_of_ne hh (Ne.symm hne)
    rw [hg h hne, abs_of_pos hpos, smul_smul, inv_mul_cancel₀ hne, one_smul]
  have eneg : ∀ᵐ h ∂μ.restrict Aᶜ, -u (x,h) = g h.val := by
    filter_upwards [ae_restrict_mem hA.compl, ae_restrict_of_ae he] with h hh hne
    have hneg : h.val < 0 := lt_of_not_ge hh
    rw [hg h hne, abs_of_neg hneg, smul_smul, inv_neg, neg_mul, inv_mul_cancel₀ hne, neg_one_smul]
  have hpos : IntegrableOn (fun h : HalfPeriod L ↦ g h.val) A μ := hib.integrableOn.congr epos
  have hminus : IntegrableOn (fun h : HalfPeriod L ↦ g h.val) Aᶜ μ := hib.neg.integrableOn.congr eneg
  have hgi : Integrable (fun h : HalfPeriod L ↦ g h.val) μ :=
    integrableOn_univ.mp ((hpos.union hminus).mono_set (by simp))
  change (∫ h in A, u (x,h) ∂μ) - (∫ h in {h : HalfPeriod L | h.val < 0}, u (x,h) ∂μ) = _
  rw [hneg, sub_eq_add_neg, ← integral_neg, integral_congr_ae epos, integral_congr_ae eneg,
    integral_add_compl hA hgi]

private def fieldIntegral (L : ℝ) [Fact (0 < L)] : C(OffsetSpace L,ℝ³) →L[ℝ] C(AddCircle L,ℝ³) :=
  signedIntegral L ∘L averageOffsets L

private theorem fieldIntegral_eq {L : ℝ} [Fact (0 < L)] (u : C(OffsetSpace L,ℝ³)) (x : AddCircle L)
    {f f' : ℝ → ℝ³}
    (hd : ∀ r ∈ Icc (-(L/2)) (L/2), HasDerivAt f (f' r) r)
    (hc : ContinuousOn f' (Icc (-(L/2)) (L/2)))
    (he : ∀ h : HalfPeriod L, u (x,h) = f' h.val) :
    fieldIntegral L u x = ∫ h in (-(L/2))..(L/2), |h|⁻¹ • (f h - f 0) := by
  have hL : 0 < L := Fact.out
  change signedIntegral L (averageOffsets L u) x = _
  let g (h : ℝ) := |h|⁻¹ • (f h - f 0)
  have heq (h : HalfPeriod L) (_ : h.val ≠ 0) : g h.val = |h.val|⁻¹ • h.val • averageOffsets L u (x,h) := by
    rw [averageOffsets_apply]
    simp_rw [he]
    change |h.val|⁻¹ • (f h.val - f 0) =
      |h.val|⁻¹ • h.val • (∫ r : UnitInterval, f' (r.val * h.val) ∂intervalMeasure)
    rw [integral_intervalMeasure zero_le_one (fun r : ℝ => f' (r * h.val))]
    exact congrArg (fun v : ℝ³ => |h.val|⁻¹ • v) (scale_sub_eq hL hd hc h).symm
  exact (signedIntegral_eq _ _ g heq).trans (integral_intervalMeasure (by linarith) g)

private theorem on_circle {L : ℝ} {f : ℝ → ℝ³} (u : C(AddCircle L,ℝ³))
    (h : ∀ s : ℝ, u (s : AddCircle L) = f s) : toCircle L f = u := by
  have he : f = fun s : ℝ ↦ u (s : AddCircle L) := (funext h).symm
  have hc : Continuous f := by rw [he]; exact u.continuous.comp (AddCircle.continuous_mk' L)
  have hp : Periodic f L := by
    intro s
    rw [← h, ← h, AddCircle.coe_add, AddCircle.coe_period, add_zero]
  ext x
  obtain ⟨s,rfl⟩ := Quotient.exists_rep x
  rw [toCircle_apply hc hp, h]

private theorem averageJets_curve {L : ℝ} [Fact (0 < L)] {c : ℝ → ℝ³} (hc : IsSmoothPeriodic L c)
    (s : ℝ) (h : HalfPeriod L) :
    averageJets L (toCircle L (fieldJet c)) ((s : AddCircle L),h) =
      (dividedDiff c s h.val, dividedDiffDeriv c s h.val,
        Field.average (deriv (deriv (deriv c))) 2 s h.val) := by
  let f₁ (r : ℝ) := deriv c (s+r*h.val)
  let f₂ (r : ℝ) := r • deriv (deriv c) (s+r*h.val)
  let f₃ (r : ℝ) := r^2 • deriv (deriv (deriv c)) (s+r*h.val)
  let f (r : ℝ) : J := (f₁ r, f₂ r, f₃ r)
  change (∫ r : UnitInterval, pack (((s : AddCircle L),h),r)
      (toCircle L (fieldJet c) (jetPull L (((s : AddCircle L),h),r))) ∂intervalMeasure) = _
  have ep (r : UnitInterval) : pack (((s : AddCircle L),h),r)
      (toCircle L (fieldJet c) (jetPull L (((s : AddCircle L),h),r))) = f r := by
    simp only [jetPull, ← AddCircle.coe_add]
    rw [toCircle_apply (fieldJet_smooth_periodic hc).smooth.continuous (fieldJet_smooth_periodic hc).periodic]
    simp only [pack, jetProjection_fieldJet, f, f₁, f₂, f₃]
    norm_num [iteratedDeriv_succ, iteratedDeriv_zero]
  simp_rw [ep]
  rw [integral_intervalMeasure zero_le_one f]
  have hc₁ := hc.deriv.smooth.continuous
  have hc₂ := hc.deriv.deriv.smooth.continuous
  have hc₃ := hc.deriv.deriv.deriv.smooth.continuous
  have hi₁ : IntervalIntegrable f₁ volume 0 1 := (show Continuous f₁ by unfold f₁; fun_prop).intervalIntegrable _ _
  have hi₂ : IntervalIntegrable f₂ volume 0 1 := (show Continuous f₂ by unfold f₂; fun_prop).intervalIntegrable _ _
  have hi₃ : IntervalIntegrable f₃ volume 0 1 := (show Continuous f₃ by unfold f₃; fun_prop).intervalIntegrable _ _
  unfold dividedDiff dividedDiffDeriv Field.average
  change (∫ r in (0 : ℝ)..1, (f₁ r, f₂ r, f₃ r)) =
    (∫ r in (0 : ℝ)..1, f₁ r, ∫ r in (0 : ℝ)..1, f₂ r, ∫ r in (0 : ℝ)..1, f₃ r)
  simp only [intervalIntegral.integral_of_le zero_le_one]
  rw [integral_pair hi₁.1 (hi₂.1.prodMk hi₃.1), integral_pair hi₂.1 hi₃.1]

private def curveData (c : ℝ → ℝ³) (s h : ℝ) : J :=
  (dividedDiff c s h, dividedDiffDeriv c s h, Field.average (deriv (deriv (deriv c))) 2 s h)

private theorem data_deriv {c : ℝ → ℝ³} (hc : ContDiff ℝ ∞ c) (s h : ℝ) :
    HasDerivAt (fun r ↦ jetValue (curveData c s r)) (jetOffset (curveData c s h)) h := by
  have hd := average_deriv (smooth_deriv (smooth_deriv hc)) 1 s h
  have e : Field.average (deriv (deriv c)) 1 s = dividedDiffDeriv c s := by
    funext r
    simp [Field.average, dividedDiffDeriv]
  rw [e] at hd
  exact (hasDerivAt_dividedDiff hc s h).prodMk hd

private theorem deriv_curveNumerator {c : ℝ → ℝ³} (hc : ContDiff ℝ ∞ c) (s h : ℝ)
    (hn : dividedDiff c s h ≠ 0) :
    HasDerivAt (fieldNumerator c s) (offsetSource (curveData c s h)) h := by
  have hm : jetValue (curveData c s h) ∈ sourceDomain := hn
  have hs := (source_smooth.differentiableOn (by simp) _ hm).differentiableAt (sourceDomain_open.mem_nhds hm)
  exact hs.hasFDerivAt.comp_hasDerivAt h (data_deriv hc s h)

set_option maxHeartbeats 600000 in
private theorem deriv_curveVariation {c X : ℝ → ℝ³} (hc : ContDiff ℝ ∞ c) (hX : ContDiff ℝ ∞ X)
    (s h : ℝ) (hn : dividedDiff c s h ≠ 0) :
    HasDerivAt (fieldVariation c X s)
      (fderiv ℝ offsetSource (curveData c s h) (curveData X s h)) h := by
  have ho : IsOpen {r : ℝ | dividedDiff c s r ≠ 0} :=
    isOpen_compl_singleton.preimage ((diff_smooth hc).continuous.comp (continuous_const.prodMk continuous_id))
  have ee : (fun r : ℝ =>
      fderiv ℝ source (jetValue (curveData c s r)) (jetValue (curveData X s r))) =ᶠ[𝓝 h] fieldVariation c X s := by
    filter_upwards [ho.mem_nhds hn] with r hr
    exact source_deriv _ _ hr
  have hs := source_smooth.contDiffAt (sourceDomain_open.mem_nhds (show jetValue (curveData c s h) ∈ sourceDomain from hn))
  have hd := (hs.fderiv_right (by simp : (1 : ℕ∞ω)+1 ≤ ∞)).differentiableAt (by simp)
  have hh := (hd.hasFDerivAt.comp_hasDerivAt h (data_deriv hc s h)).clm_apply (data_deriv hX s h)
  rw [offsetSource_deriv _ _ hn]
  exact hh.congr_of_eventuallyEq ee.symm

private def fieldMap (L : ℝ) [Fact (0 < L)] (u : C(AddCircle L,FieldJet)) : C(AddCircle L,ℝ³) :=
  fieldIntegral L (superposition jetDomain offsetSource (averageJets L u))

private theorem domain_iff {L : ℝ} [Fact (0 < L)] (u : C(AddCircle L,FieldJet)) :
    u ∈ fieldDomain L ↔ ∀ x, averageJets L u x ∈ jetDomain := by
  constructor
  · intro hu x
    change (averageJets L u x).1 ≠ 0
    rw [averageJets_fst]
    exact hu x.1 x.2 x.2.property
  · intro hu x h hh
    have H : (averageJets L u (x,⟨h,hh⟩)).1 ≠ 0 := hu (x,⟨h,hh⟩)
    rw [averageJets_fst] at H
    exact H

private theorem jets_translate {L : ℝ} [Fact (0 < L)] (a : ℝ)
    (u : C(AddCircle L,FieldJet)) (x : OffsetSpace L) :
    averageJets L (translateCircle a u) x = averageJets L u (x.1 + (a : AddCircle L), x.2) := by
  change (∫ r : UnitInterval, _ ∂intervalMeasure) = ∫ r : UnitInterval, _ ∂intervalMeasure
  apply integral_congr_ae
  exact .of_forall fun r ↦ by
    change pack (x,r) (translateCircle a u (jetPull L (x,r))) =
      pack ((x.1+(a : AddCircle L),x.2),r) (u (jetPull L ((x.1+(a : AddCircle L),x.2),r)))
    simp only [translateCircle_apply, pack, jetPull, add_right_comm]

/-- C4, smoothness and the first variation of the finite-part map on curve jets. -/
theorem finite_part_variation {L : ℝ} [Fact (0 < L)] :
    ∃ 𝔑 : C(AddCircle L, FieldJet) → C(AddCircle L, ℝ³),
      IsOpen (fieldDomain L) ∧ ContDiffOn ℝ ∞ 𝔑 (fieldDomain L) ∧ TranslationEquivariant (fieldDomain L) 𝔑 ∧
      ∀ {c : ℝ → ℝ³}, IsSmoothPeriodic L c →
        (∀ s h, h ∈ Icc (-(L / 2)) (L / 2) → dividedDiff c s h ≠ 0) →
        toCircle L (fieldJet c) ∈ fieldDomain L ∧
        𝔑 (toCircle L (fieldJet c)) = toCircle L (fun s ↦ ∫ h in (-(L / 2))..(L / 2),
          |h|⁻¹ • (fieldNumerator c s h - fieldNumerator c s 0)) ∧
        ∀ {X : ℝ → ℝ³}, IsSmoothPeriodic L X →
          fderiv ℝ 𝔑 (toCircle L (fieldJet c)) (toCircle L (fieldJet X)) =
            toCircle L fun s ↦ ∫ h in (-(L / 2))..(L / 2),
              |h|⁻¹ • (fieldVariation c X s h - fieldVariation c X s 0) := by
  have hs : fieldDomain L = (averageJets L) ⁻¹' {v | ∀ x, v x ∈ jetDomain} := Set.ext domain_iff
  have hd (u : C(AddCircle L,FieldJet)) (hu : u ∈ fieldDomain L) :=
    (hasFDerivAt_superposition jetDomain_open (offsetSource_smooth.differentiableOn (by simp))
      (offsetSource_smooth.continuousOn_fderiv_of_isOpen jetDomain_open (by simp)) ((domain_iff u).mp hu)).comp u
      (averageJets L).hasFDerivAt
  refine ⟨fieldMap L, ?_, ?_, ?_, ?_⟩
  · rw [hs]
    exact (isOpen_forall_mem jetDomain_open).preimage (averageJets L).continuous
  · apply (fieldIntegral L).contDiff.comp_contDiffOn
    exact (contDiffOn_superposition jetDomain_open offsetSource_smooth (fun _ hv _ ↦
      superposition_apply offsetSource_smooth.continuousOn hv _)).comp (averageJets L).contDiff.contDiffOn
      (fun u hu ↦ (domain_iff u).mp hu)
  · intro a u hu
    have hv : translateCircle a u ∈ fieldDomain L := (domain_iff _).mpr fun x ↦ by
      rw [jets_translate]
      exact (domain_iff _).mp hu _
    refine ⟨hv, ?_⟩
    ext x
    have e (h : HalfPeriod L) :
        superposition jetDomain offsetSource (averageJets L (translateCircle a u)) (x,h) =
          superposition jetDomain offsetSource (averageJets L u) (x+(a : AddCircle L),h) := by
      rw [superposition_apply offsetSource_smooth.continuousOn ((domain_iff _).mp hv),
        superposition_apply offsetSource_smooth.continuousOn ((domain_iff _).mp hu), jets_translate]
    unfold fieldMap fieldIntegral signedIntegral
    simp only [ContinuousLinearMap.comp_apply, sub_apply,
      integrate_apply, translateCircle_apply, averageOffsets_apply, e]
  · intro c hc hn
    let u := toCircle L (fieldJet c)
    have hu : u ∈ fieldDomain L := (domain_iff _).mpr fun x ↦ by
      obtain ⟨x,r⟩ := x
      obtain ⟨s,rfl⟩ := Quotient.exists_rep x
      rw [averageJets_curve hc]
      exact hn s r.val r.property
    refine ⟨hu, (on_circle _ ?_).symm, ?_⟩
    · intro s
      unfold fieldMap
      have hsc : ContinuousOn (fun r ↦ offsetSource (curveData c s r)) (HalfPeriod L) := by
        apply offsetSource_smooth.continuousOn.comp _ (fun r hr ↦ hn s r hr)
        unfold curveData
        exact (((diff_smooth hc.smooth).prodMk ((diffDeriv_smooth hc.smooth).prodMk
          (average_smooth (smooth_deriv (smooth_deriv (smooth_deriv hc.smooth))) 2))).continuous.comp
          (continuous_const.prodMk continuous_id)).continuousOn
      refine fieldIntegral_eq _ _ (fun r hr ↦ deriv_curveNumerator hc.smooth s r (hn s r hr)) hsc ?_
      intro h
      rw [superposition_apply offsetSource_smooth.continuousOn ((domain_iff _).mp hu), averageJets_curve hc]
      rfl
    · intro X hX
      let v := toCircle L (fieldJet X)
      have hh := (fieldIntegral L).hasFDerivAt.comp u (hd u hu)
      change fderiv ℝ (fieldMap L) u v = _
      have hEq : fderiv ℝ (fieldMap L) u = _ := hh.fderiv
      rw [hEq]
      apply Eq.symm
      apply on_circle
      intro s
      change fieldIntegral L (pointwiseApply _ _ _
        (superposition jetDomain (fderiv ℝ offsetSource) (averageJets L u)) (averageJets L v)) _ = _
      have hdata (f : ℝ → ℝ³) (hf : ContDiff ℝ ∞ f) : Continuous (curveData f s) :=
        (((diff_smooth hf).prodMk ((diffDeriv_smooth hf).prodMk
          (average_smooth (smooth_deriv (smooth_deriv (smooth_deriv hf))) 2))).continuous.comp
          (continuous_const.prodMk continuous_id))
      have hsc : ContinuousOn (fun r ↦ fderiv ℝ offsetSource (curveData c s r) (curveData X s r)) (HalfPeriod L) :=
        ((offsetSource_smooth.continuousOn_fderiv_of_isOpen jetDomain_open (by simp)).comp
          (hdata c hc.smooth).continuousOn (fun r hr ↦ hn s r hr)).clm_apply (hdata X hX.smooth).continuousOn
      refine fieldIntegral_eq _ _ (fun r hr ↦ deriv_curveVariation hc.smooth hX.smooth s r (hn s r hr)) hsc ?_
      intro h
      rw [pointwiseApply_apply, superposition_apply
        (offsetSource_smooth.continuousOn_fderiv_of_isOpen jetDomain_open (by simp)) ((domain_iff _).mp hu),
        averageJets_curve hc, averageJets_curve hX]
      rfl

end GPFilament
