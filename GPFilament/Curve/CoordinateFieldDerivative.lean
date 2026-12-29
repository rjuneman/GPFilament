/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateDifferential
import GPFilament.Curve.FieldChart
import all GPFilament.Curve.FinitePart
import all GPFilament.Curve.FinitePartIntegrals

/-! # Pointwise derivatives of the finite-part field along a smooth graph -/

@[expose] public noncomputable section

open Function MeasureTheory Set
open scoped ContDiff

namespace GPFilament.Coordinate

open _root_.GPFilament.Field

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {L : ℝ} [Fact (0 < L)]

abbrev FieldPath := C(AddCircle L, FieldJet)

/-- Integrate the averaged numerator derivative with the sign of the offset. -/
def integrateField (L : ℝ) [Fact (0 < L)] : C(OffsetSpace L,ℝ³) →L[ℝ] C(AddCircle L,ℝ³) :=
  (integrate (intervalMeasure.restrict {h : HalfPeriod L | 0 ≤ h.val}) -
    integrate (intervalMeasure.restrict {h : HalfPeriod L | h.val < 0})) ∘L averageOffsets L

def finitePart (L : ℝ) [Fact (0 < L)] (u : FieldPath (L := L)) : C(AddCircle L, ℝ³) :=
  integrateField L (superposition jetDomain offsetSource (averageJets L u))

theorem finitePart_domain_open : IsOpen (fieldDomain L) := by
  have hs : fieldDomain L = (averageJets L) ⁻¹' {v | ∀ x, v x ∈ jetDomain} := Set.ext domain_iff
  rw [hs]
  exact (isOpen_forall_mem jetDomain_open).preimage (averageJets L).continuous

theorem finitePart_smooth : ContDiffOn ℝ ∞ (finitePart L) (fieldDomain L) := by
  apply (integrateField L).contDiff.comp_contDiffOn
  exact (contDiffOn_superposition jetDomain_open offsetSource_smooth (fun _ hv _ ↦
    superposition_apply offsetSource_smooth.continuousOn hv _)).comp (averageJets L).contDiff.contDiffOn
    (fun u hu ↦ (domain_iff u).mp hu)

theorem finitePart_translate : TranslationEquivariant (fieldDomain L) (finitePart L) := by
  intro a u hu
  have hv : translateCircle a u ∈ fieldDomain L := (domain_iff _).mpr fun x ↦ by
    rw [jets_translate]
    exact (domain_iff _).mp hu _
  refine ⟨hv,?_⟩
  ext x
  have e (h : HalfPeriod L) :
      superposition jetDomain offsetSource (averageJets L (translateCircle a u)) (x,h) =
        superposition jetDomain offsetSource (averageJets L u) (x+(a : AddCircle L),h) := by
    rw [superposition_apply offsetSource_smooth.continuousOn ((domain_iff _).mp hv),
      superposition_apply offsetSource_smooth.continuousOn ((domain_iff _).mp hu), jets_translate]
  unfold finitePart integrateField
  simp only [ContinuousLinearMap.comp_apply, sub_apply,
    integrate_apply, translateCircle_apply, averageOffsets_apply, e]

private theorem curveData_continuous {f : ℝ → ℝ³} (hf : ContDiff ℝ ∞ f) (s : ℝ) :
    Continuous (curveData f s) :=
  (((diff_smooth hf).prodMk ((diffDeriv_smooth hf).prodMk
    (average_smooth (smooth_deriv (smooth_deriv (smooth_deriv hf))) 2))).continuous.comp
    (continuous_const.prodMk continuous_id))

theorem finitePart_eval {Γ : ℝ → ℝ³} (hΓ : IsSmoothPeriodic L Γ)
    (hne : ∀ s h, h ∈ HalfPeriod L → dividedDiff Γ s h ≠ 0) :
    toCircle L (fieldJet Γ) ∈ fieldDomain L ∧ ∀ s : ℝ,
      finitePart L (toCircle L (fieldJet Γ)) (s : AddCircle L) = loopField L Γ s := by
  let u := toCircle L (fieldJet Γ)
  have hu : u ∈ fieldDomain L := (domain_iff _).mpr fun x ↦ by
    obtain ⟨x,h⟩ := x
    obtain ⟨s,rfl⟩ := Quotient.exists_rep x
    rw [averageJets_curve hΓ]
    exact hne s h.val h.property
  refine ⟨hu,fun s ↦ ?_⟩
  change fieldIntegral L (superposition jetDomain offsetSource (averageJets L u)) (s : AddCircle L) = loopField L Γ s
  unfold loopField
  have hsc : ContinuousOn (fun h ↦ offsetSource (curveData Γ s h)) (HalfPeriod L) :=
    offsetSource_smooth.continuousOn.comp (curveData_continuous hΓ.smooth s).continuousOn
      (fun h hh ↦ hne s h hh)
  refine fieldIntegral_eq _ _ (fun h hh ↦ deriv_curveNumerator hΓ.smooth s h (hne s h hh)) hsc ?_
  intro h
  rw [superposition_apply offsetSource_smooth.continuousOn ((domain_iff _).mp hu), averageJets_curve hΓ]
  rfl

theorem finitePart_derivative_eval {Γ X : ℝ → ℝ³} (hΓ : IsSmoothPeriodic L Γ)
    (hX : IsSmoothPeriodic L X) (hne : ∀ s h, h ∈ HalfPeriod L → dividedDiff Γ s h ≠ 0) (s : ℝ) :
    fderiv ℝ (finitePart L) (toCircle L (fieldJet Γ)) (toCircle L (fieldJet X)) (s : AddCircle L) =
      loopFieldVariation L Γ X s := by
  let u := toCircle L (fieldJet Γ)
  let v := toCircle L (fieldJet X)
  have hu := (finitePart_eval hΓ hne).1
  have hh := (fieldIntegral L).hasFDerivAt.comp u
    ((hasFDerivAt_superposition jetDomain_open (offsetSource_smooth.differentiableOn (by simp))
      (offsetSource_smooth.continuousOn_fderiv_of_isOpen jetDomain_open (by simp)) ((domain_iff _).mp hu)).comp u
      (averageJets L).hasFDerivAt)
  change fderiv ℝ (finitePart L) u v (s : AddCircle L) = _
  have hEq : fderiv ℝ (finitePart L) u = _ := hh.fderiv
  rw [hEq]
  change fieldIntegral L (pointwiseApply _ _ _
    (superposition jetDomain (fderiv ℝ offsetSource) (averageJets L u)) (averageJets L v)) _ = _
  have hsc : ContinuousOn (fun h ↦ fderiv ℝ offsetSource (curveData Γ s h) (curveData X s h)) (HalfPeriod L) :=
    ((offsetSource_smooth.continuousOn_fderiv_of_isOpen jetDomain_open (by simp)).comp
      (curveData_continuous hΓ.smooth s).continuousOn (fun h hh ↦ hne s h hh)).clm_apply
        (curveData_continuous hX.smooth s).continuousOn
  refine fieldIntegral_eq _ _ (fun h hh ↦ deriv_curveVariation hΓ.smooth hX.smooth s h (hne s h hh)) hsc ?_
  intro h
  rw [pointwiseApply_apply,superposition_apply
    (offsetSource_smooth.continuousOn_fderiv_of_isOpen jetDomain_open (by simp)) ((domain_iff _).mp hu),
    averageJets_curve hΓ,averageJets_curve hX]
  rfl

theorem fieldJet_deriv {Γ : ℝ → ℝ³} (hΓ : ContDiff ℝ ∞ Γ) :
    deriv (fieldJet Γ) = fieldJet (deriv Γ) := by
  funext s
  apply WithLp.ofLp_injective
  funext i
  let P := PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 3 × Fin 3 ↦ ℝ) i
  have hs : ContDiff ℝ ∞ (iteratedDeriv (i.1.val + 1) Γ) := FieldChart.iterated_smooth hΓ _
  have hJ : ContDiff ℝ ∞ (fieldJet Γ) := (fieldJet_smooth_periodic
    (L := 0) (⟨hΓ,fun x ↦ by simp⟩ : IsSmoothPeriodic 0 Γ)).smooth
  have he := (P.hasFDerivAt.comp_hasDerivAt s ((hJ.differentiable (by simp) s).hasDerivAt)).deriv
  change P (deriv (fieldJet Γ) s) = P (fieldJet (deriv Γ) s)
  rw [← he]
  let Q : ℝ³ →L[ℝ] ℝ := EuclideanSpace.proj i.2
  have hd := (Q.hasFDerivAt.comp_hasDerivAt s ((hs.differentiable (by simp) s).hasDerivAt)).deriv
  change deriv (Q ∘ iteratedDeriv (i.1.val+1) Γ) s = Q (iteratedDeriv (i.1.val+1) (deriv Γ) s)
  rw [hd, ← iteratedDeriv_succ, iteratedDeriv_succ']

/-- Variation in the direction of a spatial translation commutes with the finite-part field. -/
theorem loopFieldVariation_tangent {Γ : ℝ → ℝ³} (hΓ : IsSmoothPeriodic L Γ)
    (hne : ∀ s h, h ∈ HalfPeriod L → dividedDiff Γ s h ≠ 0) (s : ℝ) :
    loopFieldVariation L Γ (deriv Γ) s = deriv (loopField L Γ) s := by
  have hd := hasDerivAt_evaluation finitePart_domain_open finitePart_smooth finitePart_translate
    (fieldJet_smooth_periodic hΓ) (finitePart_eval hΓ hne).1 s
  rw [funext (finitePart_eval hΓ hne).2, fieldJet_deriv hΓ.smooth,
    finitePart_derivative_eval hΓ hΓ.deriv hne] at hd
  exact hd.deriv.symm

end GPFilament.Coordinate
