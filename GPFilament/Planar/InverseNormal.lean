/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.InverseSource
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Kernel normalization for the planar inverse -/

@[expose] public section

open MeasureTheory Set Filter Function Metric
open scoped ContDiff Topology InnerProductSpace ENNReal

set_option autoImplicit false

noncomputable section

namespace GPFilament

open GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The phase field of the degree-one vortex. -/
def phaseField (w : ℝ → ℝ) (x : ℝ²) : ℂ := Complex.I * GLSolvability.vortex w x

/-- The real pairing with the phase field on the disk of radius two. -/
def phaseMoment (w : ℝ → ℝ) (u : ℝ² → ℂ) : ℝ := ∫ x in ball 0 2, ⟪u x, phaseField w x⟫_ℝ

/-- The two normalizations of the planar inverse. -/
def PlanarNormalized (w : ℝ → ℝ) (u : ℝ² → ℂ) : Prop := u 0 = 0 ∧ phaseMoment w u = 0

theorem continuous_phaseField {w : ℝ → ℝ} (hw : IsVortexProfile w) : Continuous (phaseField w) :=
  continuous_const.mul hw.toGL.contDiff_vortex.continuous

theorem integrableOn_phasePair {w : ℝ → ℝ} (hw : IsVortexProfile w) {u : ℝ² → ℂ} (hu : Continuous u) :
    IntegrableOn (fun x => ⟪u x, phaseField w x⟫_ℝ) (ball 0 2) :=
  ((hu.inner (continuous_phaseField hw)).continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℝ²) 2)).mono_set
    ball_subset_closedBall

theorem phaseMoment_add {w : ℝ → ℝ} (hw : IsVortexProfile w) {u v : ℝ² → ℂ} (hu : Continuous u) (hv : Continuous v) :
    phaseMoment w (u + v) = phaseMoment w u + phaseMoment w v := by
  simp only [phaseMoment, Pi.add_apply, inner_add_left]
  exact integral_add (integrableOn_phasePair hw hu) (integrableOn_phasePair hw hv)

theorem phaseMoment_sub {w : ℝ → ℝ} (hw : IsVortexProfile w) {u v : ℝ² → ℂ} (hu : Continuous u) (hv : Continuous v) :
    phaseMoment w (u - v) = phaseMoment w u - phaseMoment w v := by
  simp only [phaseMoment, Pi.sub_apply, inner_sub_left]
  exact integral_sub (integrableOn_phasePair hw hu) (integrableOn_phasePair hw hv)

theorem phaseMoment_smul {w : ℝ → ℝ} (u : ℝ² → ℂ) (c : ℝ) :
    phaseMoment w (c • u) = c * phaseMoment w u := by
  simp only [phaseMoment, Pi.smul_apply, real_inner_smul_left, integral_const_mul]

theorem PlanarNormalized.add {w : ℝ → ℝ} (hw : IsVortexProfile w) {u v : ℝ² → ℂ}
    (hu : Continuous u) (hv : Continuous v) (hu' : PlanarNormalized w u) (hv' : PlanarNormalized w v) :
    PlanarNormalized w (u + v) := by
  exact ⟨by simp [hu'.1, hv'.1], by rw [phaseMoment_add hw hu hv, hu'.2, hv'.2, add_zero]⟩

theorem PlanarNormalized.sub {w : ℝ → ℝ} (hw : IsVortexProfile w) {u v : ℝ² → ℂ}
    (hu : Continuous u) (hv : Continuous v) (hu' : PlanarNormalized w u) (hv' : PlanarNormalized w v) :
    PlanarNormalized w (u - v) := by
  exact ⟨by simp [hu'.1, hv'.1], by rw [phaseMoment_sub hw hu hv, hu'.2, hv'.2, sub_zero]⟩

theorem PlanarNormalized.smul {w : ℝ → ℝ} {u : ℝ² → ℂ} (hu : PlanarNormalized w u) (c : ℝ) :
    PlanarNormalized w (c • u) :=
  ⟨by simp [hu.1], by rw [phaseMoment_smul, hu.2, mul_zero]⟩

theorem vortex_odd (w : ℝ → ℝ) (x : ℝ²) : GLSolvability.vortex w (-x) = -GLSolvability.vortex w x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [GLSolvability.vortex]
  · simp only [GLSolvability.vortex, neg_eq_zero, hx, ite_false, norm_neg, PiLp.neg_apply, Complex.ofReal_neg]
    ring

private theorem fderiv_vortex_even {w : ℝ → ℝ} (hw : IsVortexProfile w) (x b : ℝ²) :
    fderiv ℝ (GLSolvability.vortex w) (-x) b = fderiv ℝ (GLSolvability.vortex w) x b := by
  let W := GLSolvability.vortex w
  have hW (x : ℝ²) := (hw.toGL.contDiff_vortex.differentiable (by simp) x).hasFDerivAt
  have hneg : HasFDerivAt (fun y : ℝ² => -y) (-(ContinuousLinearMap.id ℝ ℝ²)) x :=
    (ContinuousLinearMap.id ℝ ℝ²).hasFDerivAt.neg
  have h1 := (hW (-x)).comp x hneg
  have h2 := (hW x).neg
  rw [← show W ∘ Neg.neg = -GLSolvability.vortex w from funext (vortex_odd w)] at h2
  have h := h1.unique h2
  have h' := congrArg (fun L : ℝ² →L[ℝ] ℂ => L b) h
  simpa [W] using h'

private theorem phaseMoment_translation {w : ℝ → ℝ} (hw : IsVortexProfile w) (b : ℝ²) :
    phaseMoment w (fun x => fderiv ℝ (GLSolvability.vortex w) x b) = 0 := by
  let f (x : ℝ²) := ⟪fderiv ℝ (GLSolvability.vortex w) x b, phaseField w x⟫_ℝ
  let F := (ball (0 : ℝ²) 2).indicator f
  have hf x : f (-x) = -f x := by
    simp [f, fderiv_vortex_even hw, phaseField, vortex_odd]
    ring
  have hF (x : ℝ²) : F (-x) = -F x := by
    have he : -x ∈ ball (0 : ℝ²) 2 ↔ x ∈ ball (0 : ℝ²) 2 := by simp
    dsimp only [F]
    by_cases h : x ∈ ball (0 : ℝ²) 2
    · rw [indicator_of_mem (he.mpr h), indicator_of_mem h, hf]
    · rw [indicator_of_notMem (fun hn => h (he.mp hn)), indicator_of_notMem h, neg_zero]
  have hi := (Measure.measurePreserving_neg (volume : Measure ℝ²)).integral_comp'
    (f := MeasurableEquiv.neg ℝ²) F
  change (∫ x, F (-x)) = ∫ x, F x at hi
  simp_rw [hF] at hi
  rw [integral_neg] at hi
  have hz : (∫ x, F x) = 0 := by linarith
  simpa [F, f, phaseMoment, integral_indicator measurableSet_ball] using hz

private theorem phaseMoment_phaseField_pos {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    0 < phaseMoment w (phaseField w) := by
  let f (x : ℝ²) : ℝ := ⟪phaseField w x, phaseField w x⟫_ℝ
  have hf : Continuous f := (continuous_phaseField hw).inner (continuous_phaseField hw)
  have hi := integrableOn_phasePair hw (continuous_phaseField hw)
  have hne (x : ℝ²) (hx : x ≠ 0) : f x ≠ 0 := by
    rw [show f x = ‖phaseField w x‖ ^ 2 by simp [f]]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (mul_ne_zero Complex.I_ne_zero (hw.toGL.vortex_ne_zero hx)))
  let e : ℝ² := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  rw [phaseMoment, setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x => real_inner_self_nonneg) hi]
  exact (hf.isOpen_support.inter isOpen_ball).measure_pos volume
    ⟨e, mem_support.mpr (hne e (norm_pos_iff.mp (by rw [he]; exact one_pos))),
      mem_ball_zero_iff.mpr (by rw [he]; norm_num)⟩

theorem contDiff_kernelField {w : ℝ → ℝ} (hw : IsVortexProfile w) (a : ℝ) (b : ℝ²) :
    ContDiff ℝ ∞ (kernelField w a b) :=
  (contDiff_const.mul (contDiff_const.mul hw.toGL.contDiff_vortex)).add
    ((hw.toGL.contDiff_vortex.fderiv_right (by simp)).clm_apply contDiff_const)

theorem linearizedOp_kernelField {w : ℝ → ℝ} (hw : IsVortexProfile w) (a : ℝ) (b x : ℝ²) :
    linearizedOp w (kernelField w a b) x = 0 := by
  have hb : (b 1) • EuclideanSpace.single 1 1 - (-(b 0)) • EuclideanSpace.single 0 1 = b := by
    ext i
    fin_cases i <;> simp
  exact hb ▸ linearizedOp_kernelField_eq_zero hw a (b 1) (-(b 0)) x

theorem kernelField_apply_zero (w : ℝ → ℝ) (a : ℝ) (b : ℝ²) :
    kernelField w a b 0 = fderiv ℝ (GLSolvability.vortex w) 0 b := by simp [kernelField, GLSolvability.vortex]

theorem phaseMoment_kernelField {w : ℝ → ℝ} (hw : IsVortexProfile w) (a : ℝ) (b : ℝ²) :
    phaseMoment w (kernelField w a b) = a * phaseMoment w (phaseField w) := by
  let f : ℝ² → ℂ := fun x => fderiv ℝ (GLSolvability.vortex w) x b
  have hf : Continuous f := (hw.toGL.contDiff_vortex.continuous_fderiv (by simp)).clm_apply continuous_const
  change phaseMoment w (a • phaseField w + f) = _
  rw [phaseMoment_add hw ((continuous_phaseField hw).const_smul a) hf, phaseMoment_smul,
    phaseMoment_translation hw b, add_zero]

theorem exists_normalizing_kernel {w : ℝ → ℝ} (hw : IsVortexProfile w) {u : ℝ² → ℂ} (hu : Continuous u) :
    ∃ a : ℝ, ∃ b : ℝ², PlanarNormalized w (u - kernelField w a b) := by
  obtain ⟨α, hα, _, hα'⟩ := hw.exists_hasFDerivAt_zero
  have hD : fderiv ℝ (GLSolvability.vortex w) 0 = α • planeToComplex := hα'.fderiv
  let a := phaseMoment w u / phaseMoment w (phaseField w)
  let b : ℝ² := α⁻¹ • !₂[(u 0).re, (u 0).im]
  have hb : fderiv ℝ (GLSolvability.vortex w) 0 b = u 0 := by
    rw [hD]
    simp [b, planeToComplex_apply, Complex.real_smul]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, inv_mul_cancel₀ hα.ne', ← mul_assoc]
  refine ⟨a, b, ⟨by simp [kernelField_apply_zero, hb], ?_⟩⟩
  rw [phaseMoment_sub hw hu (contDiff_kernelField hw a b).continuous, phaseMoment_kernelField hw]
  simp [a, div_mul_cancel₀ _ (phaseMoment_phaseField_pos hw).ne']

theorem kernelField_eq_zero_of_normalized {w : ℝ → ℝ} (hw : IsVortexProfile w) {a : ℝ} {b : ℝ²}
    (h : PlanarNormalized w (kernelField w a b)) : kernelField w a b = 0 := by
  obtain ⟨α, hα, _, hα'⟩ := hw.exists_hasFDerivAt_zero
  have hD : fderiv ℝ (GLSolvability.vortex w) 0 = α • planeToComplex := hα'.fderiv
  have hb := h.1
  rw [kernelField_apply_zero, hD] at hb
  have hb' : b = 0 := by
    have hn := congrArg norm hb
    simpa [norm_smul, Real.norm_of_nonneg hα.le, norm_planeToComplex, hα.ne'] using hn
  have ha := h.2
  rw [phaseMoment_kernelField hw, mul_eq_zero] at ha
  have ha' := ha.resolve_right (phaseMoment_phaseField_pos hw).ne'
  rw [ha', hb']
  funext x
  simp [kernelField]

theorem eq_kernelField_of_low_growth {w : ℝ → ℝ} (hw : IsVortexProfile w) {u : ℝ² → ℂ}
    (hu : ContDiff ℝ ∞ u) (he : ∀ x, linearizedOp w u x = 0) (hlo : HasLowGrowth w u) :
    ∃ a : ℝ, ∃ b : ℝ², u = kernelField w a b := by
  obtain ⟨N, Z, κ, hN, _, hmode⟩ := mode_green hw 1
  have hn := hN le_rfl
  subst N
  let h : ℝ² → ℂ := 0
  have ho : HasOrder w (4 * 0 + 20) 0 (((1 : ℕ) : ℝ) - 2) 1 0 h := by
    constructor <;> intro k hk x hx <;> simp [h, psi]
  obtain ⟨C, L, hC⟩ := hmode 1 (by norm_num) 0
  obtain ⟨a, b, hab⟩ := hC (h := h) (A := 0) contDiff_const HasCompactSupport.zero ho
    (Or.inl le_rfl) hu he hlo
  let v := fun x => u x - kernelField w a b x
  have hv : HasOrder w 0 0 1 (max 1 ((1 : ℝ) - 2)) L v := by simpa [v] using hab
  refine ⟨a, b, funext fun x => ?_⟩
  have hvx : v x = 0 := by
    by_cases hx : ‖x‖ ≤ 5
    · have h := hv.core 0 le_rfl x hx
      simpa only [norm_iteratedFDeriv_zero, norm_le_zero_iff] using h
    · have hx₁ : 1 ≤ ‖x‖ := by linarith
      have h₁ := hv.phase 0 le_rfl x hx₁
      have h₂ := hv.amplitude 0 le_rfl x hx₁
      have he : psi w v x = 0 := Complex.ext (by simpa using h₁) (by simpa using h₂)
      exact (div_eq_zero_iff.mp he).resolve_right (mul_ne_zero Complex.I_ne_zero
        (hw.toGL.vortex_ne_zero (norm_pos_iff.mp (zero_lt_one.trans_le hx₁))))
  exact sub_eq_zero.mp hvx

theorem HasLowGrowth.add {w : ℝ → ℝ} {u v : ℝ² → ℂ}
    (hu : HasLowGrowth w u) (hv : HasLowGrowth w v) : HasLowGrowth w (u + v) := by
  obtain ⟨A, hA⟩ := hu
  obtain ⟨B, hB⟩ := hv
  refine ⟨A + B, fun x hx => ?_⟩
  have he : psi w (u + v) x = psi w u x + psi w v x := by simp [psi, add_div]
  rw [he, Complex.add_re, Complex.add_im, add_mul]
  exact ⟨(abs_add_le ..).trans (add_le_add (hA x hx).1 (hB x hx).1),
    (abs_add_le ..).trans (add_le_add (hA x hx).2 (hB x hx).2)⟩

theorem HasLowGrowth.sub {w : ℝ → ℝ} {u v : ℝ² → ℂ}
    (hu : HasLowGrowth w u) (hv : HasLowGrowth w v) : HasLowGrowth w (u - v) := by
  obtain ⟨A, hA⟩ := hu
  obtain ⟨B, hB⟩ := hv
  refine ⟨A + B, fun x hx => ?_⟩
  have he : psi w (u - v) x = psi w u x - psi w v x := by simp [psi, sub_div]
  rw [he, Complex.sub_re, Complex.sub_im, add_mul]
  exact ⟨(abs_sub ..).trans (add_le_add (hA x hx).1 (hB x hx).1),
    (abs_sub ..).trans (add_le_add (hA x hx).2 (hB x hx).2)⟩

theorem HasLowGrowth.smul {w : ℝ → ℝ} {u : ℝ² → ℂ} (hu : HasLowGrowth w u) (c : ℝ) : HasLowGrowth w (c • u) := by
  obtain ⟨A, hA⟩ := hu
  refine ⟨|c| * A, fun x hx => ?_⟩
  have he : psi w (c • u) x = c • psi w u x := by simp [psi, Complex.real_smul, mul_div_assoc]
  rw [he, Complex.smul_re, Complex.smul_im, smul_eq_mul, smul_eq_mul, abs_mul, abs_mul, mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left (hA x hx).1 (abs_nonneg _), mul_le_mul_of_nonneg_left (hA x hx).2 (abs_nonneg _)⟩

theorem eq_of_normalized_low_solutions {w : ℝ → ℝ} (hw : IsVortexProfile w) {u v : ℝ² → ℂ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (he : ∀ x, linearizedOp w u x = linearizedOp w v x)
    (hu' : HasLowGrowth w u) (hv' : HasLowGrowth w v) (hn : PlanarNormalized w u) (hn' : PlanarNormalized w v) :
    u = v := by
  have hL x : linearizedOp w (u - v) x = 0 := by rw [linearizedOp_sub_of_smooth hu hv, he, sub_self]
  obtain ⟨a, b, hab⟩ := eq_kernelField_of_low_growth hw (hu.sub hv) hL (hu'.sub hv')
  change u - v = kernelField w a b at hab
  have h := hn.sub hw hu.continuous hv.continuous hn'
  rw [hab] at h
  exact sub_eq_zero.mp (hab.trans (kernelField_eq_zero_of_normalized hw h))

end GPFilament
