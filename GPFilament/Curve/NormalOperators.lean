/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.NormalIntegrand
public import GPFilament.Curve.NormalFourier
import all GPFilament.Curve.FinitePartIdentities

/-! # Integration of the flat and logarithmic normal kernels -/

@[expose] public section

open Set Filter Function MeasureTheory
open scoped Topology ContDiff InnerProductSpace Interval Matrix

set_option autoImplicit false

noncomputable section

namespace GPFilament.NormalKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private theorem intervalIntegrable_map {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F) {f : ℝ → E} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) : IntervalIntegrable (fun h => A (f h)) volume a b :=
  ⟨A.integrable_comp hf.1, A.integrable_comp hf.2⟩

private theorem intervalIntegrable_sign_mul_continuousOn {H : ℝ} (hH : 0 ≤ H) {g : ℝ → ℝ²}
    (hg : ContinuousOn g (Icc (-H) H)) : IntervalIntegrable (fun h => h.sign • g h) volume (-H) H :=
  (sign_intervalIntegrable hH).smul_continuousOn (by
    rw [uIcc_of_le (by linarith)]
    exact hg)

private theorem signed_smul_div {h : ℝ} (hh : h ≠ 0) : |h|⁻¹ * h = h.sign := by
  rcases hh.lt_or_gt with hn | hp
  · rw [abs_of_neg hn, Real.sign_of_neg hn]
    field_simp [hh]
  · rw [abs_of_pos hp, Real.sign_of_pos hp, inv_mul_cancel₀ hh]

/-- The first difference kernel is integrable by its smooth divided-difference representation. -/
theorem logKernel_integrable {H : ℝ} (hH : 0 ≤ H) {v : ℝ → ℝ²} (hv : ContDiff ℝ ∞ v) :
    IntervalIntegrable (fun h => |h|⁻¹ • (v 0 - v h)) volume (-H) H := by
  have hi := intervalIntegrable_sign_mul_continuousOn hH (offsetDifference_smooth hv).continuous.neg.continuousOn
  refine hi.congr_ae ?_
  filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : ℝ))] with h hh
  simp only [Pi.neg_apply, smul_neg]
  rw [← signed_smul_div hh, ← smul_smul, offsetDifference_mul hv, ← smul_neg, neg_sub]

/-- The numerator of the flat kernel in offset coordinates. -/
def flatNormalNumerator (v : ℝ → ℝ²) (h : ℝ) : ℝ² :=
  v 0 - v h + h • deriv v h - (h^2 / 2) • iteratedDeriv 2 v 0

theorem flatNormalNumerator_taylor {v : ℝ → ℝ²} (hv : ContDiff ℝ ∞ v) (h : ℝ) :
    flatNormalNumerator v h = h^3 • ((1 / 2 : ℝ) • iteratedDeriv 3 v 0 +
      h • thirdRemainder (deriv v) h - thirdRemainder v h) := by
  have hv₀ := eq_taylor_add_thirdRemainder isOpen_univ hv.contDiffOn h (subset_univ _)
  have hv₁ := eq_taylor_add_thirdRemainder isOpen_univ (hv.deriv' (n := ∞)).contDiffOn h (subset_univ _)
  rw [show deriv (deriv v) = iteratedDeriv 2 v from
      ((iteratedDeriv_succ' (n := 1) (f := v)).trans iteratedDeriv_one).symm,
    ← iteratedDeriv_succ' (n := 2)] at hv₁
  have hv₁' : deriv v h = deriv v 0 + h • iteratedDeriv 2 v 0 +
      (h^2 / 2) • iteratedDeriv 3 v 0 + h^3 • thirdRemainder (deriv v) h := hv₁
  rw [flatNormalNumerator, hv₀, hv₁']
  module

/-- The full flat kernel is integrable with a bounded extension on each half-interval. -/
theorem flatNormalKernel_integrable {H : ℝ} (hH : 0 ≤ H) {v : ℝ → ℝ²} (hv : ContDiff ℝ ∞ v) :
    IntervalIntegrable (fun h => (|h|^3)⁻¹ • flatNormalNumerator v h) volume (-H) H := by
  have h₀ : ContDiff ℝ ∞ (thirdRemainder v) := by
    rw [← contDiffOn_univ]
    simpa only [segmentDomain, mem_univ, implies_true, Set.ofPred_true] using
      thirdRemainder_smoothOn (U := univ) isOpen_univ hv.contDiffOn
  have h₁ : ContDiff ℝ ∞ (thirdRemainder (deriv v)) := by
    rw [← contDiffOn_univ]
    simpa only [segmentDomain, mem_univ, implies_true, Set.ofPred_true] using
      thirdRemainder_smoothOn (U := univ) isOpen_univ (hv.deriv' (n := ∞)).contDiffOn
  have hc : Continuous (fun h : ℝ => (1 / 2 : ℝ) • iteratedDeriv 3 v 0 +
      h • thirdRemainder (deriv v) h - thirdRemainder v h) := by
    have h₀' := h₀.continuous
    have h₁' := h₁.continuous
    fun_prop
  refine (intervalIntegrable_sign_mul_continuousOn hH hc.continuousOn).congr_ae ?_
  filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : ℝ))] with h hh
  rw [flatNormalNumerator_taylor hv, smul_smul, ← inv_pow, ← mul_pow, signed_smul_div hh]
  rcases hh.lt_or_gt with hn | hp
  · rw [Real.sign_of_neg hn]
    norm_num
  · rw [Real.sign_of_pos hp, one_pow]

theorem loopVariation_integrable {L : ℝ} [Fact (0 < L)] {Γ X : ℝ → ℝ³}
    (hΓ : ContDiff ℝ ∞ Γ) (hX : ContDiff ℝ ∞ X) (s : ℝ)
    (hne : ∀ h ∈ Icc (-(L / 2)) (L / 2), dividedDiff Γ s h ≠ 0) :
    IntervalIntegrable (fun h => |h|⁻¹ • (fieldVariation Γ X s h - fieldVariation Γ X s 0))
      volume (-(L / 2)) (L / 2) := by
  have hL : 0 < L := Fact.out
  let U := {h | dividedDiff Γ s h ≠ 0}
  have hg : ContDiff ℝ ∞ (fun h : ℝ => (s, h)) := by fun_prop
  have hq : ContDiff ℝ ∞ (dividedDiff Γ s) := (Field.diff_smooth hΓ).comp hg
  have hq' : ContDiff ℝ ∞ (dividedDiffDeriv Γ s) := (Field.diffDeriv_smooth hΓ).comp hg
  have hx : ContDiff ℝ ∞ (dividedDiff X s) := (Field.diff_smooth hX).comp hg
  have hx' : ContDiff ℝ ∞ (dividedDiffDeriv X s) := (Field.diffDeriv_smooth hX).comp hg
  have hv (j : ℕ) : ContDiffOn ℝ ∞ (fun h => (‖dividedDiff Γ s h‖^j)⁻¹) U :=
    ((hq.contDiffOn.norm ℝ (fun _ hh => hh)).pow j).inv (fun _ hh => pow_ne_zero _ (norm_ne_zero_iff.mpr hh))
  have hs : ContDiffOn ℝ ∞ (fieldVariation Γ X s) U := by
    have hi := (hq.inner ℝ hx).contDiffOn (s := U)
    have h3 := hv 3
    have h5 := hv 5
    unfold fieldVariation
    simp only [← Field.cross_apply]
    fun_prop
  have hm : StronglyMeasurable (fieldVariation Γ X s) := by
    have hi := (hq.inner ℝ hx).continuous.stronglyMeasurable
    have hg (j : ℕ) := (hq.continuous.norm.pow j).measurable.inv.stronglyMeasurable
    have hc₁ := ((Field.cross.continuous.comp hx.continuous).clm_apply hq'.continuous).stronglyMeasurable
    have hc₂ := ((Field.cross.continuous.comp hq.continuous).clm_apply hx'.continuous).stronglyMeasurable
    have hc₃ := ((Field.cross.continuous.comp hq.continuous).clm_apply hq'.continuous).stronglyMeasurable
    exact ((hg 3).smul (hc₁.add hc₂)).sub (((stronglyMeasurable_const.mul hi).mul (hg 5)).smul hc₃)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
  exact smooth_quotient_integrable (by positivity) (hq.continuous.isOpen_preimage _ isOpen_ne) hne hs hm

/-- The `1 / |h|` convolution in the parallel frame. -/
def logNormalOperator (L a : ℝ) (y : ℝ → ℝ²) (s : ℝ) : ℝ² :=
  ∫ h in -(L / 2)..L / 2, |h|⁻¹ • (y s - parallelComponents a s y h)

/-- The flat, second-order convolution in the parallel frame before applying `J`. -/
def flatNormalOperator (L a : ℝ) (y : ℝ → ℝ²) (s : ℝ) : ℝ² :=
  ∫ h in -(L / 2)..L / 2, (|h|^3)⁻¹ • flatNormalNumerator (parallelComponents a s y) h

def logCoefficientCLM (k : ℝ²) : ℝ² →L[ℝ] ℝ² :=
  (1 / 4 : ℝ) • (innerSL ℝ k).smulRight (rotR k) - (3 / 8 * ‖k‖^2 : ℝ) • rotR

theorem logCoefficientCLM_apply (k u : ℝ²) : logCoefficientCLM k u = logCoefficient k u := by
  change (1 / 4 : ℝ) • (⟪k, u⟫_ℝ • rotR k) - (3 / 8 * ‖k‖^2 : ℝ) • rotR u = _
  rw [logCoefficient, smul_smul]
  module

theorem parallelComponents_smooth (a s : ℝ) {y : ℝ → ℝ²} (hy : ContDiff ℝ ∞ y) :
    ContDiff ℝ ∞ (parallelComponents a s y) := by
  unfold parallelComponents
  simp only [rotate_apply]
  fun_prop

/-- The projected loop variation split into its flat, logarithmic and signed terms. -/
theorem loopVariation_projection_split {L : ℝ} [Fact (0 < L)] {lam a : ℝ} {Γ e₁ e₂ : ℝ → ℝ³}
    (F : IsFramedLoop L lam a Γ e₁ e₂) {y : ℝ → ℝ²} (hy : IsSmoothPeriodic L y) (s : ℝ)
    (hne : ∀ h ∈ Icc (-(L / 2)) (L / 2), dividedDiff Γ s h ≠ 0) :
    let H := L / 2
    let Y := frameField e₁ e₂ y
    let X := constantSpeedLift L lam Γ Y
    let d := framedData lam a s Γ e₁ e₂
    let k := normalCurvature lam Γ e₁ e₂ s
    let v := parallelComponents a s y
    let η := circleMean L (fun t => ⟪deriv (deriv Γ) t, Y t⟫_ℝ / lam)
    let φ := fun h => liftComponent L lam Γ Y (s + h)
    let Φ := liftDifference φ
    let dk := offsetDifference (parallelCurvature lam a s Γ e₁ e₂)
    (d 0).projectBase (loopFieldVariation L Γ X s) =
      lam⁻¹^2 • rotR (flatNormalOperator L a y s) + logCoefficient k (logNormalOperator L a y s) +
        ∫ h in -H..H, h.sign • (lam⁻¹^2 • combinedTaylorRemainder d (y s) (v h)
          (lam⁻¹ • deriv v h) (φ 0) (φ h) (η / lam) h +
        ((deriv Φ h / lam - ⟪dk h, v h⟫_ℝ) / 2) • rotR k) := by
  dsimp only
  let H := L / 2
  let Y := frameField e₁ e₂ y
  let X := constantSpeedLift L lam Γ Y
  let d := framedData lam a s Γ e₁ e₂
  let k := normalCurvature lam Γ e₁ e₂ s
  let v := parallelComponents a s y
  let η := circleMean L (fun t => ⟪deriv (deriv Γ) t, Y t⟫_ℝ / lam)
  let φ := fun h => liftComponent L lam Γ Y (s + h)
  let Φ := liftDifference φ
  let dk := offsetDifference (parallelCurvature lam a s Γ e₁ e₂)
  let raw (h : ℝ) := |h|⁻¹ • (fieldVariation Γ X s h - fieldVariation Γ X s 0)
  let A (h : ℝ) := lam⁻¹^2 • rotR ((|h|^3)⁻¹ • flatNormalNumerator v h)
  let B (h : ℝ) := logCoefficientCLM k (|h|⁻¹ • (v 0 - v h))
  let R (h : ℝ) := h.sign • (lam⁻¹^2 • combinedTaylorRemainder d (y s) (v h)
      (lam⁻¹ • deriv v h) (φ 0) (φ h) (η / lam) h + ((deriv Φ h / lam - ⟪dk h, v h⟫_ℝ) / 2) • rotR k)
  have hL : 0 < L := Fact.out
  have hH : 0 < H := by unfold H; positivity
  have hle : -H ≤ H := by linarith
  have hv := parallelComponents_smooth a s hy.smooth
  have hraw : IntervalIntegrable raw volume (-H) H := loopVariation_integrable F.framed.smooth
    (constantSpeedLift_smooth F hy) s hne
  have hIA := flatNormalKernel_integrable hH.le hv
  have hIB := logKernel_integrable hH.le hv
  have hA : IntervalIntegrable A volume (-H) H := (intervalIntegrable_map rotR hIA).smul (lam⁻¹^2)
  have hB : IntervalIntegrable B volume (-H) H := intervalIntegrable_map (logCoefficientCLM k) hIB
  have hrawP := intervalIntegrable_map (d 0).projectBase hraw
  have heq : ∀ᵐ h ∂volume, h ∈ uIoc (-H) H → (d 0).projectBase (raw h) = A h + B h + R h := by
    filter_upwards [volume.ae_ne (0 : ℝ)] with h hh hmem
    have hmem' : h ∈ Icc (-H) H := by simpa only [uIcc_of_le hle] using uIoc_subset_uIcc hmem
    have hsub : uIcc 0 h ⊆ Icc (-H) H := uIcc_subset_Icc ⟨neg_nonpos.mpr hH.le, hH.le⟩ hmem'
    have he := normalIntegrand_eq F hy s h hh (fun r hr => hne r (hsub hr))
    dsimp only at he
    change (d 0).projectBase (|h|⁻¹ • (fieldVariation Γ X s h - fieldVariation Γ X s 0)) = _
    rw [map_smul]
    simp only [A, B, R, v, k, φ, d, dk, Φ, flatNormalNumerator, parallelComponents_zero, logCoefficientCLM_apply,
      map_smul, smul_smul, offsetDifference_eq (parallelCurvature_smooth F s) hh, parallelCurvature_zero, add_zero]
    exact he
  have hR : IntervalIntegrable R volume (-H) H := by
    refine ((hrawP.sub hA).sub hB).congr_ae ?_
    filter_upwards [ae_restrict_iff' measurableSet_uIoc |>.mpr heq] with h hh
    change (d 0).projectBase (raw h) - A h - B h = R h
    rw [hh]
    abel
  change (d 0).projectBase (∫ h in -H..H, raw h) = _
  rw [← (d 0).projectBase.intervalIntegral_comp_comm hraw, intervalIntegral.integral_congr_ae heq,
    intervalIntegral.integral_add (hA.add hB) hR, intervalIntegral.integral_add hA hB]
  change (∫ h in -H..H, A h) + (∫ h in -H..H, B h) + _ = _
  have eA : (∫ h in -H..H, A h) = lam⁻¹^2 • rotR (flatNormalOperator L a y s) := by
    unfold A flatNormalOperator
    rw [intervalIntegral.integral_smul, ← rotR.intervalIntegral_comp_comm hIA]
  have eB : (∫ h in -H..H, B h) = logCoefficient k (logNormalOperator L a y s) := by
    unfold B logNormalOperator
    rw [(logCoefficientCLM k).intervalIntegral_comp_comm hIB, logCoefficientCLM_apply]
    simp only [parallelComponents_zero, H]
  rw [eA, eB]

/-- The two complex circular components of a real normal vector, indexed by `ε = ±1`. -/
def circularComponent (ε : ℝ) : ℝ² →L[ℝ] ℂ :=
  (show ℝ² →ₗ[ℝ] ℂ from
    { toFun := fun u => (u 0 : ℂ) + (ε : ℂ) * Complex.I * (u 1 : ℂ)
      map_add' := fun u v => by simp only [PiLp.add_apply, Complex.ofReal_add]; ring
      map_smul' := fun r u => by simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.real_smul, RingHom.id_apply]; ring
    }).toContinuousLinearMap

theorem circularComponent_apply (ε : ℝ) (u : ℝ²) :
    circularComponent ε u = (u 0 : ℂ) + (ε : ℂ) * Complex.I * (u 1 : ℂ) := rfl

theorem circularComponent_rotR (ε : ℝ) (hε : ε ^ 2 = 1) (u : ℝ²) :
    circularComponent ε (rotR u) = (ε : ℂ) * Complex.I * circularComponent ε u := by
  have hr : (ε : ℂ)^2 = 1 := by exact_mod_cast hε
  rw [circularComponent_apply, circularComponent_apply, rotR_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_neg]
  linear_combination (-((ε : ℂ)^2) * (u 1 : ℂ)) * Complex.I_sq + ((u 1 : ℂ)) * hr

theorem circularComponent_rotate (ε : ℝ) (hε : ε^2 = 1) (θ : ℝ) (u : ℝ²) :
    circularComponent ε (rotate θ u) = Complex.exp (Complex.I * (ε * θ : ℝ)) * circularComponent ε u := by
  have he : ε = 1 ∨ ε = -1 := sq_eq_one_iff.mp hε
  have hc : Real.cos (ε * θ) = Real.cos θ := by rcases he with rfl | rfl <;> simp
  have hs : Real.sin (ε * θ) = ε * Real.sin θ := by rcases he with rfl | rfl <;> simp
  rw [rotate_apply, map_add, map_smul, map_smul, circularComponent_rotR ε hε, mul_comm Complex.I,
    Complex.exp_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos, hc, hs]
  simp only [Complex.ofReal_mul, Complex.real_smul]
  ring

theorem circularComponent_logNormalOperator {L : ℝ} [Fact (0 < L)] (ε : ℝ) (hε : ε^2 = 1)
    (a : ℝ) {y : ℝ → ℝ²} (hy : ContDiff ℝ ∞ y) (s : ℝ) :
    circularComponent ε (logNormalOperator L a y s) = -logOperator L (ε * a) (fun t => circularComponent ε (y t)) s := by
  let H := L / 2
  let v := parallelComponents a s y
  let z (t : ℝ) := circularComponent ε (y t)
  have hL : 0 < L := Fact.out
  have hH : 0 ≤ H := by unfold H; positivity
  have hv := parallelComponents_smooth a s hy
  have hi := logKernel_integrable hH hv
  have he (r : ℝ) : circularComponent ε (v r) = Complex.exp (Complex.I * ((ε * a) * r : ℝ)) * z (s + r) := by
    change circularComponent ε (rotate (a * r) (y (s + r))) = _
    rw [circularComponent_rotate ε hε, mul_assoc ε a r]
  change circularComponent ε (∫ h in -H..H, |h|⁻¹ • (y s - v h)) = _
  rw [← parallelComponents_zero a s y, ← (circularComponent ε).intervalIntegral_comp_comm hi]
  have hC := intervalIntegrable_map (circularComponent ε) hi
  have hmid : 0 ∈ uIcc (-H) H := by rw [uIcc_of_le (by linarith)]; exact ⟨neg_nonpos.mpr hH, hH⟩
  have hminus : IntervalIntegrable (fun h => circularComponent ε (|h|⁻¹ • (v 0 - v h))) volume (-H) 0 :=
    hC.mono_set (uIcc_subset_uIcc left_mem_uIcc hmid)
  have hplus : IntervalIntegrable (fun h => circularComponent ε (|h|⁻¹ • (v 0 - v h))) volume 0 H :=
    hC.mono_set (uIcc_subset_uIcc hmid right_mem_uIcc)
  rw [← intervalIntegral.integral_add_adjacent_intervals hminus hplus]
  rw [show (∫ h in -H..0, circularComponent ε (|h|⁻¹ • (v 0 - v h))) =
      ∫ h in 0..H, circularComponent ε (|h|⁻¹ • (v 0 - v (-h))) by
    simpa only [neg_neg, abs_neg, neg_zero, Function.comp_def] using
      (intervalIntegral.integral_comp_neg (a := 0) (b := H) (f := fun h => circularComponent ε (|h|⁻¹ • (v 0 - v h)))).symm]
  have hi₀ : IntervalIntegrable (fun h => circularComponent ε (|h|⁻¹ • (v 0 - v (-h)))) volume 0 H := by
    simpa only [neg_zero, neg_neg, abs_neg] using ((IntervalIntegrable.iff_comp_neg (by finiteness)).mp hminus).symm
  rw [← intervalIntegral.integral_add hi₀ hplus, logOperator, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro h hh
  rw [uIcc_of_le hH] at hh
  simp only [map_smul, map_sub, he, Complex.real_smul, Complex.ofReal_inv,
    abs_of_nonneg hh.1, Complex.ofReal_neg, Complex.ofReal_mul, mul_neg, ← sub_eq_add_neg, z, v,
    parallelComponents_zero]
  ring_nf

theorem circularComponent_covariantDeriv (ε : ℝ) (hε : ε^2 = 1) (a : ℝ) {y : ℝ → ℝ²}
    (hy : Differentiable ℝ y) (s : ℝ) :
    circularComponent ε (covariantDeriv a y s) = covDeriv (ε * a) (fun t => circularComponent ε (y t)) s := by
  have hd := ((circularComponent ε).hasFDerivAt.comp_hasDerivAt s (hy s).hasDerivAt).deriv
  change deriv (fun t => circularComponent ε (y t)) s = _ at hd
  rw [covariantDeriv, covDeriv, hd, map_add, map_smul, circularComponent_rotR ε hε]
  simp only [Complex.real_smul, Complex.ofReal_mul]
  ring_nf

private theorem circularComponent_flatNumerator (ε : ℝ) (hε : ε^2 = 1) (a : ℝ) {y : ℝ → ℝ²}
    (hy : ContDiff ℝ ∞ y) (s h : ℝ) : circularComponent ε (flatNormalNumerator (parallelComponents a s y) h) =
    flatNumerator (ε * a) (fun t => circularComponent ε (y t)) s h := by
  let c := circularComponent ε
  let z (t : ℝ) := c (y t)
  let v := parallelComponents a s y
  have hy₁ := hy.differentiable (by simp)
  have hy₂ := (covariantDeriv_smooth a hy).differentiable (by simp)
  have hD (t : ℝ) : c (covariantDeriv a y t) = covDeriv (ε * a) z t :=
    circularComponent_covariantDeriv ε hε a hy₁ t
  have hDD : c (covariantDeriv a (covariantDeriv a y) s) = covDeriv (ε * a) (covDeriv (ε * a) z) s := by
    rw [circularComponent_covariantDeriv ε hε a hy₂, show (fun t => c (covariantDeriv a y t)) =
      covDeriv (ε * a) z from funext hD]
  have hr (w : ℝ²) : c (rotate (a * h) w) = Complex.exp (Complex.I * ((ε * a) * h : ℝ)) * c w := by
    rw [circularComponent_rotate ε hε, mul_assoc ε a h]
  change c (flatNormalNumerator v h) = _
  dsimp only [v]
  rw [flatNormalNumerator, map_sub, map_add, map_sub, map_smul, map_smul, parallelComponents_zero,
    (hasDerivAt_parallelComponents a s h hy₁).deriv, parallelComponents_iteratedDeriv_two a s hy, hDD]
  change c (y s) - c (rotate (a * h) (y (s + h))) + h • c (rotate (a * h) (covariantDeriv a y (s + h))) - _ = _
  rw [hr, hr, hD]
  simp only [flatNumerator, z, c, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat,
    Complex.ofReal_mul]
  ring_nf

theorem circularComponent_flatNormalOperator {L : ℝ} [Fact (0 < L)] (ε : ℝ) (hε : ε^2 = 1)
    (a : ℝ) {y : ℝ → ℝ²} (hy : ContDiff ℝ ∞ y) (s : ℝ) :
    circularComponent ε (flatNormalOperator L a y s) = flatOperator L (ε * a) (fun t => circularComponent ε (y t)) s := by
  let H := L / 2
  let v := parallelComponents a s y
  let c := circularComponent ε
  let f (h : ℝ) := c ((|h|^3)⁻¹ • flatNormalNumerator v h)
  have hL : 0 < L := Fact.out
  have hH : 0 ≤ H := by unfold H; positivity
  have hv := parallelComponents_smooth a s hy
  have hint := flatNormalKernel_integrable hH hv
  have hC : IntervalIntegrable f volume (-H) H := intervalIntegrable_map c hint
  have hmid : 0 ∈ uIcc (-H) H := by rw [uIcc_of_le (by linarith)]; exact ⟨neg_nonpos.mpr hH, hH⟩
  have hminus : IntervalIntegrable f volume (-H) 0 := hC.mono_set (uIcc_subset_uIcc left_mem_uIcc hmid)
  have hplus : IntervalIntegrable f volume 0 H := hC.mono_set (uIcc_subset_uIcc hmid right_mem_uIcc)
  change c (∫ h in -H..H, (|h|^3)⁻¹ • flatNormalNumerator v h) = _
  rw [← c.intervalIntegral_comp_comm hint]
  change (∫ h in -H..H, f h) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hminus hplus]
  have hflip : (∫ h in -H..0, f h) = ∫ h in 0..H, f (-h) := by
    simpa only [neg_zero] using (intervalIntegral.integral_comp_neg (a := 0) (b := H) (f := f)).symm
  have hminus' : IntervalIntegrable (fun h => f (-h)) volume 0 H := by
    simpa only [neg_zero, neg_neg] using ((IntervalIntegrable.iff_comp_neg (by finiteness)).mp hminus).symm
  rw [hflip, ← intervalIntegral.integral_add hminus' hplus, flatOperator]
  apply intervalIntegral.integral_congr
  intro h hh
  rw [uIcc_of_le hH] at hh
  simp only [f, c, map_smul, v, circularComponent_flatNumerator ε hε a hy, abs_neg,
    abs_of_nonneg hh.1, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]
  ring

end GPFilament.NormalKernel
