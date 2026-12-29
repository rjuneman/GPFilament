/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.Coefficients
public import GPFilament.Curve.Kernels
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # Integration of the regularized normal-field remainder -/

@[expose] public section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace Interval Matrix

set_option autoImplicit false

noncomputable section

namespace GPFilament.NormalKernel

variable {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem sign_integrable_neg {H : ℝ} (hH : 0 ≤ H) :
    IntervalIntegrable Real.sign volume (-H) 0 := by
  have hn : -H ≤ (0 : ℝ) := neg_nonpos.mpr hH
  refine (intervalIntegrable_const (c := (-1 : ℝ))).congr_ae ?_
  filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : ℝ)), ae_restrict_mem measurableSet_uIoc] with x hx hmem
  exact (Real.sign_of_neg (lt_of_le_of_ne (uIoc_of_le hn ▸ hmem).2 hx)).symm

private theorem sign_integrable_pos {H : ℝ} (hH : 0 ≤ H) :
    IntervalIntegrable Real.sign volume 0 H := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  exact (Real.sign_of_pos (uIoc_of_le hH ▸ hx).1).symm

theorem sign_intervalIntegrable {H : ℝ} (hH : 0 ≤ H) :
    IntervalIntegrable Real.sign volume (-H) H :=
  (sign_integrable_neg hH).trans (sign_integrable_pos hH)

/-- Integrating a derivative with the sign weight retains the jump at zero. -/
theorem signed_derivative_integral {H : ℝ} (hH : 0 ≤ H) {f f' : ℝ → F}
    (hd : ∀ h ∈ Icc (-H) H, HasDerivAt f (f' h) h)
    (hc : ContinuousOn f' (Icc (-H) H)) :
    (∫ h in -H..H, Real.sign h • f' h) = f H + f (-H) - (2 : ℝ) • f 0 := by
  have hn : -H ≤ (0 : ℝ) := neg_nonpos.mpr hH
  have hi (a b : ℝ) (ha : -H ≤ a) (hb : b ≤ H) (hab : a ≤ b) :
      IntervalIntegrable f' volume a b :=
    (hc.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
  have hin := hi (-H) 0 le_rfl hH hn
  have hip := hi 0 H hn le_rfl hH
  have hs₀ := sign_integrable_neg hH
  have hs₁ := sign_integrable_pos hH
  have hleft : (∫ h in -H..0, Real.sign h • f' h) = -(∫ h in -H..0, f' h) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne (0 : ℝ)] with x hx hmem
    have hlt : x < 0 := lt_of_le_of_ne (uIoc_of_le hn ▸ hmem).2 hx
    rw [Real.sign_of_neg hlt, neg_one_smul]
  have hright : (∫ h in 0..H, Real.sign h • f' h) = ∫ h in 0..H, f' h := by
    apply intervalIntegral.integral_congr_ae
    exact .of_forall fun x hx => by
      rw [Real.sign_of_pos (uIoc_of_le hH ▸ hx).1, one_smul]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hs₀.smul_continuousOn ((hc.mono (Icc_subset_Icc le_rfl hH)).mono (by rw [uIcc_of_le hn])))
    (hs₁.smul_continuousOn ((hc.mono (Icc_subset_Icc hn le_rfl)).mono (by rw [uIcc_of_le hH]))),
    hleft, hright]
  have h₀ : (∫ h in -H..0, f' h) = f 0 - f (-H) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun h hh => hd h
      (Icc_subset_Icc le_rfl hH (uIcc_of_le hn ▸ hh))) hin
  have h₁ : (∫ h in 0..H, f' h) = f H - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun h hh => hd h
      (Icc_subset_Icc hn le_rfl (uIcc_of_le hH ▸ hh))) hip
  rw [h₀, h₁, two_smul]
  abel

/-- The order-zero replacement for the signed integral of a kernel against the offset derivative. -/
theorem signed_kernel_integration_by_parts {H : ℝ} (hH : 0 ≤ H)
    {A A' : ℝ → V →L[ℝ] F} {v v' : ℝ → V}
    (hA : ∀ r ∈ Icc (-H) H, HasDerivAt A (A' r) r)
    (hv : ∀ r ∈ Icc (-H) H, HasDerivAt v (v' r) r)
    (hAc : ContinuousOn A' (Icc (-H) H)) (hvc : ContinuousOn v' (Icc (-H) H)) :
    (∫ r in -H..H, Real.sign r • A r (v' r)) =
      A H (v H) + A (-H) (v (-H)) - (2 : ℝ) • A 0 (v 0) -
        ∫ r in -H..H, Real.sign r • A' r (v r) := by
  have hcA : ContinuousOn A (Icc (-H) H) :=
    fun r hr => (hA r hr).continuousAt.continuousWithinAt
  have hcv : ContinuousOn v (Icc (-H) H) :=
    fun r hr => (hv r hr).continuousAt.continuousWithinAt
  have hD (r : ℝ) (hr : r ∈ Icc (-H) H) :
      HasDerivAt (fun t => A t (v t)) (A r (v' r) + A' r (v r)) r := by
    simpa [add_comm] using (hA r hr).clm_apply (hv r hr)
  have hcD : ContinuousOn (fun t => A t (v' t) + A' t (v t)) (Icc (-H) H) :=
    (hcA.clm_apply hvc).add (hAc.clm_apply hcv)
  have hsign := sign_intervalIntegrable hH
  have hle : -H ≤ H := by linarith
  have he := signed_derivative_integral hH hD hcD
  simp_rw [smul_add] at he
  rw [intervalIntegral.integral_add
    (hsign.smul_continuousOn ((hcA.clm_apply hvc).mono (by rw [uIcc_of_le hle])))
    (hsign.smul_continuousOn ((hAc.clm_apply hcv).mono (by rw [uIcc_of_le hle])))] at he
  exact eq_sub_of_add_eq he

/-- The lift difference quotient is smooth when written as an average. -/
def liftDifference (φ : ℝ → ℝ) (h : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..1, deriv φ (r * h)

theorem liftDifference_smooth {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (liftDifference φ) := by
  have hd := hφ.deriv' (n := ∞)
  exact ContDiff.parametric_intervalIntegral
    (by fun_prop : ContDiff ℝ ∞ (fun p : ℝ × ℝ => deriv φ (p.2 * p.1)))

theorem mul_liftDifference {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (h : ℝ) :
    h * liftDifference φ h = φ h - φ 0 := by
  have hd (r : ℝ) : HasDerivAt (fun t => φ (t * h)) (h * deriv φ (r * h)) r := by
    simpa [Function.comp_def, mul_comm] using
      ((hφ.differentiable (by simp) _).hasDerivAt.comp r ((hasDerivAt_id r).mul_const h))
  rw [liftDifference, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)]
  · simp
  have hc := (hφ.deriv' (n := ∞)).continuous
  exact (by fun_prop : Continuous (fun r => h * deriv φ (r * h))).intervalIntegrable _ _

theorem liftDifference_zero (φ : ℝ → ℝ) : liftDifference φ 0 = deriv φ 0 := by
  simp [liftDifference]

theorem liftDifference_deriv_identity {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (h : ℝ) :
    liftDifference φ h + h * deriv (liftDifference φ) h = deriv φ h := by
  have hh := ((hasDerivAt_id h).mul
    (((liftDifference_smooth hφ).differentiable (by simp) h).hasDerivAt))
  rw [show id * liftDifference φ = fun x => φ x - φ 0 from
    funext (mul_liftDifference hφ)] at hh
  simpa only [one_mul, id_eq, add_comm] using
    hh.unique (((hφ.differentiable (by simp) h).hasDerivAt).sub_const (φ 0))

/-- Periodicity cancels the outer boundary terms of the lift quotient. -/
theorem signed_liftDifference_integral {H : ℝ} (hH : 0 < H) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hper : φ H = φ (-H)) :
    (∫ h in -H..H, Real.sign h * deriv (liftDifference φ) h) = -2 * deriv φ 0 := by
  have hs := liftDifference_smooth hφ
  have h := signed_derivative_integral hH.le
    (f := liftDifference φ) (f' := deriv (liftDifference φ))
    (fun x _ => (hs.differentiable (by simp) x).hasDerivAt)
    (hs.deriv' (n := ∞)).continuous.continuousOn
  have hex : liftDifference φ H = -liftDifference φ (-H) := by
    apply (mul_left_cancel₀ hH.ne')
    rw [mul_liftDifference hφ, hper, mul_neg]
    simpa only [neg_mul] using (mul_liftDifference hφ (-H)).symm
  simpa [liftDifference_zero, hex, smul_eq_mul] using h

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The coefficient of the scalar symmetric difference with the `1 / |h|` weight. -/
def logCoefficient (k u : ℝ²) : ℝ² :=
  (⟪k, u⟫_ℝ / 4) • rotR k - (3 / 8 * ‖k‖ ^ 2 : ℝ) • rotR u

/-- The lift equation converts the potentially singular lift difference into a signed
derivative, the logarithmic term, and a bounded curvature difference. -/
theorem singularPart_eq {h : ℝ} (hh : h ≠ 0) (k u v dk : ℝ²) (η Φ Φ' : ℝ)
    (hlift : Φ + h * Φ' = ⟪k + h • dk, v⟫_ℝ - η) :
    |h|⁻¹ • (((-Φ / 2 - η / 2) + ⟪k, u + v⟫_ℝ / 4) • rotR k -
      (3 / 8 * ‖k‖ ^ 2 : ℝ) • rotR (u - v)) =
    |h|⁻¹ • logCoefficient k (u - v) +
      Real.sign h • ((Φ' - ⟪dk, v⟫_ℝ) / 2) • rotR k := by
  have hs : |h|⁻¹ * h = h.sign := by
    rcases hh.lt_or_gt with hn | hp
    · rw [abs_of_neg hn, Real.sign_of_neg hn]
      field_simp
    · rw [abs_of_pos hp, Real.sign_of_pos hp, inv_mul_cancel₀ hh]
  have he : (-Φ / 2 - η / 2) + ⟪k, u + v⟫_ℝ / 4 =
      ⟪k, u - v⟫_ℝ / 4 + h * ((Φ' - ⟪dk, v⟫_ℝ) / 2) := by
    simp only [inner_add_left, real_inner_smul_left] at hlift
    rw [inner_add_right, inner_sub_right]
    linarith
  rw [he, logCoefficient]
  simp only [smul_sub, add_smul, smul_add, smul_smul, ← mul_assoc, hs]
  abel

/-- Subtracting the flat and quadratic terms of the six coefficients leaves the logarithmic
coefficient and the signed integrand. All offsets are measured in the periodic parameter. -/
theorem sixPolynomial_singularParts {lam h : ℝ} (hlam : 0 < lam) (hh : h ≠ 0)
    (k dk u v vp upp curvatureDifference R₃ : ℝ²) (φ₀ Φ Φ' η : ℝ)
    (hlift : Φ + h * Φ' = lam * ⟪k + h • curvatureDifference, v⟫_ℝ - η) :
    let polynomial := rotR (u - v + h • vp) +
      (lam * h)^2 • ((⟪k, v⟫_ℝ / 4) • rotR k + (3 / 8 * ‖k‖^2) • rotR v +
        (3 / 4 * ⟪k, u⟫_ℝ) • rotR k - (3 / 8 * ‖k‖^2) • rotR u) +
      ((-(lam * h^2 * Φ) - lam * h^2 * η) / 2) • rotR k +
      ((lam * h^2 * φ₀) / 2) • rotR dk
    let counter := (1 / (2 * lam^2)) • rotR upp + (⟪k, u⟫_ℝ / 2) • rotR k +
      (φ₀ / (2 * lam)) • rotR dk
    |h|⁻¹ • (((lam * h)^2)⁻¹ • (polynomial + h^3 • R₃) - counter) =
      (lam⁻¹^2 * (|h|^3)⁻¹) • rotR (u - v + h • vp - (h^2 / 2) • upp) +
      |h|⁻¹ • logCoefficient k (u - v) +
      Real.sign h • (lam⁻¹^2 • R₃ + ((Φ' / lam - ⟪curvatureDifference, v⟫_ℝ) / 2) • rotR k) := by
  have hl : Φ / lam + h * (Φ' / lam) = ⟪k + h • curvatureDifference, v⟫_ℝ - η / lam := by
    rw [← mul_div_assoc, ← add_div, hlift, sub_div, mul_div_cancel_left₀ _ hlam.ne']
  have hsing := singularPart_eq hh k u v curvatureDifference (η / lam) (Φ / lam) (Φ' / lam) hl
  have hex : |h|⁻¹ • logCoefficient k (u - v) +
      h.sign • (lam⁻¹^2 • R₃ + ((Φ' / lam - ⟪curvatureDifference, v⟫_ℝ) / 2) • rotR k) =
      |h|⁻¹ • (((-(Φ / lam) / 2 - η / lam / 2) + ⟪k, u + v⟫_ℝ / 4) • rotR k -
        (3 / 8 * ‖k‖ ^ 2 : ℝ) • rotR (u - v)) + h.sign • lam⁻¹^2 • R₃ := by
    rw [hsing, smul_add]
    abel
  dsimp only
  conv_rhs => rw [add_assoc, hex, inner_add_right]
  simp only [map_add, map_sub, map_smul, smul_add, smul_sub, smul_smul]
  rcases hh.lt_or_gt with hn | hp
  · simp only [abs_of_neg hn, Real.sign_of_neg hn]
    match_scalars <;> field_simp [hlam.ne', hh]
    all_goals ring
  · simp only [abs_of_pos hp, Real.sign_of_pos hp]
    match_scalars <;> field_simp [hlam.ne', hh]
    all_goals ring

/-- Offsets whose full segment from zero lies in the coefficient domain. -/
def segmentDomain (U : Set ℝ) : Set ℝ := {h | ∀ r ∈ Icc (0 : ℝ) 1, r * h ∈ U}

theorem isOpen_segmentDomain {U : Set ℝ} (hU : IsOpen U) : IsOpen (segmentDomain U) := by
  let r : C(Icc (0 : ℝ) 1, ℝ) := ⟨Subtype.val, continuous_subtypeVal⟩
  let A : ℝ →L[ℝ] C(Icc (0 : ℝ) 1, ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight r
  have he : segmentDomain U = A ⁻¹' {v | ∀ x, v x ∈ U} := by
    ext h
    constructor
    · intro hh x
      change h * (x : ℝ) ∈ U
      rw [mul_comm]
      exact hh x x.property
    · intro hh x hx
      have hmem := hh ⟨x, hx⟩
      change h * x ∈ U at hmem
      simpa only [mul_comm h x] using hmem
  rw [he]
  exact (isOpen_forall_mem hU).preimage A.continuous

theorem mem_segmentDomain {U : Set ℝ} {h : ℝ} (hh : uIcc 0 h ⊆ U) : h ∈ segmentDomain U := by
  intro r hr
  rcases le_total 0 h with hp | hn
  · apply hh
    rw [uIcc_of_le hp]
    exact ⟨mul_nonneg hr.1 hp, mul_le_of_le_one_left hp hr.2⟩
  · apply hh
    rw [uIcc_of_ge hn]
    exact ⟨le_of_eq_of_le (one_mul h).symm (mul_le_mul_of_nonpos_right hr.2 hn), mul_nonpos_of_nonneg_of_nonpos hr.1 hn⟩

omit [CompleteSpace F] in
theorem smoothOn_iteratedDeriv {U : Set ℝ} (hU : IsOpen U) {f : ℝ → F}
    (hf : ContDiffOn ℝ ∞ f U) (n : ℕ) : ContDiffOn ℝ ∞ (iteratedDeriv n f) U := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv_of_isOpen hU (by simp)

omit [CompleteSpace F] in
theorem thirdRemainder_smoothOn {U : Set ℝ} (hU : IsOpen U) {f : ℝ → F}
    (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (thirdRemainder f) (segmentDomain U) := by
  have hd := smoothOn_iteratedDeriv hU hf 3
  apply ContDiffOn.parametric_intervalIntegral (isOpen_segmentDomain hU)
  have hmap : MapsTo (fun p : ℝ × ℝ => p.2 * p.1) (segmentDomain U ×ˢ uIcc 0 1) U := by
    intro p hp
    exact hp.1 p.2 (by simpa only [uIcc_of_le zero_le_one] using hp.2)
  exact (by fun_prop : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (1 - p.2)^2 / 2)).contDiffOn.smul
    (hd.comp (by fun_prop) hmap)

theorem thirdRemainder_map {U : Set ℝ} (hU : IsOpen U) {f : ℝ → F} (hf : ContDiffOn ℝ ∞ f U)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] (A : F →L[ℝ] G)
    {h : ℝ} (hh : h ∈ segmentDomain U) : thirdRemainder (fun t => A (f t)) h = A (thirdRemainder f h) := by
  have he (j : ℕ) (x : ℝ) (hx : x ∈ U) : iteratedDeriv j (fun t => A (f t)) x = A (iteratedDeriv j f x) := by
    induction j generalizing x with
    | zero => simp
    | succ j ih =>
      simp only [iteratedDeriv_succ]
      have hloc : iteratedDeriv j (fun t => A (f t)) =ᶠ[𝓝 x] fun t => A (iteratedDeriv j f t) := by
        filter_upwards [hU.mem_nhds hx] with t ht
        exact ih t ht
      have hd := (((smoothOn_iteratedDeriv hU hf j) x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
      rw [hloc.deriv_eq]
      exact (A.hasFDerivAt.comp_hasDerivAt x hd.hasDerivAt).deriv
  have hi : IntervalIntegrable (fun r : ℝ => ((1 - r)^2 / 2) • iteratedDeriv 3 f (r * h)) volume 0 1 := by
    have hc : ContinuousOn (fun r : ℝ => iteratedDeriv 3 f (r * h)) (Icc 0 1) :=
      (smoothOn_iteratedDeriv hU hf 3).continuousOn.comp (by fun_prop) (fun r hr => hh r hr)
    exact ((by fun_prop : Continuous (fun r : ℝ => (1 - r)^2 / 2)).continuousOn.smul hc).intervalIntegrable_of_Icc zero_le_one
  unfold thirdRemainder
  rw [← A.intervalIntegral_comp_comm hi]
  apply intervalIntegral.integral_congr
  intro r hr
  simp only [map_smul]
  rw [he 3 (r * h) (hh r (by simpa only [uIcc_of_le zero_le_one] using hr))]

/-- The first divided difference of a vector-valued function, including at the base point. -/
def offsetDifference (f : ℝ → F) (h : ℝ) : F := ∫ r in (0 : ℝ)..1, deriv f (r * h)

omit [CompleteSpace F] in
theorem offsetDifference_smooth {f : ℝ → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (offsetDifference f) := by
  have hd := hf.deriv' (n := ∞)
  exact ContDiff.parametric_intervalIntegral
    (by fun_prop : ContDiff ℝ ∞ (fun p : ℝ × ℝ => deriv f (p.2 * p.1)))

theorem offsetDifference_mul {f : ℝ → F} (hf : ContDiff ℝ ∞ f) (h : ℝ) :
    h • offsetDifference f h = f h - f 0 := by
  have hd (r : ℝ) : HasDerivAt (fun t => f (t * h)) (h • deriv f (r * h)) r := by
    simpa only [Function.comp_def, id_eq, one_mul] using
      ((hf.differentiable (by simp) _).hasDerivAt.scomp r ((hasDerivAt_id r).mul_const h))
  unfold offsetDifference
  rw [← intervalIntegral.integral_smul, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)]
  · simp
  have hc := (hf.deriv' (n := ∞)).continuous
  exact (by fun_prop : Continuous (fun r => h • deriv f (r * h))).intervalIntegrable _ _

theorem offsetDifference_eq {f : ℝ → F} (hf : ContDiff ℝ ∞ f) {h : ℝ} (hh : h ≠ 0) :
    offsetDifference f h = h⁻¹ • (f h - f 0) := by
  rw [← offsetDifference_mul hf h, smul_smul, inv_mul_cancel₀ hh, one_smul]

/-- Integration of the two derivative terms in the regular part of the kernel. -/
theorem signed_remainder_eq {H : ℝ} (hH : 0 < H)
    {A A' : ℝ → V →L[ℝ] F} {v v' : ℝ → V} {φ : ℝ → ℝ} {g : ℝ → F} (w : F)
    (hA : ∀ h ∈ Icc (-H) H, HasDerivAt A (A' h) h)
    (hv : ∀ h ∈ Icc (-H) H, HasDerivAt v (v' h) h)
    (hAc : ContinuousOn A' (Icc (-H) H)) (hvc : ContinuousOn v' (Icc (-H) H))
    (hφ : ContDiff ℝ ∞ φ) (hper : φ H = φ (-H)) (hg : ContinuousOn g (Icc (-H) H)) :
    (∫ h in -H..H, h.sign • (A h (v' h) + deriv (liftDifference φ) h • w + g h)) =
      A H (v H) + A (-H) (v (-H)) - (2 : ℝ) • A 0 (v 0) - (2 * deriv φ 0) • w +
        ∫ h in -H..H, h.sign • (g h - A' h (v h)) := by
  have hsign := sign_intervalIntegrable hH.le
  have hle : -H ≤ H := by linarith
  have hi {q : ℝ → F} (hq : ContinuousOn q (Icc (-H) H)) :
      IntervalIntegrable (fun h => h.sign • q h) volume (-H) H :=
    hsign.smul_continuousOn (by simpa only [uIcc_of_le hle] using hq)
  have hAc₀ : ContinuousOn A (Icc (-H) H) := fun h hh => (hA h hh).continuousAt.continuousWithinAt
  have h₁ := hi (hAc₀.clm_apply hvc)
  have h₂' := (liftDifference_smooth hφ).deriv' (n := ∞)
  have hw : ContinuousOn (fun _ : ℝ => w) (Icc (-H) H) := continuousOn_const
  have h₂ := hi (h₂'.continuous.continuousOn.smul hw)
  change IntervalIntegrable (fun h => h.sign • deriv (liftDifference φ) h • w) volume (-H) H at h₂
  have h₃ := hi hg
  have h₄ := hi (hAc.clm_apply (fun h hh => (hv h hh).continuousAt.continuousWithinAt))
  have hΦ : (∫ h in -H..H, h.sign • deriv (liftDifference φ) h • w) = -(2 * deriv φ 0) • w := by
    simp_rw [smul_smul]
    rw [intervalIntegral.integral_smul_const, signed_liftDifference_integral hH hφ hper, neg_mul]
  simp_rw [smul_add, smul_sub]
  rw [intervalIntegral.integral_add (h₁.add h₂) h₃, intervalIntegral.integral_add h₁ h₂,
    intervalIntegral.integral_sub h₃ h₄, signed_kernel_integration_by_parts hH.le hA hv hAc hvc, hΦ]
  module

end GPFilament.NormalKernel
