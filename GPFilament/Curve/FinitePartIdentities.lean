/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.FieldKernel
public import GPFilament.Analysis.Circle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Order.ToIntervalMod

/-! # The finite-part field and variation integrands -/

@[expose] public section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace Matrix Interval

noncomputable section

namespace GPFilament

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation:74 v:74 " ×ₑ " w:75 => WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp w)

namespace Field

private theorem shift_nonzero {L T : ℝ} (hL : 0 < L) {γ : ℝ → ℝ → ℝ³}
    (h : IsEmbeddedFamily L T γ) {t : ℝ} (ht : t ∈ Icc 0 T) (s : ℝ) {r : ℝ}
    (hr : r ≠ 0) (hrL : |r| ≤ L/2) : γ (s+r) t ≠ γ s t := by
  let a := toIcoMod hL 0 s
  let b := toIcoMod hL 0 (s+r)
  have he (x : ℝ) : γ (toIcoMod hL 0 x) t = γ x t := by
    rw [← self_sub_toIcoDiv_zsmul]
    exact (h.periodic t ht).sub_zsmul_eq _
  intro hEq
  have hab : a = b := h.injOn t ht (toIcoMod_mem_Ico' hL s) (toIcoMod_mem_Ico' hL (s+r))
    ((he s).trans (hEq.symm.trans (he (s+r)).symm))
  obtain ⟨n, hn⟩ := (toIcoMod_eq_toIcoMod hL).mp hab
  have hn' : r = (n : ℝ) * L := by simpa [zsmul_eq_mul] using hn
  have hNZ : n ≠ 0 := by intro e; exact hr (by simpa [e] using hn')
  have hnAbs : (1 : ℝ) ≤ |(n : ℝ)| := by
    have hp : (0 : ℤ) < |n| := abs_pos.mpr hNZ
    have he : (1 : ℤ) ≤ |n| := by omega
    exact_mod_cast he
  rw [hn', abs_mul, abs_of_pos hL] at hrL
  nlinarith [mul_le_mul_of_nonneg_right hnAbs hL.le]

private theorem family_smooth {L T : ℝ} {γ : ℝ → ℝ → ℝ³} (h : IsEmbeddedFamily L T γ)
    {t : ℝ} (ht : t ∈ Icc 0 T) : ContDiff ℝ ∞ (γ · t) := by
  rw [← contDiffOn_univ]
  exact h.smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
    (fun s _ ↦ ⟨mem_univ _, ht⟩)

private theorem diff_ne_zero {L T : ℝ} (hL : 0 < L) {γ : ℝ → ℝ → ℝ³} (h : IsEmbeddedFamily L T γ)
    {t : ℝ} (ht : t ∈ Icc 0 T) (s : ℝ) {r : ℝ} (hr : |r| ≤ L/2) :
    dividedDiff (γ · t) s r ≠ 0 := by
  by_cases hz : r = 0
  · simpa [hz] using h.deriv_ne_zero t ht s
  intro e
  have hh := dividedDiff_eq (family_smooth h ht) s r
  rw [e, smul_zero, eq_comm, sub_eq_zero] at hh
  exact shift_nonzero hL h ht s hz hr hh

private theorem rawCross {c Y : ℝ → ℝ³} (hc : ContDiff ℝ ∞ c) (hY : ContDiff ℝ ∞ Y) (s r : ℝ) :
    cross (deriv c (s+r)) (Y s - Y (s+r)) =
      -r • cross (dividedDiff c s r) (dividedDiff Y s r) -
        r^2 • cross (dividedDiffDeriv c s r) (dividedDiff Y s r) := by
  rw [show Y s - Y (s+r) = -(r • dividedDiff Y s r) by rw [dividedDiff_eq hY]; abel,
      deriv_eq hc s r]
  simp only [map_add, map_smul, add_apply, smul_apply, map_neg]
  module

private theorem raw_norm {c : ℝ → ℝ³} (hc : ContDiff ℝ ∞ c) (s r : ℝ) :
    ‖c s - c (s+r)‖ = |r| * ‖dividedDiff c s r‖ := by
  rw [← norm_neg, neg_sub, ← dividedDiff_eq hc s r, norm_smul, Real.norm_eq_abs]

private theorem raw_numerator {c : ℝ → ℝ³} (hc : ContDiff ℝ ∞ c) (s r : ℝ) (hr : r ≠ 0) :
    (‖c s - c (s+r)‖^3)⁻¹ • cross (deriv c (s+r)) (c s - c (s+r)) =
      |r|⁻¹ • fieldNumerator c s r := by
  rw [raw_norm hc, rawCross hc hc, cross_self, smul_zero, zero_sub, cross_flip (dividedDiffDeriv c s r)]
  unfold fieldNumerator
  rw [← Field.cross_apply]
  simp only [smul_neg, neg_neg, smul_smul, mul_pow, mul_inv]
  rw [← sq_abs]
  congr 1
  have hn : |r| ≠ 0 := abs_ne_zero.mpr hr
  field_simp

end Field

open _root_.GPFilament.Field

private theorem numerator_zero {L T : ℝ} {γ : ℝ → ℝ → ℝ³}
    (h : IsConstantSpeedFamily L T γ) {t : ℝ} (ht : t ∈ Icc 0 T) (s : ℝ) :
    fieldNumerator (γ · t) s 0 = (2 : ℝ)⁻¹ • cross (unitTangent γ s t) (curvature γ s t) := by
  simp only [fieldNumerator, diff_zero, diffDeriv_zero, h.norm_deriv t ht s, unitTangent,
    curvature, ← Field.cross_apply, map_smul, smul_apply, smul_smul]
  congr 1
  simp only [pow_succ (speed γ t) 2, mul_inv]
  ring

private theorem finitePartIntegrand_pointwise {L T : ℝ} {γ : ℝ → ℝ → ℝ³}
    (h : IsConstantSpeedFamily L T γ) {t : ℝ} (ht : t ∈ Icc 0 T) (s : ℝ) {r : ℝ}
    (hr : r ≠ 0) : finitePartIntegrand γ s t r =
      |r|⁻¹ • (fieldNumerator (γ · t) s r - fieldNumerator (γ · t) s 0) := by
  unfold finitePartIntegrand
  simp only [← Field.cross_apply]
  rw [raw_numerator (family_smooth h.embedded ht) s r hr, numerator_zero h ht s]
  simp only [smul_sub, smul_smul, mul_inv, mul_comm |r|⁻¹]

private theorem smooth_quotient_integrable {a : ℝ} (ha : 0 ≤ a) {u : Set ℝ}
    (ho : IsOpen u) (hu : Icc (-a) a ⊆ u) {g : ℝ → ℝ³}
    (hg : ContDiffOn ℝ ∞ g u) (hm : StronglyMeasurable g) :
    IntegrableOn (fun r ↦ |r|⁻¹ • (g r - g 0)) (Ioc (-a) a) := by
  have hg' : ContinuousOn (deriv g) (Icc (-a) a) :=
    (hg.deriv_of_isOpen ho (by simp : (0 : ℕ∞ω) + 1 ≤ ∞)).continuousOn.mono hu
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hg'.norm
  have h0 : (0 : ℝ) ∈ Icc (-a) a := ⟨neg_nonpos.mpr ha, ha⟩
  have hb (x : ℝ) (hx : x ∈ Icc (-a) a) : ‖g x - g 0‖ ≤ M * ‖x‖ := by
    have d (r : ℝ) (hr : r ∈ Icc (-a) a) : HasDerivWithinAt g (deriv g r) (Icc (-a) a) r :=
      ((hg.differentiableOn (by simp) r (hu hr)).differentiableAt
        (ho.mem_nhds (hu hr))).hasDerivAt.hasDerivWithinAt
    simpa using (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le d
      (fun r hr ↦ hM (mem_image_of_mem _ hr)) h0 hx
  have hmeas : AEStronglyMeasurable (fun r ↦ |r|⁻¹ • (g r - g 0))
      (volume.restrict (Ioc (-a) a)) :=
    (continuous_abs.measurable.inv.stronglyMeasurable.smul (hm.sub stronglyMeasurable_const)).aestronglyMeasurable
  apply Integrable.mono' (integrable_const M) hmeas
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae ((volume : Measure ℝ).ae_ne 0)]
    with r hr hne
  rw [norm_smul, Real.norm_of_nonneg (by positivity), ← div_eq_inv_mul]
  exact (div_le_iff₀ (abs_pos.mpr hne)).mpr (by simpa [Real.norm_eq_abs] using hb r ⟨hr.1.le, hr.2⟩)

private theorem numerator_measurable {c : ℝ → ℝ³} (hc : ContDiff ℝ ∞ c) (s : ℝ) :
    StronglyMeasurable (fieldNumerator c s) := by
  have ha : Continuous (dividedDiff c s) :=
    (diff_smooth hc).continuous.comp (continuous_const.prodMk continuous_id)
  have hb : Continuous (dividedDiffDeriv c s) :=
    (diffDeriv_smooth hc).continuous.comp (continuous_const.prodMk continuous_id)
  unfold fieldNumerator
  exact (ha.norm.pow 3).measurable.inv.stronglyMeasurable.smul
    ((cross.continuous.comp ha).clm_apply hb).stronglyMeasurable

private theorem finitePartIntegrand_integrable {L T : ℝ} (hL : 0 < L)
    {γ : ℝ → ℝ → ℝ³} (h : IsConstantSpeedFamily L T γ) {t : ℝ} (ht : t ∈ Icc 0 T) (s : ℝ) :
    IntervalIntegrable (finitePartIntegrand γ s t) volume (-(L / 2)) (L / 2) := by
  let c : ℝ → ℝ³ := (γ · t)
  have hc := family_smooth h.embedded ht
  let p (r : ℝ) : ℝ³ × ℝ³ := (dividedDiff c s r, dividedDiffDeriv c s r)
  have hp : ContDiff ℝ ∞ p := ((diff_smooth hc).prodMk (diffDeriv_smooth hc)).comp
    (contDiff_const.prodMk contDiff_id)
  have hu : Icc (-(L / 2)) (L / 2) ⊆ p ⁻¹' sourceDomain :=
    fun x hx ↦ diff_ne_zero hL h.embedded ht s (abs_le.mpr hx)
  have hg : ContDiffOn ℝ ∞ (fieldNumerator c s) (p ⁻¹' sourceDomain) := by
    change ContDiffOn ℝ ∞ (source ∘ p) (p ⁻¹' sourceDomain)
    exact source_smooth.comp hp.contDiffOn (mapsTo_preimage p sourceDomain)
  have ho : IsOpen (p ⁻¹' sourceDomain) := sourceDomain_open.preimage hp.continuous
  let g := fieldNumerator c s
  change ContDiffOn ℝ ∞ g (p ⁻¹' sourceDomain) at hg
  have hi : IntegrableOn (fun r ↦ |r|⁻¹ • (g r - g 0)) (Ioc (-(L/2)) (L/2)) volume :=
    smooth_quotient_integrable (half_pos hL).le ho hu hg (numerator_measurable hc s)
  have he : (fun r ↦ |r|⁻¹ • (g r - g 0)) =ᵐ[(volume : Measure ℝ).restrict (Ioc (-(L/2)) (L/2))]
      finitePartIntegrand γ s t := by
    filter_upwards [ae_restrict_of_ae ((volume : Measure ℝ).ae_ne 0)] with r hne
    exact (finitePartIntegrand_pointwise h ht s hne).symm
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : -(L / 2) ≤ L / 2)).mpr (hi.congr he)

/-- The finite-part integrand in divided differences, with absolute integrability on the half-period. -/
theorem finitePartIntegrand_eq {L T : ℝ} (hL : 0 < L) {γ : ℝ → ℝ → ℝ³} (h : IsConstantSpeedFamily L T γ)
    {t : ℝ} (ht : t ∈ Icc 0 T) (s : ℝ) :
    (∀ r, r ≠ 0 → |r| ≤ L / 2 → finitePartIntegrand γ s t r =
      |r|⁻¹ • (fieldNumerator (γ · t) s r - fieldNumerator (γ · t) s 0)) ∧
      IntervalIntegrable (finitePartIntegrand γ s t) volume (-(L / 2)) (L / 2) :=
  ⟨fun _ hr _ ↦ finitePartIntegrand_pointwise h ht s hr, finitePartIntegrand_integrable hL h ht s⟩

private theorem chord_factor (r q : ℝ) (hr : r ≠ 0) (k : ℕ) :
    ((|r| * q) ^ (k + 1))⁻¹ * |r| ^ k = |r|⁻¹ * (q ^ (k + 1))⁻¹ := by
  rw [mul_pow, mul_inv, pow_succ |r| k, mul_inv]
  calc
    _ = ((|r| ^ k)⁻¹ * |r| ^ k) * (|r|⁻¹ * (q ^ (k + 1))⁻¹) := by ring
    _ = _ := by rw [inv_mul_cancel₀ (pow_ne_zero _ (abs_ne_zero.mpr hr)), one_mul]

private theorem variation_shifted {c X : ℝ → ℝ³} (hc : ContDiff ℝ ∞ c) (hX : ContDiff ℝ ∞ X)
    (s : ℝ) {h : ℝ} (hn : h ≠ 0) :
    let R := c s - c (s + h)
    let δX := X s - X (s + h)
    (‖R‖ ^ 3)⁻¹ • cross (deriv X (s + h)) R + (‖R‖ ^ 3)⁻¹ • cross (deriv c (s + h)) δX
      - (3 * ⟪R, δX⟫_ℝ * (‖R‖ ^ 5)⁻¹) • cross (deriv c (s + h)) R =
      |h|⁻¹ • fieldVariation c X s h := by
  dsimp only
  have ec : c s - c (s+h) = -(h • dividedDiff c s h) := by rw [dividedDiff_eq hc]; abel
  have eX : X s - X (s+h) = -(h • dividedDiff X s h) := by rw [dividedDiff_eq hX]; abel
  have hi : ⟪c s - c (s+h), X s - X (s+h)⟫_ℝ =
      h^2 * ⟪dividedDiff c s h, dividedDiff X s h⟫_ℝ := by
    rw [ec, eX]
    simp [real_inner_smul_left, real_inner_smul_right, pow_two, mul_assoc]
  have hcx : cross (deriv c (s+h)) (c s - c (s+h)) =
      h^2 • cross (dividedDiff c s h) (dividedDiffDeriv c s h) := by
    rw [rawCross hc hc, cross_self, smul_zero, zero_sub,
      cross_flip (dividedDiffDeriv c s h)]
    simp
  have hsum : cross (deriv X (s+h)) (c s - c (s+h)) +
      cross (deriv c (s+h)) (X s - X (s+h)) =
      h^2 • (cross (dividedDiff X s h) (dividedDiffDeriv c s h) +
        cross (dividedDiff c s h) (dividedDiffDeriv X s h)) := by
    rw [rawCross hX hc, rawCross hc hX,
      cross_flip (dividedDiff X s h) (dividedDiff c s h),
      cross_flip (dividedDiffDeriv X s h), cross_flip (dividedDiffDeriv c s h)]
    module
  rw [← smul_add, hsum, hi, hcx, raw_norm hc]
  simp only [fieldVariation, ← Field.cross_apply, smul_sub, smul_smul]
  rw [← sq_abs h]
  rw [chord_factor h _ hn 2]
  congr 1
  congr 1
  calc
    _ = (((|h| * ‖dividedDiff c s h‖)^5)⁻¹ * |h|^4) *
        (3 * ⟪dividedDiff c s h, dividedDiff X s h⟫_ℝ) := by ring
    _ = _ := by rw [chord_factor h _ hn 4]; ring

private theorem variation_zero {lam μ : ℝ} (hlam : 0 < lam) (c X : ℝ → ℝ³) (s : ℝ)
    (hs : ‖deriv c s‖ = lam) (hμ : ⟪lam⁻¹ • deriv c s, deriv X s⟫_ℝ = μ) :
    let τ := lam⁻¹ • deriv c s
    let K := (lam ^ 2)⁻¹ • deriv (deriv c) s
    let τ' := lam⁻¹ • (deriv X s - μ • τ)
    let K' := (lam ^ 2)⁻¹ • deriv (deriv X) s - (2 * μ / lam) • K
    fieldVariation c X s 0 = (2 : ℝ)⁻¹ • (cross τ' K + cross τ K') := by
  dsimp only
  have hμ' : ⟪deriv c s, deriv X s⟫_ℝ = lam * μ := by
    rw [real_inner_smul_left, inv_mul_eq_div] at hμ
    rw [(div_eq_iff hlam.ne').mp hμ, mul_comm]
  simp only [fieldVariation, ← Field.cross_apply, diff_zero, diffDeriv_zero, hs, hμ',
    map_sub, map_smul, sub_apply, smul_apply, smul_add, smul_sub, smul_smul]
  have hcancel : lam * lam⁻¹ ^ 5 = lam⁻¹ ^ 4 := by
    calc
      _ = (lam * lam⁻¹) * lam⁻¹ ^ 4 := by ring
      _ = _ := by rw [mul_inv_cancel₀ hlam.ne', one_mul]
  match_scalars
  · ring
  · ring
  · calc
      _ = (lam * lam⁻¹ ^ 5) * μ * (-3 / 2) := by ring
      _ = _ := by rw [hcancel]; ring

/-- The variation integrand in terms of the chord, velocity and curvature variations. -/
theorem fieldVariation_eq {L lam μ : ℝ} (hlam : 0 < lam) {c X : ℝ → ℝ³}
    (hc : IsSmoothPeriodic L c) (hX : IsSmoothPeriodic L X)
    (hs : ∀ s, ‖deriv c s‖ = lam) (hμ : ∀ s, ⟪lam⁻¹ • deriv c s, deriv X s⟫_ℝ = μ)
    (s : ℝ) {h : ℝ} (hh : c (s + h) ≠ c s) :
    let R := c s - c (s + h)
    let δX := X s - X (s + h)
    let τ := lam⁻¹ • deriv c s
    let K := (lam ^ 2)⁻¹ • deriv (deriv c) s
    let τ' := lam⁻¹ • (deriv X s - μ • τ)
    let K' := (lam ^ 2)⁻¹ • deriv (deriv X) s - (2 * μ / lam) • K
    |h|⁻¹ • (fieldVariation c X s h - fieldVariation c X s 0) =
      (‖R‖ ^ 3)⁻¹ • (deriv X (s + h) ×ₑ R) + (‖R‖ ^ 3)⁻¹ • (deriv c (s + h) ×ₑ δX)
        - (3 * ⟪R, δX⟫_ℝ * (‖R‖ ^ 5)⁻¹) • (deriv c (s + h) ×ₑ R) -
        (2 * |h|)⁻¹ • (τ' ×ₑ K + τ ×ₑ K') := by
  dsimp only
  have hn : h ≠ 0 := by intro e; exact hh (by simp [e])
  simp only [← Field.cross_apply]
  rw [variation_shifted hc.smooth hX.smooth s hn, variation_zero hlam c X s (hs s) (hμ s)]
  simp only [smul_sub, smul_smul, mul_inv, mul_comm |h|⁻¹]

end GPFilament
