/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Basic.Profile
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import GPFilament.Planar.QuadraticGround

/-! # Ground-state decomposition of the planar quadratic form -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ContDiff Topology

set_option autoImplicit false

noncomputable section

namespace GPFilament

open QuadraticGround

/-- The density of the form `B_W` on the block of mode `k`, up to the factor π,
for `z = i e^{iθ} (α(r) cos kθ - i β(r) sin kθ)`. -/
def blockDensity (w : ℝ → ℝ) (k : ℕ) (α β : ℝ → ℝ) (r : ℝ) : ℝ :=
  (deriv α r ^ 2 + deriv β r ^ 2 +
    ((k ^ 2 + 1) * (α r ^ 2 + β r ^ 2) - 4 * k * (α r * β r)) / r ^ 2 -
    (1 - w r ^ 2) * (α r ^ 2 + β r ^ 2) + 2 * w r ^ 2 * β r ^ 2) * r

/-- The sum of squares relative to the translation field `(w/r, w')` of mode one. -/
def blockSquares (w : ℝ → ℝ) (α β : ℝ → ℝ) (r : ℝ) : ℝ :=
  (deriv α r - logDeriv (fun s ↦ w s / s) r * α r) ^ 2 * r +
    (deriv β r - logDeriv (deriv w) r * β r) ^ 2 * r +
    2 * (deriv w r * α r - w r / r * β r) ^ 2 / (w r * deriv w r)

private def higherDensity (k : ℕ) (α β : ℝ → ℝ) (r : ℝ) : ℝ :=
  ((k ^ 2 - 1) * (α r ^ 2 + β r ^ 2) - 4 * (k - 1) * (α r * β r)) / r

/-- The higher-mode correction controls the squared norm with factor `(k - 1)²`. -/
theorem higher_block_pos {k : ℕ} (hk : 1 ≤ k) (a b : ℝ) :
    ((k : ℝ) - 1) ^ 2 * (a ^ 2 + b ^ 2) ≤ (k ^ 2 - 1) * (a ^ 2 + b ^ 2) - 4 * (k - 1) * (a * b) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith [mul_nonneg (sub_nonneg.mpr hk') (sq_nonneg (a - b))]

private def logFlux (a : ℝ → ℝ) (r : ℝ) : ℝ := r * logDeriv a r

private def boundary (a b α β : ℝ → ℝ) (r : ℝ) : ℝ :=
  logFlux a r * α r ^ 2 + logFlux b r * β r ^ 2

private theorem hasDerivAt_logFlux {a : ℝ → ℝ} {r : ℝ} (ha : DifferentiableAt ℝ a r)
    (hda : DifferentiableAt ℝ (deriv a) r) (ha₀ : a r ≠ 0) :
    HasDerivAt (logFlux a)
      ((r * deriv (deriv a) r + deriv a r) / a r - r * logDeriv a r ^ 2) r := by
  refine ((hasDerivAt_id' r).fun_mul (hda.hasDerivAt.fun_div ha.hasDerivAt ha₀)).congr_deriv ?_
  simp only [logDeriv_apply]
  field_simp [ha₀]
  ring

private theorem boundary_smooth {a b α β : ℝ → ℝ} {r : ℝ}
    (ha : ContDiffAt ℝ ∞ a r) (hb : ContDiffAt ℝ ∞ b r) (ha₀ : a r ≠ 0) (hb₀ : b r ≠ 0)
    (hα : ContDiffAt ℝ 1 α r) (hβ : ContDiffAt ℝ 1 β r) :
    ContDiffAt ℝ 1 (boundary a b α β) r := by
  have hflux {g : ℝ → ℝ} (hg : ContDiffAt ℝ ∞ g r) (hg₀ : g r ≠ 0) :
      ContDiffAt ℝ 1 (logFlux g) r :=
    contDiffAt_id.mul ((hg.derivWithin (by simp : (1 : ℕ∞ω) + 1 ≤ ∞)).div (hg.of_le (by simp)) hg₀)
  exact ((hflux ha ha₀).mul (hα.pow 2)).add ((hflux hb hb₀).mul (hβ.pow 2))

private theorem boundary_congr {a b a' b' α β : ℝ → ℝ}
    (ha : EqOn a' a (Ioi 0)) (hb : EqOn b' b (Ioi 0)) {r : ℝ} (hr : 0 < r) :
    boundary a' b' α β r = boundary a b α β r := by
  have ha' := (ha.eventuallyEq_of_mem (Ioi_mem_nhds hr)).deriv_eq
  have hb' := (hb.eventuallyEq_of_mem (Ioi_mem_nhds hr)).deriv_eq
  simp only [boundary, logFlux, logDeriv_apply, ha', hb', ha hr, hb hr]

private theorem density_eq_squares_add {w : ℝ → ℝ} (hw : IsVortexProfile w) (k : ℕ)
    {α β : ℝ → ℝ} (hα : ContDiff ℝ 1 α) (hβ : ContDiff ℝ 1 β) {r : ℝ} (hr : 0 < r) :
    blockDensity w k α β r = blockSquares w α β r + higherDensity k α β r +
      deriv (boundary (radial w) (deriv w) α β) r := by
  let a := radial w
  let b := deriv w
  have ha : ContDiffAt ℝ ∞ a r := (radial_smooth hw).contDiffAt (Ioi_mem_nhds hr)
  have hb : ContDiffAt ℝ ∞ b r := (profileDeriv_smooth hw).contDiffAt (Ioi_mem_nhds hr)
  have ha₀ : a r ≠ 0 := (radial_pos hw hr).ne'
  have hb₀ : b r ≠ 0 := (profileDeriv_pos hw hr).ne'
  have hL₁ := hasDerivAt_logFlux (ha.differentiableAt (by simp))
    ((ha.derivWithin (m := 1) (by simp)).differentiableAt (by simp)) ha₀
  have hL₂ := hasDerivAt_logFlux (hb.differentiableAt (by simp))
    ((hb.derivWithin (m := 1) (by simp)).differentiableAt (by simp)) hb₀
  have hP := ((hL₁.fun_mul ((hα.differentiable (by simp) r).hasDerivAt.pow 2)).fun_add
    (hL₂.fun_mul ((hβ.differentiable (by simp) r).hasDerivAt.pow 2))).deriv
  change deriv (boundary a b α β) r = _ at hP
  obtain ⟨he₁, he₂⟩ := equations hw hr
  change r * deriv (deriv a) r + deriv a r = (2 / r - r * (1 - w r ^ 2)) * a r - 2 / r * b r at he₁
  change r * deriv (deriv b) r + deriv b r =
    (2 / r - r * (1 - w r ^ 2) + 2 * r * w r ^ 2) * b r - 2 / r * a r at he₂
  rw [hP, he₁, he₂]
  have hw_eq : w r = r * a r := by dsimp [a, radial]; field_simp [hr.ne']
  have hc : w r * deriv w r = r * a r * b r := by rw [← hw_eq]
  unfold blockDensity blockSquares higherDensity
  rw [hc]
  change _ = (deriv α r - logDeriv a r * α r) ^ 2 * r +
      (deriv β r - logDeriv b r * β r) ^ 2 * r +
      2 * (b r * α r - a r * β r) ^ 2 / (r * a r * b r) + _ + _
  norm_num only [logFlux, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp [hr.ne', ha₀, hb₀]
  ring

private theorem integrable_sq_div {g : ℝ → ℝ} (hg : Continuous g) {R C : ℝ} (hR : 0 ≤ R)
    (h : ∀ r ∈ Ioc 0 R, |g r| ≤ C * r) :
    IntervalIntegrable (fun r => g r ^ 2 / r) volume 0 R := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
  have hi : IntegrableOn (fun r => C ^ 2 * r) (Ioc 0 R) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp
      ((continuous_const.mul continuous_id).intervalIntegrable 0 R)
  have hcont : ContinuousOn (fun r => g r ^ 2 / r) (Ioc 0 R) :=
    (hg.pow 2).continuousOn.div continuousOn_id (fun _ hr => hr.1.ne')
  refine hi.mono' (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hr.1.le), div_le_iff₀ hr.1]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) (h r hr) 2
  rw [sq_abs] at hsq
  exact hsq.trans_eq (by ring)

private theorem integrable_densities {w : ℝ → ℝ} (hw : IsVortexProfile w) {k : ℕ} (hk : 1 ≤ k) {R : ℝ}
    (hR : 0 ≤ R) {α β : ℝ → ℝ} (hα : ContDiff ℝ 1 α) (hβ : ContDiff ℝ 1 β) {C : ℝ}
    (h1 : ∀ r ∈ Ioc 0 R, |α r - β r| ≤ C * r)
    (h2 : 2 ≤ k → ∀ r ∈ Ioc 0 R, |α r| ≤ C * r) :
    IntervalIntegrable (blockDensity w k α β) volume 0 R ∧
      IntervalIntegrable (higherDensity k α β) volume 0 R := by
  let regular r :=
    (deriv α r ^ 2 + deriv β r ^ 2 - (1 - w r ^ 2) * (α r ^ 2 + β r ^ 2) +
      2 * w r ^ 2 * β r ^ 2) * r
  let diag r := ((k : ℝ) - 1) ^ 2 * ((α r ^ 2 + β r ^ 2) / r)
  let diff r := (α r - β r) ^ 2 / r
  have hreg : IntervalIntegrable regular volume 0 R := by
    have hc : ContinuousOn w (Icc 0 R) := hw.continuousOn.mono Icc_subset_Ici_self
    apply ContinuousOn.intervalIntegrable_of_Icc hR
    have hα' := hα.continuous_deriv_one.continuousOn (s := Icc 0 R)
    have hβ' := hβ.continuous_deriv_one.continuousOn (s := Icc 0 R)
    have hα₀ := hα.continuous.continuousOn (s := Icc 0 R)
    have hβ₀ := hβ.continuous.continuousOn (s := Icc 0 R)
    dsimp [regular]
    fun_prop
  have hdiag : IntervalIntegrable diag volume 0 R := by
    by_cases he : k = 1
    · simp [diag, he]
    · have hk₂ : 2 ≤ k := by omega
      have hβbound r (hr : r ∈ Ioc 0 R) : |β r| ≤ (2 * C) * r := by
        have h := abs_sub (α r) (α r - β r)
        rw [show α r - (α r - β r) = β r by ring] at h
        linarith [h2 hk₂ r hr, h1 r hr]
      refine (((integrable_sq_div hα.continuous hR (h2 hk₂)).add
        (integrable_sq_div hβ.continuous hR hβbound)).const_mul (((k : ℝ) - 1) ^ 2)).congr ?_
      intro r _
      change _ = ((k : ℝ) - 1) ^ 2 * ((α r ^ 2 + β r ^ 2) / r)
      rw [add_div]
  have hdiff : IntervalIntegrable diff volume 0 R :=
    integrable_sq_div (hα.continuous.sub hβ.continuous) hR h1
  refine ⟨((hreg.add hdiag).add (hdiff.const_mul (2 * (k : ℝ)))).congr ?_,
    (hdiag.add (hdiff.const_mul (2 * ((k : ℝ) - 1)))).congr ?_⟩
  · intro r hr
    rw [uIoc_of_le hR] at hr
    have hr₀ : 0 < r := hr.1
    change regular r + diag r + 2 * (k : ℝ) * diff r = _
    unfold regular diag diff blockDensity
    field_simp [hr₀.ne']
    ring
  · intro r _
    change diag r + 2 * ((k : ℝ) - 1) * diff r = _
    unfold diag diff higherDensity
    ring

/-- M5: the block form is a sum of squares, a higher-mode correction and a boundary term. -/
theorem planar_kernel {w : ℝ → ℝ} (hw : IsVortexProfile w) {k : ℕ} (hk : 1 ≤ k) {R : ℝ}
    (hR : 0 < R) {α β : ℝ → ℝ} (hα : ContDiff ℝ 1 α) (hβ : ContDiff ℝ 1 β)
    {C : ℝ} (h1 : ∀ r ∈ Ioc 0 R, |α r - β r| ≤ C * r)
    (h2 : k ≠ 1 → ∀ r ∈ Ioc 0 R, |α r| ≤ C * r) :
    IntervalIntegrable (blockDensity w k α β) volume 0 R ∧
      IntervalIntegrable (blockSquares w α β) volume 0 R ∧
      ∫ r in (0 : ℝ)..R, blockDensity w k α β r = (∫ r in (0 : ℝ)..R, blockSquares w α β r) +
        (∫ r in (0 : ℝ)..R, ((k ^ 2 - 1) * (α r ^ 2 + β r ^ 2) - 4 * (k - 1) * (α r * β r)) / r) +
        R * (logDeriv (fun s ↦ w s / s) R * α R ^ 2 + logDeriv (deriv w) R * β R ^ 2) := by
  obtain ⟨hdensity, hhigher⟩ := integrable_densities hw hk hR.le hα hβ h1 (fun hk₂ => h2 (by omega))
  obtain ⟨a, b, he₁, he₂, hpos⟩ := exists_extensions hw
  let P := boundary a b α β
  have hP r (hr : r ∈ Icc 0 R) : ContDiffAt ℝ 1 P r := by
    obtain ⟨ha, hb, ha₀, hb₀⟩ := hpos r hr.1
    exact boundary_smooth ha hb ha₀.ne' hb₀.ne' hα.contDiffAt hβ.contDiffAt
  have hPi : IntervalIntegrable (deriv P) volume 0 R :=
    ContinuousOn.intervalIntegrable_of_Icc hR.le fun r hr =>
      ((hP r hr).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hEq : EqOn (blockDensity w k α β)
      (fun r => blockSquares w α β r + higherDensity k α β r + deriv P r) (uIoc 0 R) := by
    intro r hr
    rw [uIoc_of_le hR.le] at hr
    have he : P =ᶠ[𝓝 r] boundary (radial w) (deriv w) α β := by
      filter_upwards [Ioi_mem_nhds hr.1] with s hs using boundary_congr he₁ he₂ hs
    change blockDensity w k α β r = blockSquares w α β r + higherDensity k α β r + deriv P r
    rw [he.deriv_eq]
    exact density_eq_squares_add hw k hα hβ hr.1
  have hsquares : IntervalIntegrable (blockSquares w α β) volume 0 R := by
    refine ((hdensity.sub hhigher).sub hPi).congr fun r hr => ?_
    have he := hEq hr
    change blockDensity w k α β r - higherDensity k α β r - deriv P r = blockSquares w α β r
    linarith
  have hFTC : ∫ r in (0 : ℝ)..R, deriv P r = P R - P 0 := by
    refine intervalIntegral.integral_deriv_eq_sub (fun r hr => ?_) hPi
    rw [uIcc_of_le hR.le] at hr
    exact (hP r hr).differentiableAt (by simp)
  have hP₀ : P 0 = 0 := by simp [P, boundary, logFlux]
  refine ⟨hdensity, hsquares, ?_⟩
  change ∫ r in (0 : ℝ)..R, blockDensity w k α β r = _ + (∫ r in (0 : ℝ)..R, higherDensity k α β r) + _
  rw [intervalIntegral.integral_congr_ae_restrict ((ae_restrict_mem measurableSet_uIoc).mono hEq),
    intervalIntegral.integral_add (hsquares.add hhigher) hPi,
    intervalIntegral.integral_add hsquares hhigher, hFTC, hP₀, sub_zero]
  dsimp only [P]
  rw [boundary_congr he₁ he₂ hR]
  unfold boundary logFlux radial
  ring

private theorem hasDerivAt_ratio_zero {a α : ℝ → ℝ} {r : ℝ} (ha : DifferentiableAt ℝ a r)
    (hα : DifferentiableAt ℝ α r) (ha₀ : a r ≠ 0) (h : deriv α r - logDeriv a r * α r = 0) :
    HasDerivAt (fun s => α s / a s) 0 r := by
  refine (hα.hasDerivAt.fun_div ha.hasDerivAt ha₀).congr_deriv ?_
  rw [sub_eq_zero.mp h, logDeriv_apply]
  field_simp [ha₀]
  simp

/-- The squares vanish on an interval only for a multiple of the translation field. -/
theorem blockSquares_eq_zero {w : ℝ → ℝ} (hw : IsVortexProfile w) {R : ℝ} {α β : ℝ → ℝ}
    (hα : ContDiff ℝ 1 α) (hβ : ContDiff ℝ 1 β)
    (h : ∀ r ∈ Ioo 0 R, blockSquares w α β r = 0) :
    ∃ c : ℝ, ∀ r ∈ Ioo 0 R, α r = c * (w r / r) ∧ β r = c * deriv w r := by
  let a := radial w
  let b := deriv w
  have hzero r (hr : r ∈ Ioo 0 R) :
      deriv α r - logDeriv a r * α r = 0 ∧ deriv β r - logDeriv b r * β r = 0 ∧
        b r * α r - a r * β r = 0 := by
    have hw₀ := hw.pos hr.1
    have hb₀ := profileDeriv_pos hw hr.1
    have he := h r hr
    change (deriv α r - logDeriv a r * α r) ^ 2 * r + (deriv β r - logDeriv b r * β r) ^ 2 * r +
      2 * (b r * α r - a r * β r) ^ 2 / (w r * b r) = 0 at he
    have hα₀ : 0 ≤ (deriv α r - logDeriv a r * α r) ^ 2 * r := mul_nonneg (sq_nonneg _) hr.1.le
    have hβ₀ : 0 ≤ (deriv β r - logDeriv b r * β r) ^ 2 * r := mul_nonneg (sq_nonneg _) hr.1.le
    have hx₀ : 0 ≤ 2 * (b r * α r - a r * β r) ^ 2 / (w r * b r) :=
      div_nonneg (by positivity) (mul_nonneg hw₀.le hb₀.le)
    have hαz : (deriv α r - logDeriv a r * α r) ^ 2 * r = 0 := by linarith
    have hβz : (deriv β r - logDeriv b r * β r) ^ 2 * r = 0 := by linarith
    have hxz : 2 * (b r * α r - a r * β r) ^ 2 / (w r * b r) = 0 := by linarith
    refine ⟨sq_eq_zero_iff.mp ((mul_eq_zero.mp hαz).resolve_right hr.1.ne'),
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hβz).resolve_right hr.1.ne'), ?_⟩
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp
      ((div_eq_zero_iff.mp hxz).resolve_right (mul_pos hw₀ hb₀).ne')).resolve_left (by norm_num))
  let ratio s := (α s / a s + β s / b s) / 2
  have hratio r (hr : r ∈ Ioo 0 R) : HasDerivAt ratio 0 r := by
    have ha : DifferentiableAt ℝ a r :=
      ((radial_smooth hw).contDiffAt (Ioi_mem_nhds hr.1)).differentiableAt (by simp)
    have hb : DifferentiableAt ℝ b r :=
      ((profileDeriv_smooth hw).contDiffAt (Ioi_mem_nhds hr.1)).differentiableAt (by simp)
    obtain ⟨hzα, hzβ, _⟩ := hzero r hr
    have hα' := hasDerivAt_ratio_zero ha (hα.differentiable (by simp) r) (radial_pos hw hr.1).ne' hzα
    have hβ' := hasDerivAt_ratio_zero hb (hβ.differentiable (by simp) r) (profileDeriv_pos hw hr.1).ne' hzβ
    convert (hα'.fun_add hβ').div_const 2 using 1
    norm_num
  obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero (convex_Ioo (0 : ℝ) R).isPreconnected
    (fun r hr => (hratio r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hratio r hr).deriv)
  refine ⟨c, fun r hr => ?_⟩
  have ha₀ : a r ≠ 0 := (radial_pos hw hr.1).ne'
  have hb₀ : b r ≠ 0 := (profileDeriv_pos hw hr.1).ne'
  have he : α r / a r = β r / b r := by
    apply (div_eq_div_iff ha₀ hb₀).mpr
    linarith [(hzero r hr).2.2]
  have hmean := hc r hr
  change (α r / a r + β r / b r) / 2 = c at hmean
  have hαc : α r / a r = c := by linarith
  exact ⟨(div_eq_iff ha₀).mp hαc, (div_eq_iff hb₀).mp (he.symm.trans hαc)⟩

end GPFilament
