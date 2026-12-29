/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.NormalLift
public import GPFilament.Curve.NormalPolynomial
public import GPFilament.Curve.Remainder
import Mathlib.Analysis.Normed.Operator.CompleteCodomain

/-! # The finite-part normal integrand after extraction of its singular terms -/

@[expose] public section

open Set Function MeasureTheory
open scoped Topology ContDiff InnerProductSpace Interval Matrix

set_option autoImplicit false

noncomputable section

namespace GPFilament.NormalKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {L lam a : ℝ} {Γ e₁ e₂ : ℝ → ℝ³}

/-- The first coefficient bundled as a linear map on the shifted derivative. -/
def coeffALinear (d : Data) : ℝ² →L[ℝ] ℝ² :=
  (-d.offset * inversePower d 3) • d.projectBase.comp ((Field.cross.flip d.chord).comp d.frameShift)

theorem coeffALinear_apply (d : Data) (u : ℝ²) : coeffALinear d u = coeffA d u := rfl

/-- The shifted-normal coefficient as a linear map. -/
def coeffBLinear (d : Data) : ℝ² →L[ℝ] ℝ² :=
  (-inversePower d 3) • d.projectBase.comp ((Field.cross d.tangentShift).comp d.frameShift) +
    (3 * inversePower d 5) • ((innerSL ℝ d.chord).smulRight (crossChord d)).comp d.frameShift

theorem coeffBLinear_apply (d : Data) (u : ℝ²) : coeffBLinear d u = coeffB d u := by
  change _ + (3 * inversePower d 5) • (⟪d.chord, d.frameShift u⟫_ℝ • crossChord d) = _
  rw [coeffB, smul_smul]
  congr 2
  ring

theorem framedData_coeffALinear_smooth (F : IsFramedLoop L lam a Γ e₁ e₂) (s : ℝ) {U : Set ℝ}
    (hQ : ∀ h ∈ U, (framedData lam a s Γ e₁ e₂ h).chord ≠ 0) :
    ContDiffOn ℝ ∞ (fun h => coeffALinear (framedData lam a s Γ e₁ e₂ h)) U := by
  let d := framedData lam a s Γ e₁ e₂
  let p := readComponents (e₁ s) (e₂ s)
  have hg : ContDiffOn ℝ ∞ (fun h => inversePower (d h) 3) U := framedData_inversePower_smooth F.framed a s 3 hQ
  have hE : ContDiff ℝ ∞ (fun h => (d h).frameShift) := parallelFrame_clm_smooth F s
  have hQ' : ContDiff ℝ ∞ (fun h => (d h).chord) := framedData_chord_smooth F.framed a s
  change ContDiffOn ℝ ∞ (fun h => (-(lam * h) * inversePower (d h) 3) •
    ContinuousLinearMap.compL ℝ ℝ² ℝ³ ℝ² p
      (ContinuousLinearMap.compL ℝ ℝ² ℝ³ ℝ³ (Field.cross.flip ((d h).chord)) ((d h).frameShift))) U
  fun_prop

theorem framedData_coeffBLinear_smooth (F : IsFramedLoop L lam a Γ e₁ e₂) (s : ℝ) {U : Set ℝ}
    (hQ : ∀ h ∈ U, (framedData lam a s Γ e₁ e₂ h).chord ≠ 0) :
    ContDiffOn ℝ ∞ (fun h => coeffBLinear (framedData lam a s Γ e₁ e₂ h)) U := by
  let d := framedData lam a s Γ e₁ e₂
  let p := readComponents (e₁ s) (e₂ s)
  have hg₃ : ContDiffOn ℝ ∞ (fun h => inversePower (d h) 3) U := framedData_inversePower_smooth F.framed a s 3 hQ
  have hg₅ : ContDiffOn ℝ ∞ (fun h => inversePower (d h) 5) U := framedData_inversePower_smooth F.framed a s 5 hQ
  have hE : ContDiff ℝ ∞ (fun h => (d h).frameShift) := parallelFrame_clm_smooth F s
  have hT : ContDiff ℝ ∞ (fun h => (d h).tangentShift) := framedData_tangent_smooth F.framed a s
  have hQ' : ContDiff ℝ ∞ (fun h => (d h).chord) := framedData_chord_smooth F.framed a s
  have hZ : ContDiff ℝ ∞ (fun h => crossChord (d h)) := framedData_crossChord_smooth F.framed a s
  let c₁ := ContinuousLinearMap.compL ℝ ℝ² ℝ³ ℝ³
  let c₂ := ContinuousLinearMap.compL ℝ ℝ² ℝ³ ℝ²
  have hl := (c₂ p).contDiff.comp ((c₁.contDiff.comp (Field.cross.contDiff.comp hT)).clm_apply hE)
  have hr := (c₂.contDiff.comp (((StrongDual.smulRightL ℝ ℝ³ ℝ²).contDiff.comp
    ((innerSL ℝ : ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ).contDiff.comp hQ')).clm_apply hZ)).clm_apply hE
  change ContDiffOn ℝ ∞ (fun h =>
    (-inversePower (d h) 3) • c₂ p (c₁ (Field.cross ((d h).tangentShift)) ((d h).frameShift)) +
    (3 * inversePower (d h) 5) • c₂
      ((StrongDual.smulRightL ℝ ℝ³ ℝ²) (innerSL ℝ ((d h).chord)) (crossChord (d h))) ((d h).frameShift)) U
  exact (hg₃.neg.smul hl.contDiffOn).add ((contDiffOn_const.mul hg₅).smul hr.contDiffOn)

/-- The portion of the integrand formed by the six integral Taylor remainders. -/
def combinedTaylorRemainder (d : ℝ → Data) (u v v' : ℝ²) (φ₀ φh η h : ℝ) : ℝ² :=
  thirdRemainder (fun r => coeffA (d r) v') h + thirdRemainder (fun r => coeffB (d r) v) h +
    thirdRemainder (fun r => coeffC (d r) u) h + φh • thirdRemainder (fun r => coeffD (d r)) h +
    φ₀ • thirdRemainder (fun r => coeffE (d r)) h + η • thirdRemainder (fun r => coeffF (d r)) h

private theorem parallelLift_hasDerivAt {L : ℝ} [Fact (0 < L)] {lam a : ℝ}
    (F : IsFramedLoop L lam a Γ e₁ e₂) {y : ℝ → ℝ²} (hy : IsSmoothPeriodic L y) (s h : ℝ) :
    let Y := frameField e₁ e₂ y
    let φ := liftComponent L lam Γ Y
    let v := parallelComponents a s y
    let kh := parallelCurvature lam a s Γ e₁ e₂ h
    let η := circleMean L (fun t => ⟪deriv (deriv Γ) t, Y t⟫_ℝ / lam)
    HasDerivAt (fun r => φ (s + r)) (lam * ⟪kh, v h⟫_ℝ - η) h := by
  dsimp only
  have hl : HasDerivAt (fun r => s + r) 1 h := (hasDerivAt_id h).const_add s
  have hd := (liftComponent_hasDerivAt F hy (s + h)).comp h hl
  simpa only [Function.comp_def, mul_one, parallelCurvature, parallelComponents, rotate_inner] using hd

theorem normalIntegrand_eq {L : ℝ} [Fact (0 < L)] {lam a : ℝ}
    (F : IsFramedLoop L lam a Γ e₁ e₂) {y : ℝ → ℝ²} (hy : IsSmoothPeriodic L y) (s h : ℝ)
    (hh : h ≠ 0) (hne : ∀ r ∈ uIcc 0 h, dividedDiff Γ s r ≠ 0) :
    let Y := frameField e₁ e₂ y
    let X := constantSpeedLift L lam Γ Y
    let d := framedData lam a s Γ e₁ e₂
    let k := normalCurvature lam Γ e₁ e₂ s
    let v := parallelComponents a s y
    let η := circleMean L (fun t => ⟪deriv (deriv Γ) t, Y t⟫_ℝ / lam)
    let φ := liftComponent L lam Γ Y
    let Φ := liftDifference (fun r => φ (s + r))
    let kh := parallelCurvature lam a s Γ e₁ e₂ h
    let R₃ := combinedTaylorRemainder d (y s) (v h) (lam⁻¹ • deriv v h) (φ s) (φ (s + h)) (η / lam) h
    |h|⁻¹ • (d 0).projectBase (fieldVariation Γ X s h - fieldVariation Γ X s 0) =
      (lam⁻¹^2 * (|h|^3)⁻¹) • rotR (y s - v h + h • deriv v h - (h^2 / 2) • iteratedDeriv 2 v 0) +
      |h|⁻¹ • logCoefficient k (y s - v h) +
      h.sign • (lam⁻¹^2 • R₃ + ((deriv Φ h / lam - ⟪h⁻¹ • (kh - k), v h⟫_ℝ) / 2) • rotR k) := by
  dsimp only
  let Y := frameField e₁ e₂ y
  let X := constantSpeedLift L lam Γ Y
  let d := framedData lam a s Γ e₁ e₂
  let k := normalCurvature lam Γ e₁ e₂ s
  let dk := deriv (parallelCurvature lam a s Γ e₁ e₂) 0
  let v := parallelComponents a s y
  let η := circleMean L (fun t => ⟪deriv (deriv Γ) t, Y t⟫_ℝ / lam)
  let φ := liftComponent L lam Γ Y
  let Φ := liftDifference (fun r => φ (s + r))
  let kh := parallelCurvature lam a s Γ e₁ e₂ h
  let R₃ := combinedTaylorRemainder d (y s) (v h) (lam⁻¹ • deriv v h) (φ s) (φ (s + h)) (η / lam) h
  have hφ : ContDiff ℝ ∞ (fun r => φ (s + r)) :=
    (liftComponent_smooth_periodic F hy).smooth.comp (by fun_prop)
  have hl : Φ h + h * deriv Φ h = lam * ⟪k + h • (h⁻¹ • (kh - k)), v h⟫_ℝ - η := by
    have h₁ := liftDifference_deriv_identity hφ h
    have h₂ := (parallelLift_hasDerivAt F hy s h).deriv
    change Φ h + h * deriv Φ h = _ at h₁
    rw [h₂] at h₁
    rwa [smul_smul, mul_inv_cancel₀ hh, one_smul, add_sub_cancel]
  let U := {r | (d r).chord ≠ 0}
  have ho : IsOpen U := (framedData_chord_smooth F.framed a s).continuous.isOpen_preimage _ isOpen_ne
  have hsub : uIcc 0 h ⊆ U := fun r hr => smul_ne_zero (inv_ne_zero F.framed.pos.ne') (hne r hr)
  have hA := framedData_coeffA_taylor F s h (lam⁻¹ • deriv v h) ho hsub (fun _ hr => hr)
  obtain ⟨hB, _, hD, hE⟩ := framedData_middleCoeffs_taylor F s (v h) h ho hsub (fun _ hr => hr)
  obtain ⟨_, hC, _, _⟩ := framedData_middleCoeffs_taylor F s (y s) h ho hsub (fun _ hr => hr)
  have hF := framedData_coeffF_taylor F s h ho hsub (fun _ hr => hr)
  have hnum := fieldVariation_eq_six F hy s h
  change (lam * h)^2 • (d 0).projectBase (fieldVariation Γ X s h) = _ at hnum
  rw [hA, hB, hC, hD, hE, hF] at hnum
  have hpoly : (lam * h)^2 • (d 0).projectBase (fieldVariation Γ X s h) =
      rotR (y s - v h + h • deriv v h) +
        (lam * h)^2 • ((⟪k, v h⟫_ℝ / 4) • rotR k + (3 / 8 * ‖k‖^2) • rotR (v h) +
          (3 / 4 * ⟪k, y s⟫_ℝ) • rotR k - (3 / 8 * ‖k‖^2) • rotR (y s)) +
        ((-(lam * h^2 * Φ h) - lam * h^2 * η) / 2) • rotR k +
        ((lam * h^2 * φ s) / 2) • rotR dk + h^3 • R₃ := by
    have hΦ : φ (s + h) = φ s + h * Φ h := by
      have he := mul_liftDifference hφ h
      change h * Φ h = φ (s + h) - φ (s + 0) at he
      rw [add_zero] at he
      linarith
    rw [hnum]
    simp only [φ, Y] at hΦ
    simp only [R₃, combinedTaylorRemainder, k, dk, d, η, φ, Y, map_add, map_sub, map_smul,
      smul_add, smul_sub, smul_smul]
    rw [hΦ]
    match_scalars <;> field_simp [F.framed.pos.ne']
    ring
  have hp := congrArg (fun w : ℝ² => ((lam * h)^2)⁻¹ • w) hpoly
  rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ (mul_ne_zero F.framed.pos.ne' hh)), one_smul] at hp
  have hz := fieldVariation_lift_zero F hy s
  dsimp only at hz
  rw [← parallelCurvature_deriv_zero F s, ← parallelComponents_iteratedDeriv_two a s hy.smooth] at hz
  change (d 0).projectBase (fieldVariation Γ X s 0) = _ at hz
  change |h|⁻¹ • (d 0).projectBase (fieldVariation Γ X s h - fieldVariation Γ X s 0) = _
  rw [map_sub, hp, hz]
  exact sixPolynomial_singularParts F.framed.pos hh k dk (y s) (v h) (deriv v h) (iteratedDeriv 2 v 0)
    (h⁻¹ • (kh - k)) R₃ (φ s) (Φ h) (deriv Φ h) η hl

set_option maxHeartbeats 800000 in
/-- After integration by parts the signed remainder only evaluates the distinguished field,
the lift, and its mean. -/
theorem normalRemainder_integral_eq {L : ℝ} [Fact (0 < L)] {lam a : ℝ}
    (F : IsFramedLoop L lam a Γ e₁ e₂) {y : ℝ → ℝ²} (hy : IsSmoothPeriodic L y) (s : ℝ)
    (hne : ∀ h ∈ Icc (-(L / 2)) (L / 2), dividedDiff Γ s h ≠ 0) :
    let H := L / 2
    let Y := frameField e₁ e₂ y
    let d := framedData lam a s Γ e₁ e₂
    let k := normalCurvature lam Γ e₁ e₂ s
    let v := parallelComponents a s y
    let η := circleMean L (fun t => ⟪deriv (deriv Γ) t, Y t⟫_ℝ / lam)
    let φ := fun h => liftComponent L lam Γ Y (s + h)
    let Φ := liftDifference φ
    let A := lam⁻¹^3 • thirdRemainder (fun r => coeffALinear (d r))
    let b := thirdRemainder (fun r => coeffBLinear (d r))
    let c := thirdRemainder (fun r => coeffC (d r) (y s))
    let d₃ := thirdRemainder (fun r => coeffD (d r))
    let e := thirdRemainder (fun r => coeffE (d r))
    let f := thirdRemainder (fun r => coeffF (d r))
    let dk := offsetDifference (parallelCurvature lam a s Γ e₁ e₂)
    let g (h : ℝ) := lam⁻¹^2 • (b h (v h) + c h + φ h • d₃ h + φ 0 • e h + (η / lam) • f h) -
      (⟪dk h, v h⟫_ℝ / 2) • rotR k
    (∫ h in -H..H, h.sign • (lam⁻¹^2 • combinedTaylorRemainder d (y s) (v h)
          (lam⁻¹ • deriv v h) (φ 0) (φ h) (η / lam) h +
        ((deriv Φ h / lam - ⟪dk h, v h⟫_ℝ) / 2) • rotR k)) =
      A H (v H) + A (-H) (v (-H)) - (2 : ℝ) • A 0 (v 0) - (deriv φ 0 / lam) • rotR k +
        ∫ h in -H..H, h.sign • (g h - deriv A h (v h)) := by
  dsimp only
  let H := L / 2
  let Y := frameField e₁ e₂ y
  let d := framedData lam a s Γ e₁ e₂
  let k := normalCurvature lam Γ e₁ e₂ s
  let v := parallelComponents a s y
  let η := circleMean L (fun t => ⟪deriv (deriv Γ) t, Y t⟫_ℝ / lam)
  let φ := fun h => liftComponent L lam Γ Y (s + h)
  let Φ := liftDifference φ
  let A := lam⁻¹^3 • thirdRemainder (fun r => coeffALinear (d r))
  let b := thirdRemainder (fun r => coeffBLinear (d r))
  let c := thirdRemainder (fun r => coeffC (d r) (y s))
  let d₃ := thirdRemainder (fun r => coeffD (d r))
  let e := thirdRemainder (fun r => coeffE (d r))
  let f := thirdRemainder (fun r => coeffF (d r))
  let dk := offsetDifference (parallelCurvature lam a s Γ e₁ e₂)
  let g (h : ℝ) := lam⁻¹^2 • (b h (v h) + c h + φ h • d₃ h + φ 0 • e h + (η / lam) • f h) -
    (⟪dk h, v h⟫_ℝ / 2) • rotR k
  let U := {r | (d r).chord ≠ 0}
  let V := segmentDomain U
  let I := Icc (-H) H
  have hL : 0 < L := Fact.out
  have hH : 0 < H := by unfold H; positivity
  have ho : IsOpen U := (framedData_chord_smooth F.framed a s).continuous.isOpen_preimage _ isOpen_ne
  have hV : IsOpen V := isOpen_segmentDomain ho
  have hsub : I ⊆ V := by
    intro r hr
    apply mem_segmentDomain
    intro t ht
    have ht' : t ∈ I := (uIcc_subset_Icc (by exact ⟨neg_nonpos.mpr hH.le, hH.le⟩) hr) ht
    exact smul_ne_zero (inv_ne_zero F.framed.pos.ne') (hne t ht')
  have hA₀ := framedData_coeffALinear_smooth F s (fun h (hh : h ∈ U) => hh)
  have hb₀ := framedData_coeffBLinear_smooth F s (fun h (hh : h ∈ U) => hh)
  obtain ⟨_, hc₀, hd₀, he₀⟩ := framedData_middleCoeffs_smooth F s (y s) (fun h (hh : h ∈ U) => hh)
  have hf₀ : ContDiffOn ℝ ∞ (fun h => coeffF (d h)) U := by
    have hg := framedData_inversePower_smooth F.framed a s 3 (fun h (hh : h ∈ U) => hh)
    have hz : ContDiff ℝ ∞ (fun h => crossChord (d h)) := framedData_crossChord_smooth F.framed a s
    change ContDiffOn ℝ ∞ (fun h : ℝ => (lam * h * inversePower (d h) 3) • crossChord (d h)) U
    exact (((contDiff_const.mul contDiff_id).contDiffOn.mul hg).smul hz.contDiffOn)
  have hA : ContDiffOn ℝ ∞ A V := by
    change ContDiffOn ℝ ∞ (fun h => lam⁻¹^3 • thirdRemainder (fun r => coeffALinear (d r)) h) V
    exact (thirdRemainder_smoothOn ho hA₀).const_smul (lam⁻¹^3)
  have hb : ContDiffOn ℝ ∞ b V := thirdRemainder_smoothOn ho hb₀
  have hc : ContDiffOn ℝ ∞ c V := thirdRemainder_smoothOn ho hc₀
  have hd : ContDiffOn ℝ ∞ d₃ V := thirdRemainder_smoothOn ho hd₀
  have he : ContDiffOn ℝ ∞ e V := thirdRemainder_smoothOn ho he₀
  have hf : ContDiffOn ℝ ∞ f V := thirdRemainder_smoothOn ho hf₀
  have hφ : ContDiff ℝ ∞ φ := (liftComponent_smooth_periodic F hy).smooth.comp (by fun_prop)
  have hv : ContDiff ℝ ∞ v := by
    change ContDiff ℝ ∞ (fun h : ℝ => rotate (a * h) (y (s + h)))
    have hy' := hy.smooth
    simp only [rotate_apply]
    fun_prop
  have hdk : ContDiff ℝ ∞ dk := offsetDifference_smooth (parallelCurvature_smooth F s)
  have hinner := (hdk.inner ℝ hv).continuous.continuousOn (s := I)
  have hg : ContinuousOn g I := by
    change ContinuousOn (fun (h : ℝ) => lam⁻¹^2 • (b h (v h) + c h + φ h • d₃ h + φ 0 • e h +
      (η / lam) • f h) - (⟪dk h, v h⟫_ℝ / 2) • rotR k) I
    have hb' := hb.continuousOn.mono hsub
    have hc' := hc.continuousOn.mono hsub
    have hd' := hd.continuousOn.mono hsub
    have he' := he.continuousOn.mono hsub
    have hf' := hf.continuousOn.mono hsub
    have hv' := hv.continuous.continuousOn (s := I)
    have hφ' := hφ.continuous.continuousOn (s := I)
    have hsum := ((((hb'.clm_apply hv').add hc').add (hφ'.smul hd')).add (he'.const_smul (φ 0))).add
      (hf'.const_smul (η / lam))
    exact (hsum.const_smul (lam⁻¹^2)).sub ((hinner.div_const 2).smul (continuousOn_const (c := rotR k)))
  have hperi : φ H = φ (-H) := by
    have hp := (liftComponent_smooth_periodic F hy).periodic (s + -H)
    rw [show s + -H + L = s + H by dsimp [H]; ring] at hp
    exact hp
  have hparts := signed_remainder_eq hH ((1 / (2 * lam)) • rotR k : ℝ²)
    (A := A) (A' := deriv A) (v := v) (v' := deriv v) (φ := φ)
    (fun h hh => ((hA h (hsub hh)).contDiffAt (hV.mem_nhds (hsub hh))).differentiableAt (by simp) |>.hasDerivAt)
    (fun h _ => (hv.differentiable (by simp) h).hasDerivAt)
    ((hA.deriv_of_isOpen hV (by simp : ∞ + 1 ≤ ∞)).continuousOn.mono hsub)
    (hv.continuous_deriv (by simp)).continuousOn hφ hperi hg
  have hLHS : (∫ h in -H..H, h.sign • (lam⁻¹^2 • combinedTaylorRemainder d (y s) (v h)
      (lam⁻¹ • deriv v h) (φ 0) (φ h) (η / lam) h +
        ((deriv Φ h / lam - ⟪dk h, v h⟫_ℝ) / 2) • rotR k)) =
      ∫ h in -H..H, h.sign • (A h (deriv v h) + deriv Φ h • ((1 / (2 * lam)) • rotR k) + g h) := by
    apply intervalIntegral.integral_congr
    intro h hh
    have : CompleteSpace (ℝ² →L[ℝ] ℝ²) := FiniteDimensional.completeSpace ℝ _
    have hi : h ∈ I := by rw [uIcc_of_le (by linarith)] at hh; exact hh
    have ha := thirdRemainder_map ho hA₀ (ContinuousLinearMap.apply ℝ ℝ² (lam⁻¹ • deriv v h)) (hsub hi)
    have hb := thirdRemainder_map ho hb₀ (ContinuousLinearMap.apply ℝ ℝ² (v h)) (hsub hi)
    change thirdRemainder (fun t => coeffA (d t) (lam⁻¹ • deriv v h)) h =
      thirdRemainder (fun t => coeffALinear (d t)) h (lam⁻¹ • deriv v h) at ha
    have hb' : thirdRemainder (fun t => coeffB (d t) (v h)) h = b h (v h) := by
      simpa only [ContinuousLinearMap.apply_apply, coeffBLinear_apply] using hb
    simp only [combinedTaylorRemainder, ha, hb', A, g, c, d₃, e, f, Pi.smul_apply, smul_apply, map_smul]
    module
  change _ = A H (v H) + A (-H) (v (-H)) - (2 : ℝ) • A 0 (v 0) - (deriv φ 0 / lam) • rotR k + _
  rw [hLHS, hparts, smul_smul]
  module

end GPFilament.NormalKernel
