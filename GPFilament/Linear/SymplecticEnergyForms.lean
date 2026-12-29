/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.SymplecticEnergyBounds
public import GPFilament.Linear.LiftStaticLongitudinal
import all GPFilament.Linear.LiftIdentities
import GPFilament.Linear.RegionalAuxiliary
import GPFilament.Linear.LiftTube

/-! # Polarization of the longitudinal and moving forms -/

@[expose] public noncomputable section

open Set Metric Function MeasureTheory
open scoped ContDiff InnerProductSpace Interval

namespace GPFilament.SymplecticEnergy

open LiftStatic Moving Regional
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem lift_linear (B : FilamentData) (t : ℝ) (a b : ℝ → ℝ²) (z : ℝ) :
    B.lift t (a+z • b) = B.lift t a + z • B.lift t b := by
  funext x
  have he : B.normalField t (a+z • b) x = B.normalField t a x + z • B.normalField t b x := by
    unfold FilamentData.normalField
    by_cases h : ∃ p : ℝ × ℝ², p.2 ∈ ball 0 (B.R/4) ∧ B.point t p.1 p.2 = x
    · simp only [dite_eq_left h,FilamentData.normalVector,Pi.add_apply,Pi.smul_apply,PiLp.add_apply,PiLp.smul_apply,
        smul_add,add_smul,smul_smul]
      module
    · simp [dite_eq_right h]
  change fderiv ℝ (B.V · t) x (B.normalField t (a+z • b) x) =
    fderiv ℝ (B.V · t) x (B.normalField t a x)+z • fderiv ℝ (B.V · t) x (B.normalField t b x)
  rw [he,map_add,map_smul]

theorem longPairing_symm (B : FilamentData) (t : ℝ) (h u : ℝ³ → ℂ) :
    B.longPairing t h u = B.longPairing t u h := by
  unfold FilamentData.longPairing
  rw [show (fun x ↦ h x+u x) = fun x ↦ u x+h x from funext fun _ ↦ add_comm _ _]
  ring

theorem longPairing_self {w : ℝ → ℝ} {K : ℝ} {B : FilamentData} {t : ℝ}
    (H : IsStaticBackground w K B t) {m : ℝ} (hm : 0 < m)
    (hV : ∀ x, B.r₁ ≤ B.dist t x → m ≤ ‖B.V x t‖)
    {h : ℝ³ → ℂ} (hh : ContDiff ℝ ∞ h) :
    B.longPairing t h h = B.longForm t h := by
  unfold FilamentData.longPairing
  rw [show (fun x ↦ h x+h x) = (2:ℝ) • h from funext fun x ↦ (two_smul ℝ (h x)).symm,
    Regional.longForm_smul H hm hV hh 2]
  ring

theorem longPairing_linear {w : ℝ → ℝ} {K : ℝ} {B : FilamentData} {t : ℝ}
    (H : IsStaticBackground w K B t) {m : ℝ} (hm : 0 < m)
    (hV : ∀ x, B.r₁ ≤ B.dist t x → m ≤ ‖B.V x t‖)
    {h u v : ℝ³ → ℂ} (hh : ContDiff ℝ ∞ h) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (z : ℝ) :
    B.longPairing t h (u+z • v) = B.longPairing t h u+z*B.longPairing t h v := by
  let W := (univ : Set ℝ) ×ˢ ball (0:ℝ²) (Regional.radius B)
  let A := ball (0:ℝ²) B.R
  have hR : B.R < Regional.radius B := by
    rw [Regional.radius,LiftGeometry.radius_eq]
    linarith [Regional.scales H |>.2.2.2.1]
  have hc (f : ℝ³ → ℂ) (hf : ContDiff ℝ ∞ f) :
      ContinuousOn (longPairingDensity B t h f) W := by
    have H₁ := Regional.longDensity_continuousOn H hm hV (hh.add hf)
    have H₂ := Regional.longDensity_continuousOn H hm hV hh
    have H₃ := Regional.longDensity_continuousOn H hm hV hf
    refine (((H₁.sub H₂).sub H₃).div_const 2).congr ?_
    intro p hp
    have he := longDensity_add H hm hV hh hf p (mem_ball_zero_iff.mp hp.2)
    change longPairingDensity B t h f p =
      (Regional.longDensity B t (fun x ↦ h x+f x) p - Regional.longDensity B t h p -
        Regional.longDensity B t f p)/2
    rw [he]
    ring
  have hpoint (s : ℝ) (y : ℝ²) (hy : y ∈ A) :
      longPairingDensity B t h (u+z • v) (s,y) =
        longPairingDensity B t h u (s,y)+z*longPairingDensity B t h v (s,y) := by
    let x := B.point t s y
    have hd : fderiv ℝ (u+z • v) x = fderiv ℝ u x + z • fderiv ℝ v x :=
      (((hu.differentiable (by simp) x).hasFDerivAt).add
        ((hv.differentiable (by simp) x).hasFDerivAt.const_smul z)).fderiv
    unfold longPairingDensity
    dsimp only
    change Regional.jac B t (s,y) * ((1-B.cut ‖y‖) *
      ⟪fderiv ℝ h x (B.tangent t s),fderiv ℝ (u+z • v) x (B.tangent t s)⟫_ℝ + _) = _
    rw [hd]
    by_cases hr : ‖y‖ ≤ B.r₁
    · simp only [Regional.cut_zero H (norm_nonneg _) hr,zero_mul,sub_zero,add_zero,one_mul,
        FunLike.coe_add,Pi.add_apply,smul_apply,inner_add_right,real_inner_smul_right]
      ring
    · have hdist : B.r₁ ≤ B.dist t x := by
        change B.r₁ ≤ B.dist t (B.point t s y)
        rw [Regional.dist_point H _ ((mem_ball_zero_iff.mp hy).trans hR)]
        exact le_of_not_ge hr
      have hd' := (Regional.quotient_fderiv_add H hm hV hu (hv.const_smul z) hdist).1
      change fderiv ℝ (Regional.ψ B t (u+z • v)) x =
        fderiv ℝ (Regional.ψ B t u) x + fderiv ℝ (Regional.ψ B t (z • v)) x at hd'
      rw [Regional.quotient_fderiv_smul H hm hV hv hdist z] at hd'
      change fderiv ℝ (quotient (B.V · t) (u+z • v)) x =
        fderiv ℝ (quotient (B.V · t) u) x + z • fderiv ℝ (quotient (B.V · t) v) x at hd'
      rw [hd']
      simp only [FunLike.coe_add,Pi.add_apply,smul_apply,
        inner_add_right,real_inner_smul_right]
      ring
  have hrect : Icc 0 B.L ×ˢ closedBall (0:ℝ²) B.R ⊆ W :=
    fun p hp ↦ ⟨mem_univ _,mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hp.2).trans_lt hR)⟩
  have hsub : uIoc 0 B.L ×ˢ A ⊆ Icc 0 B.L ×ˢ closedBall (0:ℝ²) B.R :=
    prod_mono (by rw [uIoc_of_le H.scales.1.le]; exact Ioc_subset_Icc_self) ball_subset_closedBall
  have houter {f : (ℝ × ℝ²) → ℝ} (hf : ContinuousOn f W) :
      IntervalIntegrable (fun s ↦ ∫ y in A, f (s,y)) volume 0 B.L :=
    Regional.intervalIntegrable_nested measurableSet_ball (((hf.mono hrect).integrableOn_compact
      (isCompact_Icc.prod (isCompact_closedBall _ _))).mono_set hsub)
  have hinner (s : ℝ) {f : (ℝ × ℝ²) → ℝ} (hf : ContinuousOn f W) :
      IntegrableOn (fun y ↦ f (s,y)) A := by
    have hmap : MapsTo (Prod.mk s : ℝ² → ℝ × ℝ²) (closedBall 0 B.R) W :=
      fun _ hy ↦ ⟨mem_univ _,mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hy).trans_lt hR)⟩
    exact ((hf.comp (continuous_const.prodMk continuous_id).continuousOn hmap).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hi (s : ℝ) :
      (∫ y in A, longPairingDensity B t h (u+z • v) (s,y)) =
        (∫ y in A, longPairingDensity B t h u (s,y)) +
          z * ∫ y in A, longPairingDensity B t h v (s,y) := by
    rw [setIntegral_congr_fun measurableSet_ball (hpoint s),
      integral_add (hinner s (hc u hu)) ((hinner s (hc v hv)).const_mul z),integral_const_mul]
  rw [longPairing_eq_integral H hm hV hh (u := u+z • v) (hu.add (hv.const_smul z)),
    longPairing_eq_integral H hm hV hh hu,longPairing_eq_integral H hm hV hh hv]
  change (∫ s in (0:ℝ)..B.L, ∫ y in A, longPairingDensity B t h (u+z • v) (s,y)) =
    (∫ s in (0:ℝ)..B.L, ∫ y in A, longPairingDensity B t h u (s,y)) +
      z * ∫ s in (0:ℝ)..B.L, ∫ y in A, longPairingDensity B t h v (s,y)
  simp_rw [hi]
  rw [intervalIntegral.integral_add (houter (hc u hu)) ((houter (hc v hv)).const_mul z),
    intervalIntegral.integral_const_mul]

theorem longPairing_bound {w : ℝ → ℝ} {K : ℝ} {B : FilamentData} {t : ℝ}
    (H : IsStaticBackground w K B t) {m : ℝ} (hm : 0 < m)
    (hV : ∀ x, B.r₁ ≤ B.dist t x → m ≤ ‖B.V x t‖)
    {h u : ℝ³ → ℂ} (hh : ContDiff ℝ ∞ h) (hu : ContDiff ℝ ∞ u) :
    |B.longPairing t h u| ≤ √(B.longForm t h)*√(B.longForm t u) := by
  let A := B.longForm t h
  let D := B.longForm t u
  let P := B.longPairing t h u
  have hA : 0 ≤ A := Regional.longForm_nonneg H _
  have hD : 0 ≤ D := Regional.longForm_nonneg H _
  have hpoly (z : ℝ) : 0 ≤ A+2*z*P+z^2*D := by
    have Hq := Regional.longForm_nonneg H (h+z • u)
    rw [← longPairing_self H hm hV (h := h+z • u) (hh.add (hu.const_smul z)),
      longPairing_linear H hm hV (h := h+z • u) (hh.add (hu.const_smul z)) hh hu,
      longPairing_symm B t _ h,longPairing_symm B t _ u,
      longPairing_linear H hm hV hh hh hu,longPairing_linear H hm hV hu hh hu,
      longPairing_self H hm hV hh,longPairing_self H hm hV hu,longPairing_symm B t u h] at Hq
    change 0 ≤ (A+z*P)+z*(P+z*D) at Hq
    nlinarith only [Hq]
  have hP : P^2 ≤ A*D := by
    rcases hD.eq_or_lt with hD₀ | hDp
    · by_cases hp : P = 0
      · simp [← hD₀,hp]
      · have hb := hpoly (-(A+1)/(2*P))
        have he : 2 * (-(A+1)/(2*P)) * P = -(A+1) := by field_simp [hp]
        rw [← hD₀,he,mul_zero,add_zero] at hb
        linarith only [hb]
    · have hb := mul_le_mul_of_nonneg_right (hpoly (-P/D)) hDp.le
      field_simp [hDp.ne'] at hb
      nlinarith only [hb]
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt hA,Real.sq_sqrt hD]
  exact hP

end GPFilament.SymplecticEnergy

end
