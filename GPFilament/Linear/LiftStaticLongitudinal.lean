/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftData
public import GPFilament.Linear.RegionalLongitudinal
public import GPFilament.Linear.RegionalGeometry
import GPFilament.Linear.LiftTube

/-! # The longitudinal pairing in the normal coordinates -/

@[expose] public noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- L12: the square of the derivative along the filament in the form, polarised. -/
def FilamentData.longPairing (B : FilamentData) (t : ℝ) (h u : ℝ³ → ℂ) : ℝ :=
  (B.longForm t (fun x ↦ h x + u x) - B.longForm t h - B.longForm t u) / 2

namespace LiftStatic

/-- The polarised density in the core and the quotient region. -/
def longPairingDensity (B : FilamentData) (t : ℝ) (h u : ℝ³ → ℂ) (p : ℝ × ℝ²) : ℝ :=
  let x := B.point t p.1 p.2
  let d := B.tangent t p.1
  let q := B.cut ‖p.2‖
  Regional.jac B t p *
    ((1 - q) * ⟪fderiv ℝ h x d, fderiv ℝ u x d⟫_ℝ +
      q * (‖B.V x t‖ ^ 2 * ⟪fderiv ℝ (quotient (B.V · t) h) x d,
        fderiv ℝ (quotient (B.V · t) u) x d⟫_ℝ))

theorem longDensity_add {w K B t} (H : IsStaticBackground w K B t)
    {m : ℝ} (hm : 0 < m) (hV : ∀ x, B.r₁ ≤ B.dist t x → m ≤ ‖B.V x t‖)
    {h u : ℝ³ → ℂ} (hh : ContDiff ℝ ∞ h) (hu : ContDiff ℝ ∞ u)
    (p : ℝ × ℝ²) (hp : ‖p.2‖ < Regional.radius B) :
    Regional.longDensity B t (fun x ↦ h x + u x) p =
      Regional.longDensity B t h p + Regional.longDensity B t u p +
        2 * longPairingDensity B t h u p := by
  let x := B.point t p.1 p.2
  let d := B.tangent t p.1
  have hd : fderiv ℝ (fun x ↦ h x + u x) x d = fderiv ℝ h x d + fderiv ℝ u x d := by
    rw [fderiv_fun_add (hh.differentiable (by simp) x) (hu.differentiable (by simp) x)]
    rfl
  change Regional.longDensity B t (fun x ↦ h x + u x) p = _
  unfold Regional.longDensity longPairingDensity Regional.longGrad Regional.ψ
  dsimp only
  change Regional.jac B t p * ((1 - B.cut ‖p.2‖) *
    ‖fderiv ℝ (fun x ↦ h x + u x) x d‖ ^ 2 + _) = _
  rw [hd,norm_add_sq_real]
  by_cases hr : ‖p.2‖ < B.r₁
  · simp only [Regional.cut_zero H (norm_nonneg _) hr.le,zero_mul,sub_zero,add_zero,one_mul]
    ring
  · have hdist : B.r₁ ≤ B.dist t x := by
      change B.r₁ ≤ B.dist t (B.point t p.1 p.2)
      rw [Regional.dist_point H _ hp]
      exact le_of_not_gt hr
    have hq : quotient (B.V · t) (fun x ↦ h x + u x) =
        fun x ↦ quotient (B.V · t) h x + quotient (B.V · t) u x := by
      funext y
      unfold quotient
      ring
    have hD (f : ℝ³ → ℂ) (hf : ContDiff ℝ ∞ f) :
        DifferentiableAt ℝ (quotient (B.V · t) f) x :=
      (Regional.quotient_contDiffAt H hf hm hV hdist).differentiableAt (by simp)
    rw [hq,fderiv_fun_add (hD h hh) (hD u hu)]
    simp only [Pi.add_apply,FunLike.coe_add,norm_add_sq_real]
    ring

theorem longPairing_eq_integral {w K B t} (H : IsStaticBackground w K B t)
    {m : ℝ} (hm : 0 < m) (hV : ∀ x, B.r₁ ≤ B.dist t x → m ≤ ‖B.V x t‖)
    {h u : ℝ³ → ℂ} (hh : ContDiff ℝ ∞ h) (hu : ContDiff ℝ ∞ u) :
    B.longPairing t h u =
      ∫ s in (0 : ℝ)..B.L, ∫ y in ball 0 B.R, longPairingDensity B t h u (s,y) := by
  let A := ball (0 : ℝ²) B.R
  let D : Set (ℝ × ℝ²) := univ ×ˢ ball (0 : ℝ²) (Regional.radius B)
  let F (f : ℝ³ → ℂ) := Regional.longDensity B t f
  let G := longPairingDensity B t h u
  let k := fun x ↦ h x + u x
  have hR : B.R < Regional.radius B := by
    rw [Regional.radius,LiftGeometry.radius_eq]
    linarith [Regional.scales H |>.2.2.2.1]
  have hDc : Icc 0 B.L ×ˢ closedBall (0 : ℝ²) B.R ⊆ D :=
    fun p hp ↦ ⟨mem_univ _,mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hp.2).trans_lt hR)⟩
  have hsub : uIoc 0 B.L ×ˢ A ⊆ Icc 0 B.L ×ˢ closedBall (0 : ℝ²) B.R :=
    prod_mono (by rw [uIoc_of_le H.scales.1.le]; exact Ioc_subset_Icc_self) ball_subset_closedBall
  have hFc (f : ℝ³ → ℂ) (hf : ContDiff ℝ ∞ f) : ContinuousOn (F f) D :=
    Regional.longDensity_continuousOn H hm hV hf
  have hFk := hFc k (hh.add hu)
  have he : EqOn G (fun p ↦ (F k p - F h p - F u p) / 2) D := by
    intro p hp
    have ht := longDensity_add H hm hV hh hu p (mem_ball_zero_iff.mp hp.2)
    change F k p = F h p + F u p + 2 * G p at ht
    change G p = (F k p - F h p - F u p) / 2
    rw [ht]
    ring
  have hGc : ContinuousOn G D :=
    (((hFk.sub (hFc h hh)).sub (hFc u hu)).div_const 2).congr he
  have hI {f : (ℝ × ℝ²) → ℝ} (hc : ContinuousOn f D) :
      IntegrableOn f (uIoc 0 B.L ×ˢ A) :=
    ((hc.mono hDc).integrableOn_compact
      (isCompact_Icc.prod (isCompact_closedBall _ _))).mono_set hsub
  have hJ {f : (ℝ × ℝ²) → ℝ} (hc : ContinuousOn f D) :
      IntervalIntegrable (fun s ↦ ∫ y in A, f (s,y)) volume 0 B.L :=
    Regional.intervalIntegrable_nested measurableSet_ball (hI hc)
  have hsection (s : ℝ) {f : (ℝ × ℝ²) → ℝ} (hc : ContinuousOn f D) :
      IntegrableOn (fun y ↦ f (s,y)) A := by
    have hDs : MapsTo (Prod.mk s : ℝ² → ℝ × ℝ²) (closedBall 0 B.R) D :=
      fun y hy ↦ ⟨mem_univ _,mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hy).trans_lt hR)⟩
    exact ((hc.comp (continuous_const.prodMk continuous_id).continuousOn hDs).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have he' (s : ℝ) : (∫ y in A, G (s,y)) =
      ((∫ y in A, F k (s,y)) - (∫ y in A, F h (s,y)) - (∫ y in A, F u (s,y))) / 2 := by
    calc
      _ = ∫ y in A, (F k (s,y) - F h (s,y) - F u (s,y)) / 2 :=
        setIntegral_congr_fun measurableSet_ball fun y hy ↦
          he ⟨mem_univ _,mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hy).trans hR)⟩
      _ = _ := by
        have hsub₁ := integral_sub ((hsection s hFk).sub (hsection s (hFc h hh))) (hsection s (hFc u hu))
        simp only [Pi.sub_apply] at hsub₁
        rw [integral_div,hsub₁,integral_sub (hsection s hFk) (hsection s (hFc h hh))]
  unfold FilamentData.longPairing FilamentData.longForm
  simp only [Regional.longFormOn_eq]
  change ((∫ s in (0 : ℝ)..B.L, ∫ y in A, F k (s,y)) -
      (∫ s in (0 : ℝ)..B.L, ∫ y in A, F h (s,y)) -
      (∫ s in (0 : ℝ)..B.L, ∫ y in A, F u (s,y))) / 2 =
        ∫ s in (0 : ℝ)..B.L, ∫ y in A, G (s,y)
  simp_rw [he']
  rw [intervalIntegral.integral_div,intervalIntegral.integral_sub
    ((hJ hFk).sub (hJ (hFc h hh))) (hJ (hFc u hu)),
    intervalIntegral.integral_sub (hJ hFk) (hJ (hFc h hh))]

end LiftStatic

end GPFilament

end
