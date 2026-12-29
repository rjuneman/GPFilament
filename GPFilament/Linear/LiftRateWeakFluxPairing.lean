/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateWeakTest
public import GPFilament.Linear.LiftStaticPairing
import GPFilament.Linear.LiftEnergyRadial
import GPFilament.Linear.LiftStaticPaired
import GPFilament.Linear.ProjectionsSizes
import GPFilament.Linear.RegionalLongitudinal

/-! # The weak axial flux paired with the longitudinal energy of the test -/

@[expose] public noncomputable section

open Set Metric Function MeasureTheory
open scoped ContDiff InnerProductSpace

namespace GPFilament.LiftRate

open LiftStatic LiftSize Moving Projections

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²

/-- The diagonal or mixed pairing of a bounded tangential flux with the derivative of a test. -/
def weakFluxPairing (B : FilamentData) (t m : ℝ) (W : Q → ℂ) (b : ℝ → ℝ) (u : ℝ³ → ℂ) : ℝ :=
  let U := u ∘ uncurry (B.point t)
  let V := (B.V · t) ∘ uncurry (B.point t)
  let T := tangentDirection B t
  B.ε⁻¹ * ∫ s in (0:ℝ)..B.L, ∫ y in ball 0 B.R,
    b s*((1-B.cut ‖y‖)*⟪W (s,y),along T U (s,y)⟫_ℝ+
      B.cut ‖y‖*⟪W (s,y),V (s,y)*along T (weakQuotient B t m u) (s,y)⟫_ℝ)

set_option maxHeartbeats 850000 in
theorem weak_flux_pairing_bound {w K B t} (H : IsStaticBackground w K B t)
    {m : ℝ} (hm : 0 < m) (hV : ∀ p : Q, ‖p.2‖ < Regional.radius B →
      B.cut ‖p.2‖ ≠ 0 → m < ‖B.V (B.point t p.1 p.2) t‖)
    (hVglobal : ∀ x, B.r₁ ≤ B.dist t x → m ≤ ‖B.V x t‖)
    (hd : B.d ≤ 1) (he₄ : B.ε ≤ 1/4) (hlog : 1 ≤ |Real.log B.ε|)
    {u : ℝ³ → ℂ} (hu : ContDiff ℝ ∞ u) {W : Q → ℂ} (hW : Continuous W)
    {b : ℝ → ℝ} (hb : Continuous b) {M : ℝ} (_hM : 0 ≤ M)
    (hB : ∀ s y, y ∈ ball 0 B.R → ‖W (s,y)‖ ≤ M*(max 1 ‖y‖)⁻¹) :
    |weakFluxPairing B t m W b u| ≤ 2*K*B.longForm t u+
      M^2*(6*Real.pi*|Real.log B.ε|)*(B.ε⁻¹*∫ s in (0:ℝ)..B.L, b s^2) := by
  let D := ball (0:ℝ²) B.R
  let V := (B.V · t) ∘ uncurry (B.point t)
  let U := u ∘ uncurry (B.point t)
  let T := tangentDirection B t
  let T₀ := smoothTangentDirection B t
  let Q₀ := weakQuotient B t m u
  let ρ (y : ℝ²) := (max 1 ‖y‖)⁻¹
  let F (p : Q) := b p.1*((1-B.cut ‖p.2‖)*⟪W p,along T U p⟫_ℝ+
    B.cut ‖p.2‖*⟪W p,V p*along T Q₀ p⟫_ℝ)
  let G (p : Q) := M^2*ρ p.2^2*b p.1^2
  let J (p : Q) := Regional.longDensity B t u p
  let A (p : Q) := (2*K*B.ε)*J p+G p
  have hL := H.scales.1.le
  have hε := H.scales.2.2.2.1
  have hk := (H.scales.1.trans_le H.scales.2.1).le
  have hR : 1 ≤ B.R := by linarith [H.scales.2.2.2.2.2.1,H.scales.2.2.2.2.2.2.2.1]
  have hR' : B.R < Regional.radius B := by rw [(Regional.scales H).2.2.2.2.1]; linarith
  have hρ : Continuous ρ := (continuous_const.max continuous_norm).inv₀ (fun _ ↦
    (zero_lt_one.trans_le (le_max_left _ _)).ne')
  have hF (p : Q) (hp : ‖p.2‖ ≤ B.R) : |F p| ≤ A p := by
    have hb' := Regional.cut_mem B ‖p.2‖
    let c := B.cut ‖p.2‖
    let f₀ := along T U p
    let f₁ := V p*along T Q₀ p
    let w := ‖W p‖
    let a := |b p.1| * w
    have hPoint (z : ℂ) : |b p.1*⟪W p,z⟫_ℝ| ≤ a^2+‖z‖^2 := by
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ..) (abs_nonneg _)).trans ?_
      rw [← mul_assoc]
      change a*‖z‖ ≤ a^2+‖z‖^2
      nlinarith only [sq_nonneg (a-‖z‖),sq_nonneg a,sq_nonneg ‖z‖]
    have hw : w ≤ M*ρ p.2 := by
      have hy' : p.2 ∈ closure (ball (0:ℝ²) B.R) := by
        rw [closure_ball _ (zero_lt_one.trans_le hR).ne']
        exact mem_closedBall_zero_iff.mpr hp
      exact ContinuousWithinAt.closure_le hy' ((hW.comp (continuous_const.prodMk continuous_id)).norm.continuousWithinAt)
        (hρ.const_mul M).continuousWithinAt (fun z hz ↦ hB p.1 z hz)
    have ha : a^2 ≤ G p := by
      have h := mul_le_mul_of_nonneg_left hw (abs_nonneg (b p.1))
      exact (pow_le_pow_left₀ (by unfold w; positivity) h 2).trans_eq (by unfold G; rw [mul_pow,sq_abs,mul_pow]; ring)
    have h0 := mul_le_mul_of_nonneg_left (hPoint f₀) (sub_nonneg.mpr hb'.2)
    have h1 := mul_le_mul_of_nonneg_left (hPoint f₁) hb'.1
    have hh : |F p| ≤ a^2+weakLongDensity B t m u p := by
      unfold F
      change |b p.1*((1-c)*⟪W p,f₀⟫_ℝ+c*⟪W p,f₁⟫_ℝ)| ≤ _
      rw [mul_add,mul_left_comm (b p.1),mul_left_comm (b p.1)]
      refine (abs_add_le ..).trans ?_
      have h₀ : 0 ≤ 1-c := sub_nonneg.mpr hb'.2
      have h₁ : 0 ≤ c := hb'.1
      simp only [abs_mul,abs_of_nonneg h₀,abs_of_nonneg h₁] at h0 h1 ⊢
      exact (add_le_add h0 h1).trans_eq (by
        change (1-c)*(a^2+‖f₀‖^2)+c*(a^2+‖f₁‖^2) = a^2+((1-c)*‖f₀‖^2+c*‖f₁‖^2)
        ring)
    have hj : J p = Regional.jac B t p*weakLongDensity B t m u p :=
      weak_long_density_eq H hm (hp.trans_lt hR') (hV p (hp.trans_lt hR')) hu
    have hJ : 0 ≤ weakLongDensity B t m u p := by unfold weakLongDensity; positivity [hb'.1,sub_nonneg.mpr hb'.2]
    have hjB := (Regional.jac_bounds H p (hp.trans hR'.le)).1
    have hM' : (1:ℝ) ≤ (2*K*B.ε)*Regional.jac B t p := by
      have hk' := H.scales.1.trans_le H.scales.2.1
      refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hjB (by positivity))
      field_simp [hk'.ne',hε.ne']
    refine hh.trans ?_
    unfold A
    rw [hj,← mul_assoc]
    exact (add_le_add ha (le_mul_of_one_le_left hJ hM')).trans_eq (by ring)
  have hU₀ := hu.comp (Regional.point_smooth H)
  have hV₀ := (Regional.slice_smooth H).comp (Regional.point_smooth H)
  have hQ₀ := weakQuotient_smooth H hm hu
  have hT₀ := smoothTangentDirection_smooth H
  have hT_eq (p : Q) (hp : p ∈ (univ : Set ℝ) ×ˢ closedBall (0:ℝ²) B.R) : T₀ p = T p :=
    smoothTangentDirection_eq H ((mem_closedBall_zero_iff.mp hp.2).trans hR'.le)
  have hF_cont : ContinuousOn F (univ ×ˢ closedBall 0 B.R) := by
    let c (p : Q) := B.cut ‖p.2‖
    have hc : Continuous c := (Regional.cut_smooth B).continuous.comp continuous_snd.norm
    have hh (f : Q → ℂ) (hf : ContDiff ℝ ∞ f) : Continuous (along T₀ f) :=
      (hf.continuous_fderiv (by simp)).clm_apply hT₀.continuous
    have he : Continuous (fun p : Q ↦ b p.1*((1-c p)*⟪W p,along T₀ U p⟫_ℝ+
        c p*⟪W p,V p*along T₀ Q₀ p⟫_ℝ)) :=
      (hb.comp continuous_fst).mul (((continuous_const.sub hc).mul (hW.inner (hh U hU₀))).add
      (hc.mul (hW.inner (hV₀.continuous.mul (hh Q₀ hQ₀)))))
    refine he.continuousOn.congr ?_
    intro p hp
    have hAlong (f : Q → ℂ) : along T₀ f p = along T f p := congrArg (fderiv ℝ f p) (hT_eq p hp)
    change F p = b p.1*((1-c p)*⟪W p,along T₀ U p⟫_ℝ+
      c p*⟪W p,V p*along T₀ Q₀ p⟫_ℝ)
    rw [hAlong U,hAlong Q₀]
  have hG_cont : Continuous G := ((hρ.comp continuous_snd).pow 2 |>.const_mul (M^2)).mul ((hb.comp continuous_fst).pow 2)
  have hJ_cont : ContinuousOn J ((univ : Set ℝ) ×ˢ closedBall (0:ℝ²) B.R) :=
    (Regional.longDensity_continuousOn H hm hVglobal hu).mono
      (prod_mono (subset_rfl) (fun y hy ↦ mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hy).trans_lt hR')))

  have hA_cont : ContinuousOn A ((univ : Set ℝ) ×ˢ closedBall (0:ℝ²) B.R) := (hJ_cont.const_mul _).add hG_cont.continuousOn
  have hSec (f : Q → ℝ) (hf : ContinuousOn f ((univ : Set ℝ) ×ˢ closedBall (0:ℝ²) B.R)) (s : ℝ) :
      IntegrableOn (fun y ↦ f (s,y)) D :=
    ((hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy ↦ ⟨mem_univ _,hy⟩)).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hOut (f : Q → ℝ) (hf : ContinuousOn f ((univ : Set ℝ) ×ˢ closedBall (0:ℝ²) B.R)) :
      IntervalIntegrable (fun s ↦ ∫ y in D, f (s,y)) volume 0 B.L :=
    Regional.intervalIntegrable_nested measurableSet_ball ((((hf.mono (prod_mono (subset_univ (Icc 0 B.L)) Subset.rfl))).integrableOn_compact
      (isCompact_Icc.prod (isCompact_closedBall _ _))).mono_set
      (prod_mono (by rw [uIoc_of_le hL]; exact Ioc_subset_Icc_self) ball_subset_closedBall))
  have hInner (s : ℝ) : |∫ y in D, F (s,y)| ≤ ∫ y in D, A (s,y) := by
    have h := norm_integral_le_of_norm_le (hSec A hA_cont s) ((ae_restrict_mem measurableSet_ball).mono fun y hy ↦
      (Real.norm_eq_abs _).trans_le (hF (s,y) (mem_ball_zero_iff.mp hy).le))
    simpa only [Real.norm_eq_abs] using h
  have h := (intervalIntegral.abs_integral_le_integral_abs hL).trans
    (intervalIntegral.integral_mono_on hL (hOut F hF_cont).abs (hOut A hA_cont) (fun s _ ↦ hInner s))
  unfold weakFluxPairing
  change |B.ε⁻¹*(∫ s in (0:ℝ)..B.L, ∫ y in D, F (s,y))| ≤ _
  rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hε.le)]
  refine (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hε.le)).trans ?_
  have hsplit (s : ℝ) : (∫ y in D, A (s,y)) = (2*K*B.ε)*(∫ y in D, J (s,y))+∫ y in D, G (s,y) := by
    unfold A
    rw [integral_add ((hSec J hJ_cont s).const_mul _) (hSec G hG_cont.continuousOn s),integral_const_mul]
  simp_rw [hsplit]
  rw [intervalIntegral.integral_add ((hOut J hJ_cont).const_mul _) (hOut G hG_cont.continuousOn),intervalIntegral.integral_const_mul]
  have hJint : (∫ s in (0:ℝ)..B.L, ∫ y in D, J (s,y)) = B.longForm t u :=
    (Regional.longFormOn_eq D u).symm
  rw [hJint]
  have hmass : (∫ y in D, ρ y^2) ≤ 6*Real.pi*|Real.log B.ε| := by
    change (∫ y in ball (0:ℝ²) B.R, (max 1 ‖y‖)⁻¹^2) ≤ _
    rw [inverse_radius_mass hR]
    have h : Real.log B.R ≤ 2*|Real.log B.ε| := projection_log_radius hε he₄ H.scales.2.2.2.2.1 hd
    exact (mul_le_mul_of_nonneg_left (show 1/2+Real.log B.R ≤ 3*|Real.log B.ε| by linarith only [h,hlog])
      (show 0 ≤ 2*Real.pi by positivity)).trans_eq (by ring)
  have hg (s : ℝ) : (∫ y in D, G (s,y)) ≤ M^2*(6*Real.pi*|Real.log B.ε|)*b s^2 := by
    have h : (fun y ↦ G (s,y)) = fun y ↦ (M^2*b s^2)*ρ y^2 := by funext y; unfold G; ring
    rw [h,integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hmass (by positivity)).trans_eq (by ring)
  have hgI := intervalIntegral.integral_mono_on hL (hOut G hG_cont.continuousOn)
    (((hb.pow 2).const_mul _).intervalIntegrable (μ := volume) 0 B.L) (fun s _ ↦ hg s)
  rw [intervalIntegral.integral_const_mul] at hgI
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hgI) (inv_nonneg.mpr hε.le)).trans_eq ?_
  field_simp [hε.ne']
  rfl

end GPFilament.LiftRate

end
