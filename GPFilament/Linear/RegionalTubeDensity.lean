/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.RegionalCoreComparison
public import GPFilament.Linear.RegionalPhaseComparison
public import GPFilament.Linear.RegionalFlux
public import GPFilament.Linear.RegionalMass

/-! # The pointwise comparison inside the tube -/

@[expose] public noncomputable section

open MeasureTheory Set Metric Function Filter InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.Regional

open Exterior PhaseForm

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
variable {w : ℝ → ℝ} {K : ℝ} {B : FilamentData} {t : ℝ}

def referenceFlux (B : FilamentData) (w : ℝ → ℝ) (z : ℝ² → ℂ) (y : ℝ²) : ℝ :=
  deriv B.cut ‖y‖ * (logDeriv w ‖y‖ * ‖z y‖^2)

def referenceDensity (B : FilamentData) (w : ℝ → ℝ) (z : ℝ² → ℂ) (y : ℝ²) : ℝ :=
  (1-B.cut ‖y‖)*planarFormDensity w z y
    + B.cut ‖y‖*planarPhaseDensity w (planarQuotient w z) y - referenceFlux B w z y

def tubeWeight (B : FilamentData) (t s : ℝ) (y : ℝ²) : ℝ :=
  tubeFactor (lam B t) (B.curve t) (B.e₁ · t) (B.e₂ · t) s y

def tangentialDensity (B : FilamentData) (t : ℝ) (h : ℝ³ → ℂ) (s : ℝ) (y : ℝ²) : ℝ :=
  let x := B.point t s y
  let a := B.cut ‖y‖
  (1-a)*‖fderiv ℝ h x (B.tangent t s)‖^2 +
    a*(‖V B t x‖^2*‖fderiv ℝ (ψ B t h) x (B.tangent t s)‖^2)

def coreErrorDensity (B : FilamentData) (z : ℝ² → ℂ) (y : ℝ²) : ℝ :=
  (1-B.cut ‖y‖)*planarGradSq z y + (closedBall (0:ℝ²) (2*B.r₁)).indicator (fun y ↦ ‖z y‖^2) y

def phaseErrorDensity (w : ℝ → ℝ) (z : ℝ² → ℂ) (y : ℝ²) : ℝ :=
  (ball (0:ℝ²) 1)ᶜ.indicator
    (fun y ↦ planarGradSq (planarQuotient w z) y + (planarQuotient w z y).im^2) y

def defectPotentialDensity (w : ℝ → ℝ) (z : ℝ² → ℂ) (y : ℝ²) : ℝ :=
  (ball (0:ℝ²) 1)ᶜ.indicator (fun y ↦ ‖planarQuotient w z y‖^2 / ‖y‖) y

theorem tube_density_eq (_H : IsStaticBackground w K B t) (h : ℝ³ → ℂ) (s : ℝ) {y : ℝ²}
    (_hy : ‖y‖ < radius B) :
    jac B t (s,y)*splitDensity B t h (B.point t s y)-longDensity B t h (s,y) =
      lam B t * (tubeWeight B t s y *
        (splitDensity B t h (B.point t s y)-tangentialDensity B t h s y)) := by
  unfold longDensity tangentialDensity longGrad jac tubeJacobian tubeWeight
  dsimp only
  ring

theorem tube_density_split (H : IsStaticBackground w K B t) (h : ℝ³ → ℂ) (s : ℝ) {y : ℝ²}
    (hy : ‖y‖ < radius B) :
    let x := B.point t s y
    let a := B.cut ‖y‖
    splitDensity B t h x-tangentialDensity B t h s y =
      (1-a)*(raw B t h x - ‖fderiv ℝ h x (B.tangent t s)‖^2) +
      a*(phase B t h x - ‖V B t x‖^2 * ‖fderiv ℝ (ψ B t h) x (B.tangent t s)‖^2) -
      cutFlux B t h x := by
  dsimp only
  unfold splitDensity tangentialDensity aSpace
  rw [dist_point H s hy]
  ring

theorem modulus_quotient_mass (B : FilamentData) (t : ℝ) (h : ℝ³ → ℂ) (x : ℝ³) (hx : V B t x ≠ 0) :
    ‖V B t x‖ * ‖ψ B t h x‖ = ‖h x‖ := by
  change ‖V B t x‖ * ‖h x / (Complex.I * V B t x)‖ = ‖h x‖
  rw [norm_div,norm_mul,Complex.norm_I,one_mul,mul_comm,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)]

theorem norm_ψ_point (H : IsStaticBackground w K B t) (hw : IsVortexProfile w)
    (hε : B.ε^(3/4:ℝ) ≤ 1/2) (s : ℝ) {y : ℝ²} (hr : B.r₁ ≤ ‖y‖) (hy : ‖y‖ < radius B) :
    V B t (B.point t s y) ≠ 0 := by
  have hb := (modulus_bounds H hw hε s hy hr).1
  rw [← norm_V_point H s hy] at hb
  exact norm_ne_zero_iff.mp ((half_pos (hw.pos ((scales H).2.2.1.trans_le hr))).trans_le hb).ne'

theorem sDefect_young (H : IsStaticBackground w K B t) (hw : IsVortexProfile w)
    (hε : B.ε^(3/4:ℝ) ≤ 1/2) (h : ℝ³ → ℂ) (s : ℝ) {y : ℝ²} (hr : B.r₁ ≤ ‖y‖)
    (hy : ‖y‖ < radius B) {τ : ℝ} (hτ : 0 < τ) :
    let x := B.point t s y
    let u := ψ B t h x
    ‖V B t x‖^2 * |B.sDefect t x*(u.re*u.im)| ≤
      τ*u.im^2 + K^2/τ * B.c^2*‖h x‖^2 := by
  let x := B.point t s y
  let u := ψ B t h x
  let ρ := ‖V B t x‖
  have hs : |B.sDefect t x| ≤ K*B.c := (H.defects x (by change B.r₁ ≤ B.dist t (B.point t s y); rwa [dist_point H s hy])).1
  have hv : ρ ≤ 2 := (point_modulus_error H hw hε s hy hr).1
  have hm := modulus_quotient_mass B t h x (norm_ψ_point H hw hε s hr hy)
  have hr' : ρ * |u.re| ≤ ‖h x‖ :=
    (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (norm_nonneg _)).trans_eq hm
  have hc : 0 ≤ B.c := by unfold FilamentData.c; positivity
  have hK := (scales H).1
  change ρ^2 * |B.sDefect t x*(u.re*u.im)| ≤ _
  rw [abs_mul,abs_mul]
  calc
    _ ≤ ρ^2*(K*B.c*(|u.re| * |u.im|)) := by gcongr
    _ = K*B.c*(ρ * |u.re|)*(ρ * |u.im|) := by ring
    _ ≤ K*B.c*‖h x‖*(2 * |u.im|) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hr' (by positivity))
        (mul_le_mul_of_nonneg_right hv (abs_nonneg _)) (by positivity) (by positivity)
    _ ≤ _ := by
      have H := sq_nonneg (τ * |u.im| - K*B.c*‖h x‖)
      rw [sub_sq,mul_pow,sq_abs] at H
      change _ ≤ τ*u.im^2+K^2/τ*B.c^2*‖h x‖^2
      apply (mul_le_mul_iff_right₀ hτ).mp
      rw [show τ*(τ*u.im^2+K^2/τ*B.c^2*‖h x‖^2) =
        (τ^2*u.im^2)+(K*B.c*‖h x‖)^2 by field_simp [hτ.ne']]
      nlinarith only [H]

theorem eDefect_tube_bound (H : IsStaticBackground w K B t) (hw : IsVortexProfile w)
    (hε : B.ε^(3/4:ℝ) ≤ 1/2) (h : ℝ³ → ℂ) (s : ℝ) {y : ℝ²} (hr : B.r₁ ≤ ‖y‖)
    (hy : ‖y‖ < radius B) (hq : ‖ψ B t h (B.point t s y)‖ ≤ 2*‖planarQuotient w (B.reduced t w h s) y‖) :
    let x := B.point t s y
    ‖V B t x‖^2 * |B.eDefect t x*‖ψ B t h x‖^2| ≤
      16*K*B.c*defectPotentialDensity w (B.reduced t w h s) y := by
  let x := B.point t s y
  let q := planarQuotient w (B.reduced t w h s)
  have he : |B.eDefect t x| ≤ K*B.c/‖y‖ := by
    have Hdist : B.dist t x = ‖y‖ := dist_point H s hy
    simpa only [Hdist] using (H.defects x (Hdist.symm ▸ hr)).2 (Hdist.symm ▸ hy)
  have hq₂ := pow_le_pow_left₀ (norm_nonneg _) hq 2
  have hρ := (point_modulus_error H hw hε s hy hr).1
  have hρ₂ := pow_le_pow_left₀ (norm_nonneg _) hρ 2
  have hr₀ := (scales H).2.2.1.trans_le hr
  have hmem : y ∈ (ball (0:ℝ²) 1)ᶜ := fun h ↦
    (H.scales.2.2.2.2.2.1.trans hr).not_gt (mem_ball_zero_iff.mp h)
  have hK := (scales H).1
  have hc : 0 ≤ B.c := by unfold FilamentData.c; positivity
  dsimp only
  rw [abs_mul,abs_of_nonneg (sq_nonneg ‖ψ B t h x‖),defectPotentialDensity,indicator_of_mem hmem]
  have h := mul_le_mul hρ₂ (mul_le_mul he hq₂ (sq_nonneg _) (by positivity))
    (mul_nonneg (abs_nonneg _) (sq_nonneg _)) (by norm_num)
  exact h.trans_eq (by ring)

theorem flux_reference_bound (hw : IsVortexProfile w) (K : ℝ) :
    ∃ C > 0, ∀ {B : FilamentData} {t : ℝ}, IsStaticBackground w K B t →
      B.ε^(3/4:ℝ) ≤ 1/2 → B.ε^(7/8:ℝ) ≤ B.ε^(3/4:ℝ) → C*B.ε^(7/8:ℝ) ≤ 1 →
      ∀ (h : ℝ³ → ℂ) s {y : ℝ²}, ‖y‖ < radius B →
      let z := B.reduced t w h s
      let M := (Metric.closedBall (0:ℝ²) (2*B.r₁)).indicator (fun y ↦ ‖z y‖^2) y
      |referenceFlux B w z y| ≤ C*M ∧
        |cutFlux B t h (B.point t s y)-referenceFlux B w z y| ≤ C*B.ε^(3/4:ℝ)*M := by
  obtain ⟨D,hD,hJ⟩ := transition_jets hw K
  obtain ⟨G,hG,hcut⟩ := cut_radial_jet_bound
  let C := 1 + 2*D + G*(8 + 12*D)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro B t H hε hpow hsmall h s y hy
  let x := B.point t s y
  let z := B.reduced t w h s
  let M := (closedBall (0:ℝ²) (2*B.r₁)).indicator (fun y ↦ ‖z y‖^2) y
  let e := B.ε^(3/4:ℝ)
  let δ := B.ε^(7/8:ℝ)
  have he : 0 ≤ e := Real.rpow_nonneg (scales H).2.1.le _
  have hδ : 0 ≤ δ := Real.rpow_nonneg (scales H).2.1.le _
  have hM : 0 ≤ M := indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
  change |referenceFlux B w z y| ≤ C*M ∧
    |cutFlux B t h x-referenceFlux B w z y| ≤ C*e*M
  rcases lt_or_ge ‖y‖ B.r₁ with hr | hr
  · have hf : cutFlux B t h x = 0 := by
      refine cutFlux_zero (q := 0) h ?_
      have hx : B.dist t x < B.r₁ := by change B.dist t (B.point t s y) < _; rwa [dist_point H s hy]
      filter_upwards [(isOpen_lt (continuous_axisDist (B.curve t)) continuous_const).mem_nhds hx] with q hq
      exact cut_zero H infDist_nonneg hq.le
    have ha := (deriv_discCut_eq H (norm_nonneg y)).symm.trans (deriv_discCut_zero H hr)
    simp only [hf,referenceFlux,ha,zero_mul,sub_self,abs_zero]
    exact ⟨by positivity,by positivity⟩
  rcases lt_or_ge (2*B.r₁) ‖y‖ with hr' | hr'
  · have hf : cutFlux B t h x = 0 := cutFlux_zero h (aSpace_off H (by change _ < B.dist t (B.point t s y); rwa [dist_point H s hy]))
    have ha := (deriv_discCut_eq H (norm_nonneg y)).symm.trans (deriv_discCut_one H hr')
    simp only [hf,referenceFlux,ha,zero_mul,sub_self,abs_zero]
    exact ⟨by positivity,by positivity⟩
  have hM' : M = ‖z y‖^2 := indicator_of_mem (mem_closedBall_zero_iff.mpr hr') _
  have hlog : |logDeriv w ‖y‖| ≤ 1 := by
    have hy₀ := (scales H).2.2.1.trans_le hr
    rw [logDeriv_apply,abs_of_pos (hw.toGL.logDeriv_pos hy₀)]
    apply (hw.toGL.logDeriv_lt_inv hy₀).le.trans
    rw [one_div]
    exact inv_le_one_of_one_le₀ (H.scales.2.2.2.2.2.1.trans hr)
  have hd := hcut H (norm_nonneg y)
  have hlog' : |deriv B.cut ‖y‖*logDeriv w ‖y‖| ≤ G := by
    rw [abs_mul]
    exact (mul_le_mul hd hlog (abs_nonneg _) hG).trans_eq (mul_one _)
  have hG' : G ≤ C := by dsimp only [C]; nlinarith only [hG,hD,mul_nonneg hG hD]
  constructor
  · unfold referenceFlux
    rw [← mul_assoc,abs_mul,abs_of_nonneg (sq_nonneg ‖z y‖),← hM']
    exact mul_le_mul_of_nonneg_right (hlog'.trans hG') hM
  let m := coreMultiplier B t w s y
  let u := rotateBack B t s y*h x
  have hδ₁ : δ ≤ 1 := hpow.trans (hε.trans (by norm_num))
  have hm := (hJ H hε hδ₁ s hr hr').1
  have hsmall' : D*δ ≤ 1/2 := by
    have h := mul_le_mul_of_nonneg_right (show 2*D ≤ C by dsimp [C]; nlinarith [mul_nonneg hG hD]) hδ
    linarith only [h,hsmall]
  have hnm : 1/2 ≤ ‖m‖ := by
    have H := abs_norm_sub_norm_le m 1
    rw [norm_one] at H
    linarith only [(abs_le.mp (H.trans hm)).1,hsmall']
  have hu : ‖u‖ = ‖h x‖ := by unfold u; rw [norm_mul,norm_rotateBack,one_mul]
  have hz : z y = m*u := reduced_eq_mul w h s y
  have hnorm : ‖u‖ ≤ 2*‖z y‖ := by
    rw [hz,norm_mul m u]
    nlinarith only [mul_le_mul_of_nonneg_right hnm (norm_nonneg u)]
  have hdiff : ‖z y-u‖ ≤ 2*D*δ*‖z y‖ := by
    have he : z y-u = (m-1)*u := by rw [hz]; ring
    rw [he,norm_mul]
    exact (mul_le_mul hm hnorm (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hmass : |‖h x‖^2-‖z y‖^2| ≤ 6*D*δ*‖z y‖^2 := by
    rw [← hu,abs_sub_comm]
    exact (abs_norm_sq_diff (z y) u).trans ((mul_le_mul hdiff (by linarith : ‖z y‖+‖u‖ ≤ 3*‖z y‖)
      (by positivity) (by positivity)).trans_eq (by ring))
  have hmass₂ : ‖h x‖^2 ≤ 4*‖z y‖^2 := by rw [← hu]; exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (by ring)
  have hf := cutFlux_reference_error H hw hε h s hy hr
  let R := deriv B.cut ‖y‖*logDeriv w ‖y‖
  dsimp only at hf
  rw [← mul_assoc (deriv B.cut ‖y‖)] at hf
  change |cutFlux B t h x-R*‖h x‖^2| ≤ |deriv B.cut ‖y‖| * (δ+e)*‖h x‖^2 at hf
  have hfd := hf.trans (mul_le_mul (mul_le_mul hd (by linarith : δ+e ≤ 2*e)
    (by positivity) hG) hmass₂ (sq_nonneg _) (by positivity))
  rw [referenceFlux,← mul_assoc]
  change |cutFlux B t h x - R*‖z y‖^2| ≤ _
  rw [show cutFlux B t h x - R*‖z y‖^2 = (cutFlux B t h x-R*‖h x‖^2)+R*(‖h x‖^2-‖z y‖^2) by ring,hM']
  have hmass' : |R*(‖h x‖^2-‖z y‖^2)| ≤ G*(6*D*δ*‖z y‖^2) := by
    rw [abs_mul]
    exact mul_le_mul hlog' hmass (abs_nonneg _) hG
  refine ((abs_add_le _ _).trans (add_le_add hfd hmass')).trans ?_
  dsimp only [C]
  have h := mul_le_mul_of_nonneg_right hpow (sq_nonneg ‖z y‖)
  nlinarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hG hD),
    mul_nonneg he (sq_nonneg ‖z y‖),mul_nonneg (mul_nonneg hD he) (sq_nonneg ‖z y‖),
    mul_nonneg (mul_nonneg hG (mul_nonneg hD he)) (sq_nonneg ‖z y‖)]

end GPFilament.Regional

end
