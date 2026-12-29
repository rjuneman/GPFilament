/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateCenteredGradient
public import GPFilament.Linear.StaticLiftSourceNorms
import GPFilament.Linear.LiftStaticCartOperator
import GPFilament.Linear.LiftTube

/-! # The frame source in the material chart with its regular phase removed -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.LiftRate

open StaticLift LiftStatic LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²
local notation "e" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

/-- Rephase a chart field by the complex unit at the evaluation point. -/
def pointPhase (B : FilamentData) (p : Q) (r : ℝ) : ℂ := Complex.exp (Complex.I*(B.Θ p.1 p.2 r:ℂ))

theorem pointPhase_ne_zero (B : FilamentData) (p : Q) (r : ℝ) : pointPhase B p r ≠ 0 := Complex.exp_ne_zero _

theorem centeredField_value {w K P B μ t} (H : IsLiftBackground w K P B μ t) {p : Q}
    (hp : p.2 ∈ ball 0 (8*B.d/B.ε)) : B.V (B.point t p.1 p.2) t = pointPhase B p t*centeredField B p p t :=
  centeredField_chart_eq H H.scales.2.2.2.2.2.2.2.2 hp

theorem centeredField_gradient {w K P B μ t} (H : IsLiftBackground w K P B μ t) {p : Q}
    (hp : p.2 ∈ ball 0 B.R) (v : ℝ³) :
    let F := (centeredField B p · t)
    let n (j : Fin 2) := ⟪v,StaticLift.liftFrame B j p.1 t⟫_ℝ
    fderiv ℝ (B.V · t) (B.point t p.1 p.2) v = pointPhase B p t *
      ((⟪v,B.tangent t p.1⟫_ℝ : ℂ)*along (tangentDirection B t) F p+
        ∑ i : Fin 2, (n i : ℂ)*along (vertical (e i)) F p) := by
  intro F n
  let V := (B.V · t) ∘ uncurry (B.point t)
  let b := ⟪v,B.tangent t p.1⟫_ℝ
  let u : ℝ² := !₂[n 0,n 1]
  let z := pointPhase B p t
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hR : B.R < Regional.radius B := by rw [Regional.radius,LiftGeometry.radius_eq]; linarith [LiftGeometry.radius_pos H.toIsMovingTube]
  have hpR := (mem_ball_zero_iff.mp hp).trans hR
  have hU : p.2 ∈ ball 0 (8*B.d/B.ε) := mem_ball_zero_iff.mpr (by rwa [← Regional.radius])
  have hEq : V =ᶠ[𝓝 p] fun q ↦ z*F q := by
    filter_upwards [continuous_snd.continuousAt.eventually (isOpen_ball.mem_nhds hU)] with q hq
    exact centeredField_chart_eq H ht hq
  have hF : ContDiffAt ℝ ∞ F p := by
    have h := (centeredField_smooth H hU).comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun q hq ↦ ⟨hq,ht⟩)
    exact (h p ⟨mem_univ _,hU⟩).contDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ _,hU⟩)
  have h := fderiv_pullbackDirection Hs hpR.le ((Regional.slice_smooth Hs).differentiable (by simp) _) v
  change fderiv ℝ V p (b • tangentDirection B t p+vertical u p) = _ at h
  rw [← h,hEq.fderiv_eq]
  have hL : fderiv ℝ (fun q ↦ z*F q) p = _ := ((hF.differentiableAt (by simp)).hasFDerivAt.const_mul z).fderiv
  rw [hL]
  have hu : u = n 0 • e 0+n 1 • e 1 := by
    ext i
    fin_cases i <;> simp [u,EuclideanSpace.single]
  rw [hu]
  simp only [vertical,Prod.smul_def]
  change z*fderiv ℝ F p (b • tangentDirection B t p+(0,n 0 • e 0+n 1 • e 1)) = _
  have hN : ((0,n 0 • e 0+n 1 • e 1) : Q) = n 0 • vertical (e 0) p+n 1 • vertical (e 1) p := by
    simp [vertical,Prod.smul_def,Prod.add_def]
  rw [hN,map_add,map_add,map_smul,map_smul,map_smul]
  simp only [along,Complex.real_smul,Fin.sum_univ_two,b]
  rfl

/-- The spatial frame source divided by the unit regular phase at the tube point. -/
def centeredFrameSource (B : FilamentData) (i : Fin 2) (p : Q) (r : ℝ) : ℂ :=
  StaticLift.basisFrameSource B r i p / pointPhase B p r

theorem centeredFrameSource_eq {w K P B μ t} (H : IsLiftBackground w K P B μ t) (i : Fin 2)
    {p : Q} (hp : p.2 ∈ ball 0 B.R) :
    let F := (centeredField B p · t)
    let ξ := derivWithin (fun r ↦ B.normalField r (fun _ ↦ e i) (B.point t p.1 p.2)) (Icc 0 B.T) t
    let b := ⟪ξ,B.tangent t p.1⟫_ℝ
    let n (j : Fin 2) := ⟪ξ,StaticLift.liftFrame B j p.1 t⟫_ℝ
    centeredFrameSource B i p t = -(Complex.I*(B.c:ℂ)*((b:ℂ)*along (tangentDirection B t) F p+
      ∑ j : Fin 2, (n j : ℂ)*along (vertical (e j)) F p)) := by
  intro F ξ b n
  unfold centeredFrameSource StaticLift.basisFrameSource
  change -(Complex.I*(B.c:ℂ)*fderiv ℝ (B.V · t) (B.point t p.1 p.2) ξ) / pointPhase B p t = _
  rw [centeredField_gradient H hp ξ]
  field_simp [pointPhase_ne_zero B p t]
  rfl

set_option maxHeartbeats 650000 in
theorem centered_frame_source_time_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ)
    (d : ℝ) (hd : d ∈ Ioc 0 (1/4)) :
    ∃ C ≥ 0, ∀ {B μ} (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ},
      t ∈ Icc 0 B.T → B.d = d → B.ε ≤ 1 → B.c ≤ B.ε → 1 ≤ |Real.log B.ε| →
      K*B.ε*|Real.log B.ε| ≤ 1 → B.ε^(3/4:ℝ) ≤ 1/2 → B.ε^(1/8:ℝ)*|Real.log B.ε| ≤ 1 →
      ∀ s (y : ℝ²), y ∈ ball 0 B.R → ∀ i : Fin 2,
        TimeBound (Icc 0 B.T) t (centeredFrameSource B i (s,y)) (C*B.c/(1+‖y‖)) := by
  obtain ⟨A,hA,hAB⟩ := centered_directions_time_bounds hw K P d hd
  have hd₁ := hd.2.trans (by norm_num : (1:ℝ)/4 ≤ 1)
  obtain ⟨F,hF,hFB⟩ := normalField_eulerian_time_bound K d hd.1 hd₁
  let k := max 0 K
  let M := (1+k^2+k^4)*F
  let C := 16*M*A
  have hM : 0 ≤ M := by dsimp only [M,k]; positivity
  refine ⟨C,by unfold C; positivity,?_⟩
  intro B μ H t ht hBd he₁ hc hlog hs hm hpow s y hy i
  let S := Icc 0 B.T
  let p : Q := (s,y)
  let v (r : ℝ) := derivWithin (fun u ↦ B.normalField u (fun _ ↦ e i) (B.point r s y)) S r
  let F₀ (r : ℝ) := (centeredField B p · r)
  let b (r : ℝ) := ⟪v r,B.tangent r s⟫_ℝ
  let n (i : Fin 2) (r : ℝ) := ⟪v r,StaticLift.liftFrame B i s r⟫_ℝ
  have Ht := H t ht
  have hε := Ht.scales.2.2.2.1
  have hk : k = K := max_eq_right (zero_le_one.trans (gram_background_K Ht))
  have hP : Periodic (fun _ ↦ e i) B.L := fun _ ↦ rfl
  have hv : TimeBound S t v F := by
    simpa only [deriv_const,Pi.zero_apply,norm_zero,add_zero,show ‖e i‖ = 1 by simp,mul_one] using
      hFB H ht hBd contDiff_const hP s y hy
  have hJ := movingFrame_components_time_bound H ht s hv
  have hb : TimeBound S t b M := by unfold M; rw [hk]; exact hJ.1
  have hn (i : Fin 2) : TimeBound S t (n i) M := by unfold M; rw [hk]; exact hJ.2 i
  obtain ⟨_,hT,hN⟩ := hAB H ht hBd he₁ hc hlog hs hm hpow s y hy
  have hF₁ := hb.smul hT
  have hF₂ := ((hn 0).smul (hN 0)).add ((hn 1).smul (hN 1))
  have hc' : 0 ≤ B.c := by unfold FilamentData.c; positivity
  have hG := (hF₁.add hF₂).const_mul (-Complex.I*(B.c:ℂ))
  have hEq (r : ℝ) (hr : r ∈ S) : centeredFrameSource B i p r =
      (-Complex.I*(B.c:ℂ)) * (b r • along (tangentDirection B r) (F₀ r) p+
        (n 0 r • along (vertical (e 0)) (F₀ r) p+n 1 r • along (vertical (e 1)) (F₀ r) p)) := by
    have h := centeredFrameSource_eq (H r hr) i (p := p) hy
    change centeredFrameSource B i p r = -(Complex.I*(B.c:ℂ)*((b r:ℂ)*along (tangentDirection B r) (F₀ r) p+
      ∑ j : Fin 2, (n j r:ℂ)*along (vertical (e j)) (F₀ r) p)) at h
    rw [Fin.sum_univ_two] at h
    simpa only [Complex.real_smul,neg_mul] using h
  refine (hG.congr ht hEq).mono ?_
  rw [norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_of_nonneg hc']
  have hεr : B.ε ≤ 2/(1+‖y‖) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hy).le hε.le
    rw [show B.R*B.ε = 4*B.d by unfold FilamentData.R; field_simp [hε.ne']] at h
    nlinarith only [h,he₁,hBd,hd.2]
  have h₀ : 0 ≤ M*A*B.c/(1+‖y‖) := by positivity
  have hh := mul_le_mul_of_nonneg_left hεr (show 0 ≤ 2*M*A*B.c by positivity)
  calc
    _ = 2*M*A*B.c*B.ε+4*(M*A*B.c/(1+‖y‖)) := by simp only [div_eq_mul_inv]; ring
    _ ≤ 2*M*A*B.c*(2/(1+‖y‖))+4*(M*A*B.c/(1+‖y‖)) := add_le_add hh le_rfl
    _ = 8*(M*A*B.c/(1+‖y‖)) := by simp only [div_eq_mul_inv]; ring
    _ ≤ 16*(M*A*B.c/(1+‖y‖)) := by linarith
    _ = _ := by unfold C; simp only [div_eq_mul_inv]; ring

end GPFilament.LiftRate

end
