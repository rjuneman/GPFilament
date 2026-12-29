/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.ExteriorSlice
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # A constant-preserving extension through the tube -/

@[expose] public noncomputable section

open MeasureTheory Set Function Filter Metric
open scoped ContDiff Interval Topology Real InnerProductSpace Matrix

namespace GPFilament.Exterior

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def transitionBump : ContDiffBump (0 : ℝ²) :=
  ⟨5/4,7/4,by norm_num,by norm_num⟩

def transitionScale (r : ℝ) : ℝ² →L[ℝ] ℝ² :=
  r⁻¹ • ContinuousLinearMap.id ℝ ℝ²

def transition (r : ℝ) (z : ℝ²) : ℝ :=
  1-transitionBump (transitionScale r z)

theorem transition_smooth (r : ℝ) : ContDiff ℝ ∞ (transition r) :=
  contDiff_const.sub (transitionBump.contDiff.comp (transitionScale r).contDiff)

theorem transition_bounds (r : ℝ) (z : ℝ²) : 0 ≤ transition r z ∧ transition r z ≤ 1 :=
  ⟨sub_nonneg.mpr transitionBump.le_one,sub_le_self _ transitionBump.nonneg⟩

theorem transition_zero {r : ℝ} (hr : 0 < r) {z : ℝ²} (hz : ‖z‖ ≤ 5*r/4) :
    transition r z = 0 := by
  unfold transition
  rw [transitionBump.one_of_mem_closedBall,sub_self]
  rw [mem_closedBall_zero_iff]
  change ‖r⁻¹ • z‖ ≤ 5/4
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),inv_mul_le_iff₀ hr]
  linarith

theorem transition_one {r : ℝ} (hr : 0 < r) {z : ℝ²} (hz : 7*r/4 ≤ ‖z‖) :
    transition r z = 1 := by
  unfold transition
  rw [transitionBump.zero_of_le_dist,sub_zero]
  rw [dist_zero_right]
  change 7/4 ≤ ‖r⁻¹ • z‖
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),le_inv_mul_iff₀ hr]
  linarith

theorem transition_deriv_bound :
    ∃ B ≥ 0, ∀ {r : ℝ}, 0 < r → ∀ z, ‖fderiv ℝ (transition r) z‖ ≤ B/r := by
  have hb : HasCompactSupport (transitionBump : ℝ² → ℝ) := transitionBump.hasCompactSupport
  have hc : ContDiff ℝ ∞ (transitionBump : ℝ² → ℝ) := transitionBump.contDiff
  obtain ⟨C,hC⟩ := (hb.fderiv (𝕜 := ℝ)).exists_bound_of_continuous (hc.continuous_fderiv (by simp))
  refine ⟨max C 0,le_max_right _ _,fun {r} hr z ↦ ?_⟩
  have hd : HasFDerivAt (transition r) (-((fderiv ℝ transitionBump (transitionScale r z)).comp
      (transitionScale r))) z :=
    (((hc.differentiable (by simp) _).hasFDerivAt.comp z (transitionScale r).hasFDerivAt).const_sub 1)
  have hs : ‖transitionScale r‖ ≤ r⁻¹ := by
    rw [transitionScale,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hr.le) (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := ℝ²))
  rw [hd.fderiv,norm_neg,div_eq_mul_inv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul ((hC _).trans (le_max_left _ _)) hs (norm_nonneg _) (le_max_right _ _))

variable {K L ρ lam r : ℝ} {c e₁ e₂ : ℝ → ℝ³} {F : ℝ³ → ℝ}

def extendPull (c e₁ e₂ : ℝ → ℝ³) (F : ℝ³ → ℝ) (r s : ℝ) (z : ℝ²) : ℝ :=
  if r < ‖z‖ then
    tubeMean c e₁ e₂ F r s + transition r z * (pull c e₁ e₂ F s z - tubeMean c e₁ e₂ F r s)
  else tubeMean c e₁ e₂ F r s

theorem extendPull_periodic (h : IsControlledTube K L ρ lam c e₁ e₂) (z : ℝ²) :
    Periodic (extendPull c e₁ e₂ F r · z) L := by
  intro s
  change extendPull c e₁ e₂ F r (s+L) z = extendPull c e₁ e₂ F r s z
  simp only [extendPull,pull,tubeMean_periodic h s,tubePoint_periodic h z s]

theorem extendPull_agree (hr : 0 < r) {s : ℝ} {z : ℝ²} (hz : 7*r/4 ≤ ‖z‖) :
    extendPull c e₁ e₂ F r s z = pull c e₁ e₂ F s z := by
  rw [extendPull,ite_eq_left (by linarith : r < ‖z‖),transition_one hr hz,one_mul]
  ring

theorem extendPull_eq_mean (hr : 0 < r) {s : ℝ} {z : ℝ²} (hz : ‖z‖ ≤ 5*r/4) :
    extendPull c e₁ e₂ F r s z = tubeMean c e₁ e₂ F r s := by
  simp only [extendPull,transition_zero hr hz,zero_mul,add_zero,ite_self]

theorem extendPull_smooth (h : IsControlledTube K L ρ lam c e₁ e₂)
    (hF : ContDiffOn ℝ 1 F {x | r/2 < axisDist c x}) (hr : 0 < r) (hρ : 2*r < ρ) :
    ContDiffOn ℝ 1 (uncurry (extendPull c e₁ e₂ F r)) (univ ×ˢ ball 0 ρ) := by
  have hm := (tubeMean_C1_bound h hF hr hρ).1
  let m := tubeMean c e₁ e₂ F r
  let g := uncurry (extendPull c e₁ e₂ F r)
  intro p hp
  have hm₀ : ContDiffAt ℝ 1 (m ∘ Prod.fst) p := (hm.comp contDiff_fst).contDiffAt
  by_cases hlt : r < ‖p.2‖
  · have hp' : p ∈ (univ ×ˢ annulus (r/2) ρ) :=
      ⟨mem_univ _,(half_lt_self hr).trans hlt,mem_ball_zero_iff.mp hp.2⟩
    have hO : IsOpen ((univ : Set ℝ) ×ˢ annulus (r/2) ρ) := isOpen_univ.prod (isOpen_annulus _ _)
    have hc : ContDiffAt ℝ 1 (fun q : ℝ × ℝ² ↦ transition r q.2) p :=
      (((transition_smooth r).of_le (by simp)).comp contDiff_snd).contDiffAt
    have H := hm₀.add (hc.mul (((pull_smooth h hF).contDiffAt (hO.mem_nhds hp')).sub hm₀))
    apply ContDiffAt.contDiffWithinAt (f := g)
    apply H.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const continuous_snd.norm).mem_nhds hlt] with q hq
    change extendPull c e₁ e₂ F r q.1 q.2 = _
    rw [extendPull,ite_eq_left hq]
    rfl
  · have hh : ‖p.2‖ < 5*r/4 := lt_of_le_of_lt (not_lt.mp hlt) (by linarith)
    apply ContDiffAt.contDiffWithinAt (f := g)
    apply hm₀.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hh] with q hq
    exact extendPull_eq_mean hr hq.le

noncomputable def tubeRepresentative (h : IsControlledTube K L ρ lam c e₁ e₂) (x : ℝ³)
    (hx : axisDist c x < ρ) : ℝ × ℝ² :=
  ((tubePoint_bijOn h.framed h.period h.periodic.1 h.radius).surjOn hx).choose

theorem tubeRepresentative_spec (h : IsControlledTube K L ρ lam c e₁ e₂) (x : ℝ³)
    (hx : axisDist c x < ρ) :
    tubeRepresentative h x hx ∈ Ico 0 L ×ˢ ball 0 ρ ∧
      (uncurry (tubePoint c e₁ e₂)) (tubeRepresentative h x hx) = x :=
  ((tubePoint_bijOn h.framed h.period h.periodic.1 h.radius).surjOn hx).choose_spec

noncomputable def exteriorExtension (h : IsControlledTube K L ρ lam c e₁ e₂) (F : ℝ³ → ℝ)
    (r : ℝ) (hρ : 2*r < ρ) (x : ℝ³) : ℝ :=
  if hx : axisDist c x < 2*r then
    let p := tubeRepresentative h x (hx.trans hρ)
    extendPull c e₁ e₂ F r p.1 p.2
  else F x

theorem exteriorExtension_agree (h : IsControlledTube K L ρ lam c e₁ e₂)
    (hr : 0 < r) (hρ : 2*r < ρ) {x : ℝ³} (hx : 7*r/4 ≤ axisDist c x) :
    exteriorExtension h F r hρ x = F x := by
  by_cases ht : axisDist c x < 2*r
  · rw [exteriorExtension,dite_eq_left ht]
    let p := tubeRepresentative h x (ht.trans hρ)
    have hp := tubeRepresentative_spec h x (ht.trans hρ)
    have hp' : tubePoint c e₁ e₂ p.1 p.2 = x := hp.2
    have hz : 7*r/4 ≤ ‖p.2‖ := by
      rwa [← axisDist_tubePoint h p.1 (mem_ball_zero_iff.mp hp.1.2),hp']
    rw [extendPull_agree hr hz,pull,hp']
  · exact dite_eq_right ht

theorem exteriorExtension_in_chart (h : IsControlledTube K L ρ lam c e₁ e₂)
    (hr : 0 < r) (hρ : 2*r < ρ) (s : ℝ) {z : ℝ²} (hz : ‖z‖ < ρ) :
    exteriorExtension h F r hρ (tubePoint c e₁ e₂ s z) = extendPull c e₁ e₂ F r s z := by
  let X := tubePoint c e₁ e₂
  by_cases ht : axisDist c (X s z) < 2*r
  · rw [exteriorExtension,dite_eq_left ht]
    let q := tubeRepresentative h (X s z) (ht.trans hρ)
    have hq := tubeRepresentative_spec h (X s z) (ht.trans hρ)
    let w (s : ℝ) := (X s z,extendPull c e₁ e₂ F r s z)
    have hw : Periodic w L := fun s ↦ Prod.ext (tubePoint_periodic h z s) (extendPull_periodic h z s)
    obtain ⟨s',hs',hh⟩ := hw.exists_mem_Ico₀ h.period s
    have hh₁ : X s z = X s' z := congrArg Prod.fst hh
    have hh₂ : extendPull c e₁ e₂ F r s z = extendPull c e₁ e₂ F r s' z := congrArg Prod.snd hh
    have hq' : X q.1 q.2 = X s z := hq.2
    have H := (tubePoint_bijOn h.framed h.period h.periodic.1 h.radius).injOn hq.1
      (show (s',z) ∈ Ico 0 L ×ˢ ball 0 ρ from ⟨hs',mem_ball_zero_iff.mpr hz⟩) (hq'.trans hh₁)
    change extendPull c e₁ e₂ F r q.1 q.2 = _
    have hqEq : q = (s',z) := H
    rw [hqEq,← hh₂]
  · have hh : 7*r/4 ≤ axisDist c (X s z) := by linarith
    have hz' : 7*r/4 ≤ ‖z‖ := by rwa [axisDist_tubePoint h s hz] at hh
    rw [exteriorExtension_agree h hr hρ hh,extendPull_agree hr hz',pull]

theorem exteriorExtension_smooth (h : IsControlledTube K L ρ lam c e₁ e₂)
    (hF : ContDiffOn ℝ 1 F {x | r/2 < axisDist c x}) (hr : 0 < r) (hρ : 2*r < ρ) :
    ContDiff ℝ 1 (exteriorExtension h F r hρ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : axisDist c x < 2*r
  · obtain ⟨p,hp,rfl⟩ := (tubePoint_bijOn h.framed h.period h.periodic.1 h.radius).surjOn
      (show axisDist c x < ρ from hx.trans hρ)
    let X := tubePoint c e₁ e₂
    have hpz : ‖p.2‖ < ρ := mem_ball_zero_iff.mp hp.2
    obtain ⟨B,hB,hBe,hBi⟩ := tubePoint_local_inverse h p.1 hpz
    have hg : ContDiffAt ℝ 1 (uncurry (extendPull c e₁ e₂ F r)) p :=
      (extendPull_smooth h hF hr hρ).contDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ _,hp.2⟩)
    have hg' : ContDiffAt ℝ 1 (uncurry (extendPull c e₁ e₂ F r)) (B (X p.1 p.2)) := by rwa [hBe]
    have hBg := hg'.comp (X p.1 p.2) (hB.of_le (by simp : (1:ℕ∞ω) ≤ ∞))
    apply hBg.congr_of_eventuallyEq
    have hBmem : ∀ᶠ y in 𝓝 (X p.1 p.2), ‖(B y).2‖ < ρ := by
      have hmem : ∀ᶠ v : ℝ in 𝓝 ‖(B (tubePoint c e₁ e₂ p.1 p.2)).2‖, v < ρ := by
        rw [hBe]
        exact Iio_mem_nhds hpz
      exact hB.continuousAt.snd.norm.eventually hmem
    filter_upwards [hBi,hBmem] with y hy hyρ
    calc
      exteriorExtension h F r hρ y = exteriorExtension h F r hρ (X (B y).1 (B y).2) :=
        congrArg (exteriorExtension h F r hρ) hy.symm
      _ = _ := exteriorExtension_in_chart h hr hρ (B y).1 hyρ
  · have hx' : 7*r/4 < axisDist c x := by linarith
    have hO : IsOpen {y | r/2 < axisDist c y} := isOpen_lt continuous_const (continuous_axisDist c)
    have hO' : IsOpen {y | 7*r/4 < axisDist c y} := isOpen_lt continuous_const (continuous_axisDist c)
    have hh : r/2 < axisDist c x := by linarith
    exact (hF.contDiffAt (hO.mem_nhds hh)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hO'.mem_nhds hx') fun y hy ↦ exteriorExtension_agree h hr hρ (le_of_lt hy))

end GPFilament.Exterior
