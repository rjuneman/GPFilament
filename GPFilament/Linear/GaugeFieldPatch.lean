/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.GaugeFieldAxis
public import GPFilament.Linear.GaugeFieldExterior
import GPFilament.Approximation.ModulationTime

/-! # Agreement of the two gauge formulas and the smooth patch -/

@[expose] public noncomputable section

open Set Metric Function Filter ContinuousLinearMap
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.GaugeField

open PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²

def gauge (B : FilamentData) (Y : ℝ³ → ℝ → ℝ³) (x : ℝ³) (t : ℝ) : ℝ :=
  if dist B t (B.ε • x) < 6*B.d then
    pull B (fun s z τ ↦ axisRate B s (B.ε⁻¹ • z) τ) (B.ε • x) t
  else materialPhase B.T B.V Y x t

theorem gauge_inner {B : FilamentData} {K : ℝ} {w : ℝ → ℝ} {P : ℕ}
    {μ : ℝ → ℝ² → ℝ → ℂ}
    (h : ∀ t ∈ Icc 0 B.T, IsTubeBackground w K P B μ t) {Y : ℝ³ → ℝ → ℝ³}
    {t : ℝ} (ht : t ∈ Icc 0 B.T) (s : ℝ) {y : ℝ²} (hy : ‖y‖ < 6*B.d/B.ε) :
    gauge B Y (B.point t s y) t = axisRate B s y t := by
  obtain ⟨_,_,he,hd⟩ := (h t ht).positive
  have hz : ‖B.ε • y‖ < 6*B.d := by
    rw [norm_smul,Real.norm_of_nonneg he.le,mul_comm]
    exact (lt_div_iff₀ he).mp hy
  have h8 : ‖B.ε • y‖ < 8*B.d := hz.trans (by linarith)
  rw [gauge,← point_scale B he,point_in_tube (h t ht).toIsMovingTube ht s h8,ite_eq_left hz,
    pull_point (h t ht).toIsMovingTube ht _ s h8,smul_smul,inv_mul_cancel₀ he.ne',one_smul]
  intro z hz
  apply axisRate_periodic h ht
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr he.le),← div_eq_inv_mul]
  exact div_lt_div_of_pos_right hz he

private theorem tube_vortex_form {B : FilamentData} {K : ℝ} {w : ℝ → ℝ} {P : ℕ}
    {μ : ℝ → ℝ² → ℝ → ℂ} (h : ∀ t ∈ Icc 0 B.T, IsTubeBackground w K P B μ t)
    {t : ℝ} (ht : t ∈ Icc 0 B.T) (s : ℝ) {y : ℝ²} (hCore : B.r₁/2 < ‖y‖)
    (hy : ‖y‖ < 8*B.d/B.ε) (hreal : 19/4*B.d/B.ε ≤ ‖y‖) :
    B.V (B.point t s y) t = GLSolvability.vortex w y *
      Complex.exp (Complex.I * (B.Θ s y t : ℂ) + ((μ s y t).re : ℂ)) := by
  obtain ⟨hV,hv,hμ⟩ := (h t ht).tubeField t ht s y (mem_ball_zero_iff.mpr hy)
  have he : μ s y t = ((μ s y t).re : ℂ) := by
    apply Complex.ext <;> simp [hμ hreal]
  rw [hV,hv hCore,Complex.exp_add,he]
  simp only [Complex.ofReal_re]
  ring

theorem tube_phase_rate {B : FilamentData} {K : ℝ} {w : ℝ → ℝ} {P : ℕ}
    {μ : ℝ → ℝ² → ℝ → ℂ} (h : ∀ t ∈ Icc 0 B.T, IsTubeBackground w K P B μ t)
    (hw : IsVortexProfile w) {Y : ℝ³ → ℝ → ℝ³} {t : ℝ} (ht : t ∈ Icc 0 B.T)
    (s : ℝ) {y : ℝ²} (hCore : B.r₁/2 < ‖y‖) (hy : ‖y‖ < 8*B.d/B.ε) (hreal : 19/4*B.d/B.ε ≤ ‖y‖)
    (hY : HasDerivWithinAt (fun τ ↦ B.point τ s y) (Y (B.point t s y) t) (Icc 0 B.T) t) :
    B.V (B.point t s y) t ≠ 0 ∧ materialPhase B.T B.V Y (B.point t s y) t = axisRate B s y t := by
  let I := Icc (0:ℝ) B.T
  let W := GLSolvability.vortex w y
  let E (τ : ℝ) := Complex.I * (B.Θ s y τ : ℂ) + ((μ s y τ).re : ℂ)
  have he (τ : ℝ) (hτ : τ ∈ I) : B.V (B.point τ s y) τ = W * Complex.exp (E τ) :=
    tube_vortex_form h hτ s hCore hy hreal
  have hn : B.V (B.point t s y) t ≠ 0 := by
    rw [he t ht]
    exact mul_ne_zero (hw.toGL.vortex_ne_zero (norm_pos_iff.mp
      ((div_pos (zero_lt_one.trans_le (h t ht).scales.2.1) (by norm_num)).trans hCore))) (Complex.exp_ne_zero _)
  let A (τ : ℝ) : Q × ℝ := ((s,y),τ)
  have hA : ContDiff ℝ ∞ A := contDiff_const.prodMk contDiff_id
  have hTheta : ContDiffOn ℝ ∞ (B.Θ s y) I := (h t ht).tubeSmooth.1.comp hA.contDiffOn
    (fun τ hτ ↦ ⟨⟨mem_univ _,mem_ball_zero_iff.mpr hy⟩,hτ⟩)
  have hMu : ContDiffOn ℝ ∞ (μ s y) I := (h t ht).tubeSmooth.2.2.comp hA.contDiffOn
    (fun τ hτ ↦ ⟨⟨mem_univ _,hCore,hy⟩,hτ⟩)
  let J : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
  let b := derivWithin (fun τ ↦ (μ s y τ).re) I t
  have hdΘ := ((hTheta t ht).differentiableWithinAt (by simp)).hasDerivWithinAt
  have hdμ := (((Complex.reCLM.contDiff.comp_contDiffOn hMu) t ht).differentiableWithinAt
    (by simp)).hasDerivWithinAt
  have hE : HasDerivWithinAt E (Complex.I * (axisRate B s y t : ℂ) + (b : ℂ)) I t :=
    (J.hasFDerivAt.comp_hasDerivWithinAt t hdΘ).add
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t hdμ)
  have hD := ((Complex.hasDerivAt_exp (E t)).hasFDerivAt.restrictScalars ℝ)
    |>.comp_hasDerivWithinAt t hE |>.const_mul W
  have hD' := hD.congr he (he t ht)
  have hT := (h t ht).positive.2.1
  have hC := material_chain hT (h t ht).fieldSmooth ht hY
  have hU := uniqueDiffOn_Icc hT t ht
  have H := (hC.derivWithin hU).symm.trans (hD'.derivWithin hU)
  change derivWithin (B.V (B.point t s y)) I t +
    fderiv ℝ (B.V · t) (B.point t s y) (Y (B.point t s y) t) =
      W*((Complex.I * (axisRate B s y t : ℂ) + (b : ℂ))*Complex.exp (E t)) at H
  refine ⟨hn,?_⟩
  rw [materialPhase,H,show W*((Complex.I * (axisRate B s y t : ℂ)+(b : ℂ))*Complex.exp (E t)) =
      B.V (B.point t s y) t*(Complex.I * (axisRate B s y t : ℂ)+(b : ℂ)) by rw [he t ht]; ring]
  exact angular_exp _ hn _ _

theorem gauge_outer {B : FilamentData} {K : ℝ} {w : ℝ → ℝ} {P : ℕ}
    {μ : ℝ → ℝ² → ℝ → ℂ}
    (h : ∀ t ∈ Icc 0 B.T, IsTubeBackground w K P B μ t ∧ IsOuterBackground K B t)
    (hw : IsVortexProfile w) (hCore : B.r₁/2 < 19/4*B.d/B.ε) {Y : ℝ³ → ℝ → ℝ³}
    (hY : ∀ t ∈ Icc 0 B.T, ∀ s y, ‖y‖ ≤ 6*B.d/B.ε →
      HasDerivWithinAt (fun τ ↦ B.point τ s y) (Y (B.point t s y) t) (Icc 0 B.T) t)
    {x : ℝ³} {t : ℝ} (ht : t ∈ Icc 0 B.T) (hx : 19/4*B.d/B.ε ≤ B.dist t x) :
    B.V x t ≠ 0 ∧ gauge B Y x t = materialPhase B.T B.V Y x t := by
  have hB := (h t ht).1.toIsMovingTube
  obtain ⟨_,_,he,hd⟩ := hB.positive
  have hx' : 19/4*B.d ≤ dist B t (B.ε • x) := by
    rw [dist_scale B he,mul_comm B.ε]
    exact (div_le_iff₀ he).mp hx
  by_cases hy : dist B t (B.ε • x) < 6*B.d
  · obtain ⟨p,hp,hz,heq⟩ := point_exists hB ht (hy.trans (by linarith))
    let y := B.ε⁻¹ • p.2
    have hpt : B.point t p.1 y = x := by
      have hh := point_scale B he t p.1 y
      change point B t p.1 (B.ε • (B.ε⁻¹ • p.2)) = B.ε • B.point t p.1 y at hh
      rw [smul_smul,mul_inv_cancel₀ he.ne',one_smul,heq] at hh
      simpa only [smul_smul,inv_mul_cancel₀ he.ne',one_smul] using (congrArg (B.ε⁻¹ • ·) hh).symm
    have hDist := point_in_tube hB ht p.1 hz
    rw [heq] at hDist
    have hy' : ‖y‖ < 6*B.d/B.ε := by
      dsimp only [y]
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr he.le),← div_eq_inv_mul,← hDist]
      exact div_lt_div_of_pos_right hy he
    have hreal : 19/4*B.d/B.ε ≤ ‖y‖ := by
      dsimp only [y]
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr he.le),← div_eq_inv_mul,← hDist]
      exact div_le_div_of_nonneg_right hx' he.le
    have H := tube_phase_rate (fun t ht ↦ (h t ht).1) hw ht p.1 (hCore.trans_le hreal)
      (hy'.trans (div_lt_div_of_pos_right (by linarith) he)) hreal (hY t ht p.1 y hy'.le)
    rw [← hpt,gauge_inner (fun t ht ↦ (h t ht).1) ht p.1 hy']
    exact ⟨H.1,H.2.symm⟩
  · have H : 23/4*B.d/B.ε ≤ B.dist t x := by
      apply (div_le_iff₀ he).mpr
      rw [mul_comm (B.dist t x) B.ε,← dist_scale B he]
      linarith only [le_of_not_gt hy,hd]
    exact ⟨((h t ht).2.modulus x H).1,ite_eq_right hy⟩

theorem gauge_smooth {B : FilamentData} {K J : ℝ} {w : ℝ → ℝ} {P : ℕ}
    {μ : ℝ → ℝ² → ℝ → ℂ}
    (h : ∀ t ∈ Icc 0 B.T, IsTubeBackground w K P B μ t ∧ IsOuterBackground K B t)
    (hw : IsVortexProfile w) (hCore : B.r₁/2 < 19/4*B.d/B.ε)
    (hChart : JetBound 1 (tube (8*B.d) ×ˢ Icc 0 B.T) (fun p ↦ point B p.2 p.1.1 p.1.2) J)
    (hK : 1 ≤ K) {Y : ℝ³ → ℝ → ℝ³} (hYs : ContDiffOn ℝ ∞ (uncurry Y) (slab B.T))
    (hY : ∀ t ∈ Icc 0 B.T, ∀ s y, ‖y‖ ≤ 6*B.d/B.ε →
      HasDerivWithinAt (fun τ ↦ B.point τ s y) (Y (B.point t s y) t) (Icc 0 B.T) t) :
    ContDiffOn ℝ ∞ (uncurry (gauge B Y)) (slab B.T) := by
  rintro ⟨x,t⟩ hp
  have ht := hp.2
  have hT := (h t ht).1.toIsMovingTube
  obtain ⟨_,hT₀,he,hd⟩ := hT.positive
  let A : ℝ³ × ℝ →L[ℝ] ℝ³ × ℝ :=
    ((B.ε • ContinuousLinearMap.id ℝ ℝ³).comp (fst ℝ ℝ³ ℝ)).prod (snd ℝ ℝ³ ℝ)
  have hA : MapsTo A (slab B.T) (slab B.T) := fun q hq ↦ ⟨mem_univ _,hq.2⟩
  have hAt : Tendsto A (𝓝[slab B.T] (x,t)) (𝓝[slab B.T] (B.ε • x,t)) :=
    A.continuous.continuousWithinAt.tendsto_nhdsWithin hA
  by_cases hx : dist B t (B.ε • x) < 6*B.d
  · let f (s : ℝ) (z : ℝ²) (τ : ℝ) := axisRate B s (B.ε⁻¹ • z) τ
    have hper (τ : ℝ) (hτ : τ ∈ Icc 0 B.T) (z : ℝ²) (hz : ‖z‖ < 8*B.d) :
        Periodic (fun s ↦ f s z τ) B.L := by
      apply axisRate_periodic (fun τ hτ ↦ (h τ hτ).1) hτ
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr he.le),← div_eq_inv_mul]
      exact div_lt_div_of_pos_right hz he
    have hs := pull_smooth_at hT hK (fun τ hτ ↦ (h τ hτ).1.speed_mem) hChart
      (axisRate_smooth hT₀ he (h t ht).1.tubeSmooth.1) hper ht (hx.trans (by linarith))
    have hLocal := hAt.eventually (dist_below hT ht hx)
    have hEq : uncurry (gauge B Y) =ᶠ[𝓝[slab B.T] (x,t)] uncurry (pull B f) ∘ A := by
      filter_upwards [hLocal] with q hq
      exact ite_eq_left hq
    exact (hs.comp (x,t) A.contDiff.contDiffWithinAt hA).congr_of_eventuallyEq_of_mem hEq hp
  · have hNear : 19/4*B.d < dist B t (B.ε • x) := by linarith only [le_of_not_gt hx,hd]
    have hN := hAt.eventually (dist_above hT ht hNear)
    have hNear' : 19/4*B.d/B.ε ≤ B.dist t x := by
      apply (div_le_iff₀ he).mpr
      rw [mul_comm (B.dist t x) B.ε,← dist_scale B he]
      exact hNear.le
    have H := gauge_outer h hw hCore hY ht hNear'
    have hEq : uncurry (gauge B Y) =ᶠ[𝓝[slab B.T] (x,t)] uncurry (materialPhase B.T B.V Y) := by
      filter_upwards [hN,self_mem_nhdsWithin] with q hq hq'
      apply (gauge_outer h hw hCore hY hq'.2 _).2
      apply (div_le_iff₀ he).mpr
      rw [mul_comm (B.dist q.2 q.1) B.ε,← dist_scale B he]
      exact hq.le
    exact (material_smooth_at hT₀ hT.fieldSmooth hYs ht H.1).congr_of_eventuallyEq_of_mem hEq hp

end GPFilament.GaugeField
