/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.GaugeFieldAxis
import GPFilament.Linear.TerminalTubeTimeOps
import GPFilament.Linear.TerminalTubeSpatialOps
import GPFilament.Approximation.ModulationTime

/-! # The spatial and Eulerian time bounds near the filament -/

@[expose] public noncomputable section

open Set Metric Function Filter ContinuousLinearMap
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.GaugeField

open PhaseKernel TerminalTube

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²

private theorem partials {B : FilamentData} {w : ℝ → ℝ} {K : ℝ} {P : ℕ}
    {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ} (ht : t ∈ Icc 0 B.T)
    (h : IsTubeBackground w K P B μ t) (hLog : 1 ≤ |Real.log B.ε|)
    (hK : 1 ≤ K) {s : ℝ} {y : ℝ²} (hy : ‖y‖ < 8*B.d/B.ε) :
    |axisRate B s y t| ≤ K ∧
    ‖deriv (fun u ↦ axisRate B u y t) s‖ ≤ K ∧
    ‖fderiv ℝ (fun z ↦ axisRate B s z t) y‖ ≤
      K*B.ε*(2+|Real.log (8*B.d)|)*|Real.log B.ε| ∧
    |derivWithin (axisRate B s y) (Icc 0 B.T) t| ≤ B.ε^(-7/8:ℝ) := by
  have hT := h.positive.2.1
  have he := h.positive.2.2.1
  have hΘ := tube_reorder h.tubeSmooth.1
  have hJ (i k q : ℕ) := tubeJet_spatial_slice hT isOpen_ball
    (f := fun p z ↦ B.Θ p.1 z p.2) hΘ ht (mem_ball_zero_iff.mpr hy) i k q (s := s)
  have hr₁ := h.scales.2.1
  have hKn := zero_le_one.trans hK
  refine ⟨?_,?_,?_,?_⟩
  · have H := h.phaseRate 0 1 (by decide) (by decide) (by decide) s y (mem_ball_zero_iff.mpr hy)
    rw [hJ 0 0 1,norm_iteratedFDeriv_zero] at H
    simpa only [iteratedDeriv_zero,iteratedDerivWithin_one,ite_eq_left (le_rfl : 1 ≤ 1),axisRate,Real.norm_eq_abs] using H
  · have H := h.phaseRate 1 1 (by decide) (by decide) (by decide) s y (mem_ball_zero_iff.mpr hy)
    rw [hJ 0 1 1,norm_iteratedFDeriv_zero] at H
    simpa only [iteratedDeriv_one,iteratedDerivWithin_one,ite_eq_left (le_rfl : 1 ≤ 1),axisRate] using H
  · have H : K * B.ε * |Real.log B.ε| ≤ K*B.ε*(2+|Real.log (8*B.d)|)*|Real.log B.ε| := by
      have hh : 1 ≤ 2+|Real.log (8*B.d)| := by linarith [abs_nonneg (Real.log (8*B.d))]
      exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (mul_nonneg hKn he.le) hh)
        (abs_nonneg _))
    by_cases hy₁ : ‖y‖ ≤ 2*B.r₁
    · have hJ₀ := (le_max_right _ _).trans (h.coreJets 1 0 1 (by decide) (by decide) s y
        (mem_closedBall_zero_iff.mpr hy₁))
      rw [hJ 1 0 1,norm_iteratedFDeriv_one] at hJ₀
      have hh : ‖fderiv ℝ (fun z ↦ axisRate B s z t) y‖ ≤ K*B.ε*|Real.log B.ε| := by
        simpa [iteratedDerivWithin_one,axisRate] using hJ₀
      exact hh.trans H
    · have hy' : B.r₁ ≤ ‖y‖ := by linarith
      have hJ₀ := h.phaseJets 1 0 1 le_rfl (by decide) (by decide) s y hy' hy
      rw [hJ 1 0 1,norm_iteratedFDeriv_one] at hJ₀
      have hh : ‖fderiv ℝ (fun z ↦ axisRate B s z t) y‖ ≤ K*B.ε*(1+|Real.log (B.ε*‖y‖)|) := by
        simpa [iteratedDerivWithin_one,axisRate] using hJ₀
      have hLog₁ : Real.log B.ε ≤ Real.log (B.ε*‖y‖) :=
        Real.log_le_log he (le_mul_of_one_le_right he.le (hr₁.trans hy'))
      have hLog₂ : Real.log (B.ε*‖y‖) ≤ Real.log (8*B.d) :=
        Real.log_le_log (mul_pos he (zero_lt_one.trans_le (hr₁.trans hy')))
          (by simpa only [mul_comm] using ((lt_div_iff₀ he).mp hy).le)
      have hAbs : |Real.log (B.ε*‖y‖)| ≤ |Real.log B.ε|+|Real.log (8*B.d)| := by
        exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log B.ε),abs_nonneg (Real.log (8*B.d))],
          by linarith [le_abs_self (Real.log (8*B.d)),abs_nonneg (Real.log B.ε)]⟩
      have hFac : 1+|Real.log (B.ε*‖y‖)| ≤ (2+|Real.log (8*B.d)|)*|Real.log B.ε| := by
        nlinarith only [hAbs,hLog,mul_nonneg (abs_nonneg (Real.log (8*B.d))) (sub_nonneg.mpr hLog)]
      calc
        _ ≤ _ := hh
        _ ≤ _ := mul_le_mul_of_nonneg_left hFac (mul_nonneg hKn he.le)
        _ = _ := by ring
  · have H := h.phaseRate 0 2 (by decide) (by decide) (by decide) s y (mem_ball_zero_iff.mpr hy)
    rw [hJ 0 0 2,norm_iteratedFDeriv_zero] at H
    change |derivWithin (derivWithin (B.Θ s y) (Icc 0 B.T)) (Icc 0 B.T) t| ≤ _
    simpa [iteratedDerivWithin_succ (n := 1),iteratedDerivWithin_one,Real.norm_eq_abs] using H

set_option maxHeartbeats 850000 in
private theorem axis_model_gradient {B : FilamentData} {w : ℝ → ℝ} {K : ℝ} {P : ℕ}
    {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ} (ht : t ∈ Icc 0 B.T)
    (hB : IsTubeBackground w K P B μ t) (hLog : 1 ≤ |Real.log B.ε|) (hK : 1 ≤ K)
    (s : ℝ) {y : ℝ²} (hy : ‖y‖ < 6*B.d/B.ε) :
    let z := B.ε • y
    let a (p : Q) := axisRate B p.1 (B.ε⁻¹ • p.2) t
    ‖fderiv ℝ a (s,z)‖ ≤ K*(3+|Real.log (8*B.d)|)*|Real.log B.ε| := by
  intro z a
  obtain ⟨_,hT,he,hd⟩ := hB.positive
  have hy' : ‖y‖ < 8*B.d/B.ε := hy.trans (div_lt_div_of_pos_right (by linarith) he)
  obtain ⟨_,h1,h2,_⟩ := partials ht hB hLog hK (s := s) hy'
  have hz : ‖z‖ < 6*B.d := by
    rw [norm_smul,Real.norm_of_nonneg he.le]
    simpa only [mul_comm B.ε] using (lt_div_iff₀ he).mp hy
  have hz₈ : ‖z‖ < 8*B.d := hz.trans (by linarith)
  have hyz : B.ε⁻¹ • z = y := by simp [z,smul_smul,inv_mul_cancel₀ he.ne']
  have hAS := axisRate_smooth (B := B) hT he hB.tubeSmooth.1
  have hU : IsOpen (tube (8*B.d)) := isOpen_univ.prod isOpen_ball
  let F (p : Q) : Q × ℝ := (p,t)
  have hF : ContDiff ℝ ∞ F := contDiff_id.prodMk contDiff_const
  have hm : MapsTo F (tube (8*B.d)) (tube (8*B.d) ×ˢ Icc 0 B.T) :=
    fun p hp ↦ ⟨hp,ht⟩
  have hAS' : ContDiffOn ℝ ∞ a (tube (8*B.d)) := hAS.comp hF.contDiffOn hm
  have hpz : (s,z) ∈ tube (8*B.d) := ⟨mem_univ _,mem_ball_zero_iff.mpr hz₈⟩
  have hASp : ContDiffAt ℝ ∞ a (s,z) := (hAS' _ hpz).contDiffAt (hU.mem_nhds hpz)
  have hDerivA (u : Q) :
      fderiv ℝ a (s,z) u =
        u.1 • deriv (fun v ↦ axisRate B v y t) s + fderiv ℝ (fun v ↦ axisRate B s v t) y (B.ε⁻¹ • u.2) := by
    have dA := hASp.differentiableAt (by simp)
    have hS := (dA.hasFDerivAt.comp s (hasFDerivAt_prodMk_left s z)).hasDerivAt.deriv
    have hN := (dA.hasFDerivAt.comp z (hasFDerivAt_prodMk_right s z)).fderiv
    have hv : (fun v ↦ a (v,z)) = (fun v ↦ axisRate B v y t) := funext fun _ ↦ by simp only [a,hyz]
    change deriv (fun v ↦ a (v,z)) s = fderiv ℝ a (s,z) (1,0) at hS
    rw [hv] at hS
    let D : Set ℝ² := ball 0 (8*B.d/B.ε)
    let f (p : ℝ × ℝ) (v : ℝ²) := B.Θ p.1 v p.2
    have H := timeOp_smooth hT (D := D) isOpen_ball (f := f) (tube_reorder hB.tubeSmooth.1)
    have hmy : y ∈ D := mem_ball_zero_iff.mpr hy'
    let F (v : ℝ²) : (ℝ × ℝ) × ℝ² := ((s,t),v)
    have hF : ContDiff ℝ ∞ F := contDiff_const.prodMk contDiff_id
    have hm : MapsTo F D (ProfileUpdate.uSet (Icc 0 B.T) ×ˢ D) :=
      fun v hv ↦ ⟨⟨mem_univ _,ht⟩,hv⟩
    have hFs : ContDiffOn ℝ ∞ (fun v ↦ axisRate B s v t) D :=
      H.comp hF.contDiffOn hm
    have hn := ((hFs y hmy).contDiffAt (isOpen_ball.mem_nhds hmy)).differentiableAt (by simp)
    let L : ℝ² →L[ℝ] ℝ² := B.ε⁻¹ • ContinuousLinearMap.id ℝ ℝ²
    have HN₀ : HasFDerivAt (fun v ↦ axisRate B s v t)
        (fderiv ℝ (fun v ↦ axisRate B s v t) y) (L z) := by
      change HasFDerivAt _ _ (B.ε⁻¹ • z)
      rw [hyz]
      exact hn.hasFDerivAt
    have heN := (HN₀.comp z L.hasFDerivAt).fderiv
    change fderiv ℝ (fun v ↦ a (s,v)) z = _ at heN
    change fderiv ℝ (fun v ↦ a (s,v)) z = _ at hN
    have HN : fderiv ℝ a (s,z) (0,u.2) =
        fderiv ℝ (fun v ↦ axisRate B s v t) y (B.ε⁻¹ • u.2) :=
      DFunLike.congr_fun (hN.symm.trans heN) u.2
    have hu : u = u.1 • ((1,0) : Q)+(0,u.2) := by ext <;> simp
    calc
      _ = fderiv ℝ a (s,z) (u.1 • ((1,0) : Q)+(0,u.2)) := congrArg (fderiv ℝ a (s,z)) hu
      _ = _ := by rw [map_add,map_smul,← hS,HN]
  have hA : ‖fderiv ℝ a (s,z)‖ ≤ K*(3+|Real.log (8*B.d)|)*|Real.log B.ε| := by
    refine opNorm_le_bound _ (by positivity) fun u ↦ ?_
    rw [hDerivA]
    refine (norm_add_le ..).trans ?_
    have hN := (fderiv ℝ (fun v ↦ axisRate B s v t) y).le_opNorm (B.ε⁻¹ • u.2)
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr he.le)] at hN
    rw [norm_smul]
    calc
      _ ≤ ‖u‖*K + (K*B.ε*(2+|Real.log (8*B.d)|)*|Real.log B.ε|)*(B.ε⁻¹*‖u‖) :=
        add_le_add (mul_le_mul (norm_fst_le u) h1 (norm_nonneg _) (norm_nonneg _))
          (hN.trans (mul_le_mul h2 (by gcongr; exact norm_snd_le u) (by positivity) (by positivity)))
      _ = K*‖u‖ + K*(2+|Real.log (8*B.d)|)*|Real.log B.ε| *‖u‖ := by
        field_simp [he.ne']
      _ ≤ _ := by nlinarith only [mul_nonneg (mul_nonneg (zero_le_one.trans hK) (norm_nonneg u)) (sub_nonneg.mpr hLog)]
  exact hA

set_option maxHeartbeats 4500000 in
set_option maxSynthPendingDepth 10 in
theorem inner_gauge_bound {B : FilamentData} {w : ℝ → ℝ} {K : ℝ} {P : ℕ}
    {μ : ℝ → ℝ² → ℝ → ℂ} {θ : ℝ³ → ℝ → ℝ} {Y : ℝ³ → ℝ → ℝ³}
    (h : ∀ t ∈ Icc 0 B.T, IsTubeBackground w K P B μ t)
    (hLog : 1 ≤ |Real.log B.ε|) (hK : 1 ≤ K)
    (hθ : ContDiffOn ℝ ∞ (uncurry θ) (slab B.T))
    (hTheta : ∀ t ∈ Icc 0 B.T, ∀ s y, ‖y‖ < 6*B.d/B.ε →
      θ (B.point t s y) t = axisRate B s y t)
    (hY : ∀ t ∈ Icc 0 B.T, ∀ s y, ‖y‖ < 6*B.d/B.ε →
      HasDerivWithinAt (fun τ ↦ B.point τ s y) (Y (B.point t s y) t) (Icc 0 B.T) t)
    {t : ℝ} (ht : t ∈ Icc 0 B.T) (s : ℝ) {y : ℝ²} (hy : ‖y‖ < 6*B.d/B.ε) :
    let x := B.point t s y
    let C := K*(3+|Real.log (8*B.d)|)*inverseBound K
    |θ x t| ≤ K ∧ ‖fderiv ℝ (θ · t) x‖ ≤ C*B.ε*|Real.log B.ε| ∧
      |derivWithin (θ x) (Icc 0 B.T) t| ≤ B.ε^(-7/8:ℝ)+C*B.ε*|Real.log B.ε| *‖Y x t‖ := by
  intro x C
  have hB := h t ht
  obtain ⟨_,hT,he,hd⟩ := hB.positive
  have hy' : ‖y‖ < 8*B.d/B.ε := hy.trans (div_lt_div_of_pos_right (by linarith) he)
  obtain ⟨h0,h1,h2,hT2⟩ := partials ht hB hLog hK (s := s) hy'
  let z := B.ε • y
  let a (p : Q) := axisRate B p.1 (B.ε⁻¹ • p.2) t
  have hz : ‖z‖ < 6*B.d := by
    rw [norm_smul,Real.norm_of_nonneg he.le]
    simpa only [mul_comm B.ε] using (lt_div_iff₀ he).mp hy
  have hz₈ : ‖z‖ < 8*B.d := hz.trans (by linarith)
  have hA := axis_model_gradient ht hB hLog hK s hy
  have hxz : point B t s z = B.ε • x := point_scale B he t s y
  let X (p : Q) := point B t p.1 p.2
  have H := physical_tube hB.toIsMovingTube ht
  obtain ⟨e,heq,hInv⟩ := fiber_inverse H (by positivity) hK hB.speed_mem s hz₈
  have hX : HasFDerivAt X (e : Q →L[ℝ] ℝ³) (s,z) := by
    rw [← heq]
    exact (Exterior.tubePoint_smooth H.framed).differentiable (by simp) _ |>.hasFDerivAt
  have hComp : HasFDerivAt (fun q ↦ θ (B.ε⁻¹ • X q) t)
      ((fderiv ℝ (θ · t) x).comp (B.ε⁻¹ • (e : Q →L[ℝ] ℝ³))) (s,z) := by
    have hEq : B.ε⁻¹ • X (s,z) = x := by rw [show X (s,z) = _ from hxz,smul_smul,
      inv_mul_cancel₀ he.ne',one_smul]
    have HD : HasFDerivAt (θ · t) (fderiv ℝ (θ · t) x) (B.ε⁻¹ • X (s,z)) := by
      rw [hEq]
      exact ((ModulationTime.space_slice hθ ht).differentiable (by simp) x).hasFDerivAt
    have HScaled := hX.const_smul B.ε⁻¹
    change HasFDerivAt (fun q ↦ B.ε⁻¹ • X q) _ (s,z) at HScaled
    exact HD.comp (f := fun q ↦ B.ε⁻¹ • X q) (s,z) HScaled
  have hLoc : a =ᶠ[𝓝 (s,z)] fun q ↦ θ (B.ε⁻¹ • X q) t := by
    filter_upwards [(isOpen_univ.prod isOpen_ball : IsOpen (tube (6*B.d))).mem_nhds
      (show (s,z) ∈ tube (6*B.d) from ⟨mem_univ _,mem_ball_zero_iff.mpr hz⟩)] with q hq
    have Hq : ‖B.ε⁻¹ • q.2‖ < 6*B.d/B.ε := by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr he.le),← div_eq_inv_mul]
      exact div_lt_div_of_pos_right (mem_ball_zero_iff.mp hq.2) he
    have hPt := point_scale B he t q.1 (B.ε⁻¹ • q.2)
    rw [smul_smul,mul_inv_cancel₀ he.ne',one_smul] at hPt
    have hh : B.point t q.1 (B.ε⁻¹ • q.2) = B.ε⁻¹ • X q := by
      rw [show X q = _ from hPt,smul_smul,inv_mul_cancel₀ he.ne',one_smul]
    exact (hTheta t ht q.1 (B.ε⁻¹ • q.2) Hq).symm.trans (congrArg (θ · t) hh)
  have hDA := (hComp.congr_of_eventuallyEq hLoc).fderiv
  have hGrad : ‖fderiv ℝ (θ · t) x‖ ≤ C*B.ε*|Real.log B.ε| := by
    refine opNorm_le_bound _ (by dsimp [C,inverseBound]; positivity) fun u ↦ ?_
    have hv := DFunLike.congr_fun hDA (e.symm (B.ε • u))
    change _ = fderiv ℝ (θ · t) x (B.ε⁻¹ • e (e.symm (B.ε • u))) at hv
    rw [e.apply_symm_apply,smul_smul,inv_mul_cancel₀ he.ne',one_smul] at hv
    have H := (e.symm : ℝ³ →L[ℝ] Q).le_opNorm (B.ε • u)
    rw [norm_smul,Real.norm_of_nonneg he.le] at H
    refine (congrArg norm hv).symm.trans_le (((fderiv ℝ a (s,z)).le_opNorm _).trans ?_)
    calc
      _ ≤ (K*(3+|Real.log (8*B.d)|)*|Real.log B.ε|)*(inverseBound K*(B.ε*‖u‖)) :=
        mul_le_mul hA (H.trans (mul_le_mul_of_nonneg_right hInv (by positivity))) (norm_nonneg _)
          (by positivity)
      _ = _ := by dsimp [C]; ring
  refine ⟨?_,hGrad,?_⟩
  · rw [hTheta t ht s y hy]
    exact h0
  · have hDer := material_chain hT hθ ht (hY t ht s y hy)
    have hEq : EqOn (fun τ ↦ θ (B.point τ s y) τ) (axisRate B s y) (Icc 0 B.T) :=
      fun τ hτ ↦ hTheta τ hτ s y hy
    have hTime := (hDer.derivWithin (uniqueDiffOn_Icc hT t ht)).symm.trans
      (derivWithin_congr hEq (hEq ht))
    change derivWithin (θ x) (Icc 0 B.T) t + fderiv ℝ (θ · t) x (Y x t) = _ at hTime
    rw [eq_sub_of_add_eq hTime]
    refine (abs_sub _ _).trans (add_le_add hT2 ?_)
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ (θ · t) x).le_opNorm _).trans (mul_le_mul_of_nonneg_right hGrad (norm_nonneg _))

end GPFilament.GaugeField
