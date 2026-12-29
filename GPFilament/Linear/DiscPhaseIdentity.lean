/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.DiscPhasePolar

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Function
open scoped Real ContDiff InnerProductSpace Topology Matrix

namespace GPFilament

open EuclideanSpace DiscCoercivity DiscPhase

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace DiscPhase

theorem circle_deriv {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F) (r : ℝ) :
    HasDerivAt (fun s ↦ ∫ t in (0:ℝ)..2*π, F (s,t))
      (∫ t in (0:ℝ)..2*π, deriv (fun s ↦ F (s,t)) r) r := by
  let G (s t : ℝ) := fderiv ℝ F (s,t) (1,0)
  have hg (s t : ℝ) : HasDerivAt (fun a ↦ F (a,t)) (G s t) s :=
    (hF.differentiable (by simp) (s,t)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id' s).prodMk (hasDerivAt_const s t))
  have hc : Continuous G.uncurry := (hF.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcF (s : ℝ) : Continuous (fun t ↦ F (s,t)) := hF.continuous.comp (continuous_const.prodMk continuous_id)
  have hcG (s : ℝ) : Continuous (G s) := hc.comp (continuous_const.prodMk continuous_id)
  have hJ : Icc (r-1) (r+1) ∈ 𝓝 r := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc (r-1) (r+1) ×ˢ Icc 0 (2*π)) hc.continuousOn
  have H := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 2*π) (F := fun s t ↦ F (s,t)) (F' := G)
    (bound := fun _ ↦ B) hJ (.of_forall fun s ↦ (hcF s).aestronglyMeasurable)
    ((hcF r).intervalIntegrable _ _) (hcG r).aestronglyMeasurable
    (ae_of_all _ fun t ht s hs ↦ hB (s,t) ⟨hs,Ioc_subset_Icc_self (by
      rwa [uIoc_of_le Real.two_pi_pos.le] at ht)⟩) intervalIntegrable_const
    (ae_of_all _ fun t _ s _ ↦ hg s t)
  simpa only [(hg r _).deriv] using H.2

theorem phaseDensity_continuousAt {w : ℝ → ℝ} (hw : IsVortexProfile w) {z : ℝ² → ℂ}
    (hz : ContDiff ℝ 1 z) {y : ℝ²} (hy : y ≠ 0) :
    ContinuousAt (planarPhaseDensity w (planarQuotient w z)) y := by
  let U : Set ℝ² := {0}ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hQ : ContDiffOn ℝ 1 (planarQuotient w z) U := fun _ hx ↦
    (quotient_smoothAt hw (mem_compl_singleton_iff.mp hx) hz.contDiffAt).contDiffWithinAt
  have hD : ContinuousOn (fderiv ℝ (planarQuotient w z)) U := by
    refine (hQ.continuousOn_fderivWithin hU.uniqueDiffOn (by norm_num)).congr ?_
    exact fun x hx ↦ (fderivWithin_of_isOpen hU hx).symm
  have hNy := hU.mem_nhds (mem_compl_singleton_iff.mpr hy : y ∈ U)
  have hD' := hD.continuousAt hNy
  have hQ' := hQ.continuousOn.continuousAt hNy
  have hW : ContinuousAt (fun x : ℝ² ↦ w ‖x‖) y :=
    (hw.continuousOn.continuousAt (Ici_mem_nhds (norm_pos_iff.mpr hy))).comp continuous_norm.continuousAt
  have hJ : Continuous (fun x : ℝ² ↦ (!₂[-x 1,x 0] : ℝ²)) := by fun_prop
  have hG : ContinuousAt (planarGradSq (planarQuotient w z)) y := by
    unfold planarGradSq
    simp only [Fin.sum_univ_two]
    exact ((hD'.clm_apply continuousAt_const).norm.pow 2).add ((hD'.clm_apply continuousAt_const).norm.pow 2)
  have hT := ((Complex.continuous_re.continuousAt.comp (hD'.clm_apply hJ.continuousAt)).div
    (continuous_norm.continuousAt.pow 2) (pow_ne_zero _ (norm_ne_zero_iff.mpr hy)))
  have hI := Complex.continuous_im.continuousAt.comp hQ'
  exact (hW.pow 2).mul ((hG.sub ((continuousAt_const.mul hT).mul hI)).add
    ((continuousAt_const.mul (hW.pow 2)).mul (hI.pow 2)))

theorem phase_identity_global {w : ℝ → ℝ} (hw : IsVortexProfile w) {R p q : ℝ}
    (hp : 0 < p) (hpq : p < q) (hqR : q < R) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (ha₀ : ∀ r ≤ p, a r = 0) (ha₁ : ∀ r, q ≤ r → a r = 1) {z : ℝ² → ℂ} (hz : ContDiff ℝ 1 z) :
    discForm w R z = (∫ y in ball (0 : ℝ²) R, (1 - a ‖y‖) * planarFormDensity w z y)
      + (∫ y in ball (0 : ℝ²) R, a ‖y‖ * planarPhaseDensity w (planarQuotient w z) y)
      - ∫ y in ball (0 : ℝ²) R, deriv a ‖y‖ * (logDeriv w ‖y‖ * ‖z y‖ ^ 2) := by
  have hR : 0 < R := by linarith
  let F (y : ℝ²) := planarFormDensity w z y
  let P (y : ℝ²) := a ‖y‖ * planarPhaseDensity w (planarQuotient w z) y
  let D (y : ℝ²) := deriv a ‖y‖ * (logDeriv w ‖y‖ * ‖z y‖^2)
  let A (y : ℝ²) := a ‖y‖ * F y
  let J (rt : ℝ × ℝ) := a rt.1 * (rt.1 * logDeriv w rt.1 * ‖z (polar rt.1 rt.2)‖^2)
  have haz {r : ℝ} (hr : r < p) : a =ᶠ[𝓝 r] fun _ ↦ 0 := by
    filter_upwards [Iio_mem_nhds hr] with s hs using ha₀ s hs.le
  have hP : Continuous P := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y = 0
    · refine (show ContinuousAt (fun _ : ℝ² ↦ (0:ℝ)) y from continuousAt_const).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds (show ‖y‖ < p by simpa [hy])]
        with x hx
      simp [P,ha₀ _ hx.le]
    · exact (ha.continuous.comp continuous_norm).continuousAt.mul (phaseDensity_continuousAt hw hz hy)
  have hD : Continuous D := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y = 0
    · refine (show ContinuousAt (fun _ : ℝ² ↦ (0:ℝ)) y from continuousAt_const).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds (show ‖y‖ < p by simpa [hy])]
        with x hx
      simp [D,(haz hx).deriv_eq,deriv_const]
    · have hL := (hw.toGL.contDiffOn_logDeriv.contDiffAt
        (Ioi_mem_nhds (norm_pos_iff.mpr hy))).continuousAt.comp continuous_norm.continuousAt
      exact ((ha.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).continuous_deriv_one.comp continuous_norm).continuousAt.mul
        (hL.mul (hz.continuous.norm.pow 2).continuousAt)
  have hF : Continuous F := (densities_continuous hw hz).1
  have hA : Continuous A := (ha.continuous.comp continuous_norm).mul hF
  have hJ : ContDiff ℝ 1 J := by
    rw [contDiff_iff_contDiffAt]
    intro rt
    by_cases hr : rt.1 < p
    · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hr] with u hu
      simp [J,ha₀ _ hu.le]
    · have hr' : 0 < rt.1 := hp.trans_le (le_of_not_gt hr)
      have hL := ((hw.toGL.contDiffOn_logDeriv.contDiffAt (Ioi_mem_nhds hr')).of_le
        (show (1:ℕ∞ω) ≤ ∞ by simp)).comp rt contDiff_fst.contDiffAt
      have hN := ((hz.comp (contDiff_polarMap.of_le (by simp))).norm_sq ℝ).contDiffAt (x := rt)
      exact ((ha.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).comp contDiff_fst).contDiffAt.mul
        ((contDiff_fst.contDiffAt.mul hL).mul hN)
  have hj (r : ℝ) (hr : 0 < r) (t : ℝ) :
      r*A (polar r t) = r*P (polar r t) - r*D (polar r t) +
        deriv (fun s ↦ J (s,t)) r +
        (a r * (2/r)) * deriv (fun s ↦ (slice z (r,s)).re * (slice z (r,s)).im) t := by
    have H := phaseDensity_flux hw hz hr t
    have hl := ((hw.toGL.contDiffOn_logDeriv.contDiffAt (Ioi_mem_nhds hr)).differentiableAt (by simp)).hasDerivAt
    have hZ : ContDiff ℝ 1 (fun s ↦ ‖z (polar s t)‖^2) :=
      (hz.comp ((contDiff_polarMap.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).comp (contDiff_id.prodMk contDiff_const))).norm_sq ℝ
    have hG := ((hasDerivAt_id' r).fun_mul hl).fun_mul (hZ.differentiable (by simp) r).hasDerivAt
    have hprod : deriv (fun s ↦ J (s,t)) r =
        deriv a r * (r * logDeriv w r * ‖z (polar r t)‖^2) +
        a r * deriv (fun s ↦ s * logDeriv w s * ‖z (polar s t)‖^2) r := by
      have hgd : deriv (fun s ↦ s * logDeriv w s * ‖z (polar s t)‖^2) r = _ := hG.deriv
      rw [hgd]
      exact (((ha.differentiable (by simp) r).hasDerivAt).fun_mul hG).deriv
    simp only [A,P,D,norm_polar_of_pos hr,hprod]
    dsimp [F]
    linear_combination a r * H
  have hJr (r t : ℝ) : HasDerivAt (fun s ↦ J (s,t)) (fderiv ℝ J (r,t) (1,0)) r := by
    exact (hJ.differentiable (by simp) (r,t)).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id' r).prodMk (hasDerivAt_const r t))
  have hJrc : Continuous (fun rt : ℝ × ℝ ↦ fderiv ℝ J rt (1,0)) :=
    (hJ.continuous_fderiv (by simp)).clm_apply continuous_const
  let I (r : ℝ) := ∫ t in (0:ℝ)..2*π, J (r,t)
  have hI (r : ℝ) : HasDerivAt I (∫ t in (0:ℝ)..2*π, deriv (fun s ↦ J (s,t)) r) r :=
    circle_deriv hJ r
  have hcI : Continuous (deriv I) := by
    have H : deriv I = fun r ↦ ∫ t in (0:ℝ)..2*π, fderiv ℝ J (r,t) (1,0) := by
      funext r
      rw [(hI r).deriv]
      simp_rw [(hJr r _).deriv]
    rw [H]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hJrc _ _
  have hang (r : ℝ) : (∫ t in (0:ℝ)..2*π, deriv
      (fun s ↦ (slice z (r,s)).re * (slice z (r,s)).im) t) = 0 := by
    have H : ContDiff ℝ 1 (fun s ↦ (slice z (r,s)).re * (slice z (r,s)).im) := by
      have hZ := (slice_smooth hz).comp (contDiff_const.prodMk contDiff_id :
        ContDiff ℝ 1 (fun s : ℝ ↦ (r,s)))
      exact (Complex.reCLM.contDiff.comp hZ).mul (Complex.imCLM.contDiff.comp hZ)
    rw [intervalIntegral.integral_deriv_eq_sub (fun t _ ↦ H.differentiable (by simp) t)
      (H.continuous_deriv_one.intervalIntegrable _ _)]
    simp only [show slice z (r,2*π) = slice z (r,0) from by simpa only [zero_add] using slice_periodic z r 0,sub_self]
  have hrow (r : ℝ) (hr : 0 < r) :
      r * (∫ t in (0:ℝ)..2*π, A (polar r t)) =
        r * (∫ t in (0:ℝ)..2*π, P (polar r t)) -
        r * (∫ t in (0:ℝ)..2*π, D (polar r t)) + deriv I r := by
    have hi (f : ℝ² → ℝ) (hf : Continuous f) :
        IntervalIntegrable (fun t ↦ r*f (polar r t)) volume 0 (2*π) :=
      (continuous_const.mul (hf.comp (continuous_polar_angle r))).intervalIntegrable _ _
    have hj' : IntervalIntegrable (fun t ↦ deriv (fun s ↦ J (s,t)) r) volume 0 (2*π) := by
      simp_rw [(hJr r _).deriv]
      exact (hJrc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have ht : IntervalIntegrable (fun t ↦ (a r*(2/r))*deriv
        (fun s ↦ (slice z (r,s)).re * (slice z (r,s)).im) t) volume 0 (2*π) := by
      have hZ := (slice_smooth hz).comp (contDiff_const.prodMk contDiff_id :
        ContDiff ℝ 1 (fun s : ℝ ↦ (r,s)))
      have H := ((Complex.reCLM.contDiff.comp hZ).mul (Complex.imCLM.contDiff.comp hZ)).continuous_deriv_one
      exact (H.const_mul _).intervalIntegrable _ _
    rw [← intervalIntegral.integral_const_mul]
    simp_rw [hj r hr]
    rw [intervalIntegral.integral_add (((hi _ hP).sub (hi _ hD)).add hj') ht,
      intervalIntegral.integral_add ((hi _ hP).sub (hi _ hD)) hj',
      intervalIntegral.integral_sub (hi _ hP) (hi _ hD),intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,hang,mul_zero,add_zero,(hI r).deriv]
  have hAint : (∫ y in ball 0 R, A y) = (∫ y in ball 0 R, P y) -
      (∫ y in ball 0 R, D y) + I R := by
    simp only [integral_ball hR.le (continuous_integrable_ball hA R),
      integral_ball hR.le (continuous_integrable_ball hP R),
      integral_ball hR.le (continuous_integrable_ball hD R)]
    have hrowI (f : ℝ² → ℝ) (hf : Continuous f) : Continuous (fun r ↦ r * ∫ t in (0:ℝ)..2*π, f (polar r t)) := by
      have hh : Continuous (fun rt : ℝ × ℝ ↦ f (polar rt.1 rt.2)) := hf.comp continuous_polar
      exact continuous_id.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hh _ _)
    have hP' := (hrowI _ hP).intervalIntegrable (μ := volume) 0 R
    have hD' := (hrowI _ hD).intervalIntegrable (μ := volume) 0 R
    have hZ : I 0 = 0 := by simp [I,J]
    have hFTC := intervalIntegral.integral_deriv_eq_sub (fun r _ ↦ (hI r).differentiableAt)
      (hcI.intervalIntegrable 0 R)
    rw [hZ,sub_zero] at hFTC
    rw [← hFTC,← intervalIntegral.integral_sub hP' hD',
      ← intervalIntegral.integral_add (hP'.sub hD') (hcI.intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr_Ioo_of_le hR.le fun r hr ↦ hrow r hr.1
  have hIR : I R = logDeriv w R * (R * ∫ t in (0:ℝ)..2*π, ‖z (polar R t)‖^2) := by
    simp only [I,J,ha₁ R hqR.le,one_mul,intervalIntegral.integral_const_mul]
    ring
  have hsplit : (∫ y in ball 0 R, F y) =
      (∫ y in ball 0 R, (1-a ‖y‖)*F y) + ∫ y in ball 0 R, A y := by
    have hc : Continuous (fun y : ℝ² ↦ (1-a ‖y‖)*F y) :=
      (continuous_const.sub (ha.continuous.comp continuous_norm)).mul hF
    rw [← integral_add (continuous_integrable_ball hc R) (continuous_integrable_ball hA R)]
    exact setIntegral_congr_fun isOpen_ball.measurableSet fun y _ ↦ by dsimp [A]; ring
  unfold discForm
  change (∫ y in ball 0 R, F y) - _ = _
  rw [hsplit,hAint,hIR]
  dsimp [F,P,D]
  ring

end DiscPhase
end GPFilament
