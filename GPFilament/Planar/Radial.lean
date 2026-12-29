/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.Core
public import GPFilament.Planar.CoreEstimate
public import GPFilament.Planar.RadialWeights
public import GPFilament.Planar.ZeroMassive
import GLSolvability.Proof.ModeZero.Solvability
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # The purely imaginary radial inverse -/

@[expose] public section

open MeasureTheory Set Asymptotics Filter Function Metric
open scoped ContDiff Topology InnerProductSpace NNReal ENNReal

set_option autoImplicit false

noncomputable section

namespace GPFilament

open GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

private theorem hasDerivAt_pair {f : ℝ → ℝ} {a r : ℝ} (hf : HasDerivAt f a r) :
    HasDerivAt (fun s => (!₂[0, f s] : ℝ²)) (!₂[0, a] : ℝ²) r := by
  let L : ℝ →L[ℝ] ℝ² :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  have hL s : L s = (!₂[0, s] : ℝ²) := by
    ext i
    fin_cases i <;> simp [L]
  have h := L.hasFDerivAt.comp_hasDerivAt r hf
  simpa only [Function.comp_def, hL] using h

private theorem imagPair_solution {w f v v' : ℝ → ℝ}
    (h : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt v (v' r) r ∧
      HasDerivAt v' (f r + 2 * w r ^ 2 * v r - (r⁻¹ + 2 * (deriv w r / w r)) * v' r) r) :
    IsModeSolution w 0 1 (Ioi 0) (fun r => !₂[0, f r]) (fun r => !₂[0, v r]) (fun r => !₂[0, v' r]) := by
  intro r hr
  refine ⟨hasDerivAt_pair (h r hr).1, (hasDerivAt_pair (h r hr).2).congr_deriv ?_⟩
  ext i
  fin_cases i <;> simp [modeCoupling_apply]
  field_simp [(mem_Ioi.mp hr).ne']
  ring

private theorem norm_pair (t : ℝ) : ‖(!₂[0, t] : ℝ²)‖ = |t| := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private theorem locallyHolder_of_smooth {h : ℝ² → ℂ} (hh : ContDiff ℝ ∞ h) :
    LocallyHolder h := by
  refine ⟨1 / 2, by norm_num, by norm_num, fun K hK => ?_⟩
  obtain ⟨R, hR, hsub⟩ := hK.isBounded.exists_pos_norm_lt
  obtain ⟨L, hL⟩ : ∃ L : ℝ≥0, LipschitzOnWith L h (closedBall 0 R) := by
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℝ²) R).exists_bound_of_continuousOn
      (hh.continuous_fderiv (by simp)).continuousOn
    let L : ℝ≥0 := ⟨max B 0, le_max_right ..⟩
    refine ⟨L, (convex_closedBall 0 R).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x _ => hh.differentiable (by simp) x) fun x hx => ?_⟩
    exact (hB x hx).trans (le_max_left ..)
  let D : ℝ≥0 := ⟨2 * R, by positivity⟩
  have hKd : ∀ x ∈ closedBall (0 : ℝ²) R, ∀ y ∈ closedBall (0 : ℝ²) R, edist x y ≤ D := by
    intro x hx y hy
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by
      change dist x y ≤ 2 * R
      linarith [dist_triangle_right x y (0 : ℝ²), mem_closedBall.mp hx, mem_closedBall.mp hy])
  exact ⟨_, ((holderOnWith_one.mpr hL).of_le hKd (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)).mono
    (fun x hx => mem_closedBall_zero_iff.mpr (hsub x hx).le)⟩

private theorem psi_of_imaginary_radial {w : ℝ → ℝ} (hw : IsVortexProfile w)
    {h : ℝ² → ℂ} {g : ℝ → ℝ}
    (he : ∀ y, h y = Complex.I * GLSolvability.vortex w y * (Complex.I * g ‖y‖))
    {x : ℝ²} (hx : x ≠ 0) : psi w h x = Complex.I * g ‖x‖ := by
  rw [psi, he, mul_div_cancel_left₀ _ (mul_ne_zero Complex.I_ne_zero (hw.toGL.vortex_ne_zero hx))]

/-- The order-zero estimate in the purely imaginary radial case. -/
theorem radial_green_zero {w : ℝ → ℝ} (hw : IsVortexProfile w) (q : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ² → ℂ} {g : ℝ → ℝ} {A : ℝ}, ContDiff ℝ ∞ h → HasCompactSupport h →
      (∀ y, h y = Complex.I * GLSolvability.vortex w y * (Complex.I * g ‖y‖)) →
      HasOrder w 0 A 0 q 0 h →
      ∃ (φ : ℝ² → ℂ) (g' : ℝ → ℝ), ContDiff ℝ ∞ φ ∧ (∀ y, linearizedOp w φ y = h y) ∧
        HasLowGrowth w φ ∧ (∀ y, φ y = Complex.I * GLSolvability.vortex w y * (Complex.I * g' ‖y‖)) ∧
        HasOrder w 0 (C * A) 0 q 0 φ ∧ (∀ r > 0, radialMassive w g' r = g r) := by
  obtain ⟨c, _, hc, hcw⟩ := hw.toGL.exists_bound_min
  obtain ⟨D, _, hzero⟩ := hw.toGL.exists_modeZero_imag_solution
  obtain ⟨B, hB, hmassive⟩ := zero_massive_estimate hw q
  let E := max (2 / c) (max 1 (2 ^ q))
  let S := max 1 ((6 : ℝ) ^ q)
  let C := B * E * S
  have hE : 1 ≤ E := (le_max_left 1 _).trans (le_max_right _ _)
  have hS : 1 ≤ S := le_max_left ..
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg hB (zero_le_one.trans hE)) (zero_le_one.trans hS)
  refine ⟨C, hC, fun {h g A} hh hhc he ho => ?_⟩
  have hA : 0 ≤ A := (norm_nonneg _).trans (ho.core 0 le_rfl 0 (by norm_num))
  have hEA := mul_nonneg (zero_le_one.trans hE) hA
  have hp (r : ℝ) : ‖EuclideanSpace.polar r 0‖ = |r| := EuclideanSpace.norm_polar r 0
  have hpn r (hr : 0 < r) : EuclideanSpace.polar r 0 ≠ 0 := by
    rw [← norm_pos_iff, hp, abs_of_pos hr]
    exact hr
  have hg (r : ℝ) (hr : 0 < r) : g r = (psi w h (EuclideanSpace.polar r 0)).im := by
    rw [psi_of_imaginary_radial hw he (hpn r hr), hp, abs_of_pos hr]
    simp
  have hgc : ContinuousOn g (Ioi 0) := by
    let p r := EuclideanSpace.polar r 0
    have hpcont : Continuous p := by unfold p EuclideanSpace.polar; fun_prop
    have hW := hw.toGL.contDiff_vortex.continuous
    have heq : EqOn g (fun r => (h (p r) / (Complex.I * GLSolvability.vortex w (p r))).im) (Ioi 0) :=
      fun r hr => hg r hr
    refine ContinuousOn.congr (f := fun r => (h (p r) / (Complex.I * GLSolvability.vortex w (p r))).im)
      ?_ heq
    exact Complex.continuous_im.comp_continuousOn
      ((hh.continuous.comp hpcont).continuousOn.div
        (continuous_const.mul (hW.comp hpcont)).continuousOn
        (fun r hr => mul_ne_zero Complex.I_ne_zero (hw.toGL.vortex_ne_zero (hpn r hr))))
  have hgl r (hr : 1 ≤ r) : |g r| ≤ A * r ^ q := by
    have hr₀ := zero_lt_one.trans_le hr
    have hb := ho.amplitude 0 le_rfl (EuclideanSpace.polar r 0) (by rwa [hp, abs_of_pos hr₀])
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, ← hg r hr₀, hp, abs_of_pos hr₀,
      Nat.cast_zero, sub_zero, pow_zero, mul_one] at hb
  have hgs r (hr : r ∈ Ioc (0 : ℝ) 2) : |g r| ≤ E * A / r := by
    have ep := hp r
    rw [abs_of_pos hr.1] at ep
    have hhcore := ho.core 0 le_rfl (EuclideanSpace.polar r 0) (by rw [ep]; linarith [hr.2])
    rw [norm_iteratedFDeriv_zero, he, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul,
      Complex.norm_real, hw.toGL.norm_vortex_eq (hpn r hr.1), ep] at hhcore
    have hwmin : c * r ≤ 2 * w r := by
      have hh := (hcw r hr.1).1
      rcases le_total r 1 with h | h
      · rw [min_eq_left h] at hh
        linarith [hw.pos hr.1]
      · rw [min_eq_right h] at hh
        nlinarith [mul_le_mul_of_nonneg_left hr.2 hc.le]
    have hdiv : |g r| ≤ (2 / c) * A / r := by
      rw [Real.norm_eq_abs] at hhcore
      rw [le_div_iff₀ hr.1, div_mul_eq_mul_div, le_div_iff₀ hc]
      nlinarith [mul_le_mul_of_nonneg_right hwmin (abs_nonneg (g r))]
    exact hdiv.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ..) hA) hr.1.le)
  obtain ⟨R, hR, hRbound⟩ := hhc.isBounded.exists_pos_norm_lt
  have hsup r (hr : R ≤ r) : g r = 0 := by
    have hr₀ := hR.trans_le hr
    rw [hg r hr₀]
    have hh₀ : h (EuclideanSpace.polar r 0) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hx
      have h := hRbound _ hx
      rw [hp, abs_of_pos hr₀] at h
      exact (not_lt_of_ge hr) h
    simp [psi, hh₀]
  have hgb : ∃ M : ℝ, ∀ r, 2 ≤ r → |g r| ≤ M := by
    refine ⟨A * max (2 ^ q) ((max R 2) ^ q), fun r hr => ?_⟩
    by_cases h : R ≤ r
    · rw [hsup r h, abs_zero]
      positivity
    · refine (hgl r (one_le_two.trans hr)).trans (mul_le_mul_of_nonneg_left ?_ hA)
      rcases le_total 0 q with hq | hq
      · exact (Real.rpow_le_rpow (by linarith) ((le_of_not_ge h).trans (le_max_left ..)) hq).trans (le_max_right ..)
      · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hr hq).trans (le_max_left ..)
  obtain ⟨M, hM⟩ := hgb
  obtain ⟨v, v', hv, hvb⟩ := hzero g (max (E * A) M) hgc
    (fun r hr => (hgs r hr).trans (div_le_div_of_nonneg_right (le_max_left ..) hr.1.le))
    (fun r hr => (hM r hr).trans (le_max_right ..))
  let f : ℝ → ℝ² := fun r => !₂[0, g r]
  let u : ℝ → ℝ² := fun r => !₂[0, v r]
  let u' : ℝ → ℝ² := fun r => !₂[0, v' r]
  have hfc : ContinuousOn f (Ioi 0) := by
    have hp : ContinuousOn (fun r => ![(0 : ℝ), g r]) (Ioi 0) := by
      refine continuousOn_pi.mpr fun i => ?_
      fin_cases i
      · exact continuousOn_const
      · exact hgc
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn hp
  have hsol : IsModeSolution w 0 1 (Ioi 0) f u u' := imagPair_solution hv
  have hf : IsModeSource 0 q (E * A) f := by
    refine ⟨hfc, fun r hr => ?_, fun r hr => ?_, ⟨R, fun r hr => ?_⟩⟩
    · exact (norm_pair (g r)).le.trans (hgs r ⟨hr.1, hr.2.trans one_le_two⟩)
    · refine ⟨by simp [f]; positivity, ?_⟩
      change |g r| ≤ E * A * r ^ q
      exact (hgl r hr).trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left hA hE) (Real.rpow_nonneg (by linarith) _))
    · simp [f, hsup r hr]
  have hu : IsRegularMode w 0 1 f u u' := by
    let V := D * max (E * A) M
    have hV : 0 ≤ V := (abs_nonneg _).trans (hvb 1 one_pos).1
    refine ⟨hsol, IsBigO.of_bound V ?_, IsBigO.of_bound V ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr
      rw [norm_inv, Real.norm_of_nonneg hr.1.le]
      exact ((norm_pair (v r)).le.trans (hvb r hr.1).1).trans
        (le_mul_of_one_le_right hV (one_le_inv₀ hr.1 |>.mpr hr.2.le))
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
      rw [Real.norm_of_nonneg (zero_le_one.trans hr)]
      exact ((norm_pair (v r)).le.trans (hvb r (zero_lt_one.trans_le hr)).1).trans (le_mul_of_one_le_right hV hr)
  have hdec r (hr : 0 < r) : |v r| ≤ B * (E * A) * (1 + r) ^ q := hmassive hf hu r hr
  let Φ y := Complex.I * GLSolvability.vortex w y * (Complex.I * v ‖y‖)
  have hF (y : ℝ²) (hy : y ≠ 0) : ContDiffAt ℝ 2 Φ y ∧ linearizedOp w Φ y = h y := by
    have h := linearizedOp_iW_modeZeroLift hw.toGL isOpen_Ioi subset_rfl hfc hsol (norm_pos_iff.mpr hy)
    simpa [modeZeroLift, modeZeroProfile, f, u, Φ, he y, mul_comm (Complex.I)] using h
  have hFb : ∃ N : ℝ, ∀ y ∈ ball (0 : ℝ²) 1 \ {0}, ‖Φ y‖ ≤ N := by
    refine ⟨D * max (E * A) M, fun y hy => ?_⟩
    have hy₀ : y ≠ 0 := hy.2
    have hl := hw.lt_one (norm_pos_iff.mpr hy₀)
    rw [show ‖Φ y‖ = w ‖y‖ * |v ‖y‖| by
      simp [Φ, hw.toGL.norm_vortex_eq hy₀, Real.norm_eq_abs]]
    exact (mul_le_of_le_one_left (abs_nonneg _) hl.le).trans (hvb _ (norm_pos_iff.mpr hy₀)).1
  obtain ⟨d, hφ₂, hL⟩ := linearizedOp_removable_origin_of_locallyHolder hw.toGL
    (fun y hy => (hF y hy).1) ⟨1, one_pos, hFb⟩ (locallyHolder_of_smooth hh) (fun y hy => (hF y hy).2)
  let φ := Function.update Φ 0 d
  have hφ₀ : φ 0 = 0 := by
    have hlim : Tendsto φ (𝓝[≠] (0 : ℝ²)) (𝓝 0) := by
      have hVortex := hw.toGL.contDiff_vortex.continuous.continuousAt (x := (0 : ℝ²)).tendsto
      rw [show GLSolvability.vortex w (0 : ℝ²) = 0 by simp [GLSolvability.vortex]] at hVortex
      have hφnorm : Tendsto (fun y => ‖φ y‖) (𝓝[≠] (0 : ℝ²)) (𝓝 0) := by
        refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
          (by simpa using (hVortex.norm.mono_left nhdsWithin_le_nhds).mul_const (D * max (E * A) M))
        filter_upwards [self_mem_nhdsWithin] with y hy
        have hy₀ := mem_compl_singleton_iff.mp hy
        rw [show φ y = Φ y from update_of_ne hy₀ _ _, show ‖Φ y‖ =
          ‖GLSolvability.vortex w y‖ * |v ‖y‖| by simp [Φ, Real.norm_eq_abs]]
        exact mul_le_mul_of_nonneg_left (hvb _ (norm_pos_iff.mpr hy₀)).1 (norm_nonneg _)
      exact tendsto_zero_iff_norm_tendsto_zero.mpr hφnorm
    exact tendsto_nhds_unique (hφ₂.continuous.continuousAt (x := (0 : ℝ²)).continuousWithinAt) hlim
  have heφ y : φ y = Φ y := by
    by_cases hy : y = 0
    · simp [hy, hφ₀, Φ, GLSolvability.vortex]
    · exact update_of_ne hy _ _
  have hφ := contDiff_of_linearizedOp hw hφ₂ hh hL
  have hψ y (hy : y ≠ 0) : psi w φ y = Complex.I * v ‖y‖ := psi_of_imaginary_radial hw heφ hy
  have hlow : HasLowGrowth w φ := by
    refine ⟨D * max (E * A) M, fun y hy => ?_⟩
    have hy₀ := zero_lt_one.trans_le hy
    rw [hψ y (norm_pos_iff.mp hy₀)]
    simpa using And.intro (mul_nonneg (show 0 ≤ D * max (E * A) M from
      (abs_nonneg _).trans (hvb _ hy₀).1) hy₀.le) (hvb _ hy₀).1
  have hvEq r (hr : 0 < r) : radialMassive w v r = g r := by
    have h₁ : deriv v =ᶠ[𝓝 r] v' := by
      filter_upwards [Ioi_mem_nhds hr] with t ht using (hv t ht).1.deriv
    rw [radialMassive, (hv r hr).1.deriv, h₁.deriv_eq, (hv r hr).2.deriv, radialDrift]
    ring
  refine ⟨φ, v, hφ, hL, hlow, heφ, ⟨?_, ?_, ?_⟩, hvEq⟩
  · intro j hj y hyball
    rw [Nat.le_zero.mp hj, norm_iteratedFDeriv_zero]
    by_cases hy : y = 0
    · rw [hy, hφ₀, norm_zero]
      positivity
    · rw [heφ, show ‖Φ y‖ = w ‖y‖ * |v ‖y‖| by
        simp [Φ, Real.norm_eq_abs, hw.toGL.norm_vortex_eq hy]]
      have hnorm := norm_pos_iff.mpr hy
      have hweight : (1 + ‖y‖) ^ q ≤ S := by
        by_cases hq : 0 ≤ q
        · exact (Real.rpow_le_rpow (by positivity) (show 1 + ‖y‖ ≤ 6 by linarith) hq).trans (le_max_right ..)
        · exact (Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1)
            (le_add_of_nonneg_right (norm_nonneg y)) (le_of_not_ge hq)).trans
              (by simpa only [Real.one_rpow] using hS)
      calc
        _ ≤ |v ‖y‖| := mul_le_of_le_one_left (abs_nonneg _) (hw.lt_one hnorm).le
        _ ≤ _ := (hdec ‖y‖ hnorm).trans
          ((mul_le_mul_of_nonneg_left hweight (mul_nonneg hB hEA)).trans_eq (by unfold C; ring))
  · intro j hj y hy
    rw [Nat.le_zero.mp hj, norm_iteratedFDeriv_zero, hψ y (norm_pos_iff.mp (zero_lt_one.trans_le hy))]
    simp
    positivity
  · intro j hj y hy
    rw [Nat.le_zero.mp hj, norm_iteratedFDeriv_zero]
    have hy₀ := zero_lt_one.trans_le hy
    have hb := hdec ‖y‖ hy₀
    rw [hψ y (norm_pos_iff.mp hy₀)]
    simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero, Complex.I_im, Complex.ofReal_re,
      one_mul, zero_add, Real.norm_eq_abs, Nat.cast_zero, sub_zero, pow_zero, mul_one]
    have hweight : (1 + ‖y‖) ^ q ≤ S * ‖y‖ ^ q := by
      by_cases hq : 0 ≤ q
      · have hb := Real.rpow_le_rpow (by positivity : 0 ≤ 1 + ‖y‖)
          (show 1 + ‖y‖ ≤ 6 * ‖y‖ by linarith) hq
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 6) hy₀.le] at hb
        exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg hy₀.le _))
      · exact (Real.rpow_le_rpow_of_nonpos hy₀ (by linarith : ‖y‖ ≤ 1 + ‖y‖) (le_of_not_ge hq)).trans
          (le_mul_of_one_le_left (Real.rpow_nonneg hy₀.le _) hS)
    exact hb.trans ((mul_le_mul_of_nonneg_left hweight (mul_nonneg hB hEA)).trans_eq (by unfold C; ring))

private theorem imaginary_radial_order {w g : ℝ → ℝ} (hw : IsVortexProfile w) {h : ℝ² → ℂ}
    (hh : ContDiff ℝ ∞ h) (he : ∀ y, h y = Complex.I * GLSolvability.vortex w y * (Complex.I * g ‖y‖))
    {n : ℕ} {A a b : ℝ} (ho : HasOrder w n A a b 0 h) :
    ContDiffOn ℝ ∞ g (Ioi 0) ∧ HasRadialOrder n A b g := by
  let e := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let L : ℝ →L[ℝ] ℝ² := (ContinuousLinearMap.id ℝ ℝ).smulRight e
  have hn : ‖e‖ = 1 := by simp [e]
  have hnL r : ‖L r‖ = |r| := by
    change ‖r • e‖ = _
    rw [norm_smul, hn, Real.norm_eq_abs, mul_one]
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => by
    rw [hnL, one_mul, Real.norm_eq_abs]
  let F y := (psi w h y).im
  have hF : ContDiffOn ℝ ∞ F {0}ᶜ := Complex.imCLM.contDiff.comp_contDiffOn
    (contDiffOn_psi_smooth hw hh)
  have hs : ∀ r > 0, L r ∈ ({0}ᶜ : Set ℝ²) := fun r hr =>
    mem_compl_singleton_iff.mpr (norm_pos_iff.mp (by rwa [hnL, abs_of_pos hr]))
  have hEq : EqOn g (F ∘ L) (Ioi 0) := by
    intro r hr
    have hr' : 0 < r := hr
    change g r = (psi w h (L r)).im
    rw [psi_of_imaginary_radial hw he (mem_compl_singleton_iff.mp (hs r hr)), hnL, abs_of_pos hr']
    simp
  refine ⟨(hF.comp_continuousLinearMap L |>.mono (fun r hr => hs r hr)).congr hEq, ?_⟩
  intro j hj r hr
  have hr₀ := zero_lt_one.trans_le hr
  have he' : g =ᶠ[𝓝 r] F ∘ L := hEq.eventuallyEq_of_mem (Ioi_mem_nhds hr₀)
  have hFj : ContDiffOn ℝ j F {0}ᶜ := hF.of_le (by simp)
  have hb := norm_iteratedFDeriv_comp_linear_le (isClosed_singleton.isOpen_compl) hFj L (hs r hr₀)
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, ← he'.iteratedDeriv_eq] at hb
  have hb' := ho.amplitude j hj (L r) (by rwa [hnL, abs_of_pos hr₀])
  rw [hnL, abs_of_pos hr₀, pow_zero, mul_one] at hb'
  exact hb.trans ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)).trans hb')

/-- I5: an imaginary radial source admits a smooth radial inverse of the same order. -/
theorem radial_green {w : ℝ → ℝ} (hw : IsVortexProfile w) (q : ℝ) (m : ℕ) :
    ∃ C : ℝ, ∀ {h : ℝ² → ℂ} {g : ℝ → ℝ} {A : ℝ}, ContDiff ℝ ∞ h → HasCompactSupport h →
      (∀ y, h y = Complex.I * GLSolvability.vortex w y * (Complex.I * g ‖y‖)) →
      HasOrder w (4 * m + 20) A 0 q 0 h →
      ∃ (φ : ℝ² → ℂ) (g' : ℝ → ℝ), ContDiff ℝ ∞ φ ∧ (∀ y, linearizedOp w φ y = h y) ∧
        HasLowGrowth w φ ∧ (∀ y, φ y = Complex.I * GLSolvability.vortex w y * (Complex.I * g' ‖y‖)) ∧
          HasOrder w m (C * A) 0 q 0 φ := by
  obtain ⟨B, hB, hzero⟩ := radial_green_zero hw q
  obtain ⟨D, hD, hradial⟩ := exists_radial_derivative_orders hw m q
  obtain ⟨K, hK, hcore⟩ := exists_core_derivative_bound (contDiff_linearizedPotential hw) m 5
  obtain ⟨P, hP, hsource⟩ := exists_hasOrder_core_extension hw 0 q m (5 + m)
  choose Q hQ hcartesian using fun j : Fin (m + 1) => exists_radial_to_cartesian_bound (j : ℕ)
  let Q₀ := ∑ j : Fin (m + 1), Q j
  have hQ₀ : 0 ≤ Q₀ := Finset.sum_nonneg fun j _ => hQ j
  let R : ℝ := 5 + m
  let T := max P (B * max 1 (R ^ q))
  have hT : 1 ≤ T := hP.trans (le_max_left ..)
  let S := max 1 B
  let C := max (K * T) (Q₀ * D * S)
  have hC : 0 ≤ C := (mul_nonneg hK (zero_le_one.trans hT)).trans (le_max_left ..)
  refine ⟨C, fun {h g A} hh hhc he ho => ?_⟩
  have hA := (norm_nonneg _).trans (ho.core 0 (Nat.zero_le _) 0 (by norm_num))
  have hsmall : m ≤ 4 * m + 20 := by omega
  have hom : HasOrder w m A 0 q 0 h := ⟨fun j hj => ho.core j (hj.trans hsmall),
    fun j hj => ho.phase j (hj.trans hsmall), fun j hj => ho.amplitude j (hj.trans hsmall)⟩
  have ho₀ : HasOrder w 0 A 0 q 0 h := ⟨fun j hj => ho.core j (hj.trans (Nat.zero_le _)),
    fun j hj => ho.phase j (hj.trans (Nat.zero_le _)), fun j hj => ho.amplitude j (hj.trans (Nat.zero_le _))⟩
  obtain ⟨φ, v, hφ, hEq, hlow, hv, hoφ, hvEq⟩ := hzero hh hhc he ho₀
  have hψ y (hy : y ≠ 0) := psi_of_imaginary_radial hw hv hy
  obtain ⟨hvm, hvb⟩ := imaginary_radial_order hw hφ hv hoφ
  obtain ⟨hgm, hgb⟩ := imaginary_radial_order hw hh he hom
  have hS : 0 ≤ S := zero_le_one.trans (le_max_left ..)
  have hvb' : HasRadialOrder 0 (S * A) q v := fun j hj r hr =>
    (hvb j hj r hr).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right ..) hA) (Real.rpow_nonneg (zero_le_one.trans hr) _))
  have hgb' : HasRadialOrder m (S * A) q g := fun j hj r hr =>
    (hgb j hj r hr).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hA (le_max_left ..)) (Real.rpow_nonneg (zero_le_one.trans hr) _))
  have hvr := hradial (mul_nonneg hS hA) hvm hgm hvEq hvb' hgb'
  have hφB y (hy : ‖y‖ ≤ R) : ‖φ y‖ ≤ T * A := by
    by_cases h5 : ‖y‖ ≤ 5
    · have h := hoφ.core 0 le_rfl y h5
      rw [norm_iteratedFDeriv_zero] at h
      exact h.trans (mul_le_mul_of_nonneg_right ((le_mul_of_one_le_right hB (le_max_left ..)).trans
        (le_max_right P _)) hA)
    · have hy₁ : 1 ≤ ‖y‖ := by linarith
      have hy₀ := zero_lt_one.trans_le hy₁
      have hy' := norm_pos_iff.mp hy₀
      have hq : ‖y‖ ^ q ≤ max 1 (R ^ q) := by
        by_cases hq : 0 ≤ q
        · exact (Real.rpow_le_rpow hy₀.le hy hq).trans (le_max_right ..)
        · rw [← Real.one_rpow q]
          exact (Real.rpow_le_rpow_of_nonpos one_pos hy₁ (le_of_not_ge hq)).trans
            (by rw [Real.one_rpow]; exact le_max_left ..)
      rw [hv, show ‖Complex.I * GLSolvability.vortex w y * (Complex.I * v ‖y‖)‖ =
        w ‖y‖ * |v ‖y‖| by simp [hw.toGL.norm_vortex_eq hy', Real.norm_eq_abs]]
      have hb := hvb 0 le_rfl ‖y‖ hy₁
      simp only [iteratedDeriv_zero, Nat.cast_zero, sub_zero] at hb
      calc
        _ ≤ |v ‖y‖| := mul_le_of_le_one_left (abs_nonneg _) (hw.lt_one hy₀).le
        _ ≤ _ := hb.trans ((mul_le_mul_of_nonneg_left hq (mul_nonneg hB hA)).trans
          ((show B * A * max 1 (R ^ q) = (B * max 1 (R ^ q)) * A by ring).trans_le
            (mul_le_mul_of_nonneg_right (le_max_right ..) hA)))
  have hlocal := hcore (mul_nonneg (zero_le_one.trans hT) hA) hφ hh
    (fun x => (linearizedOp_eq φ x).symm.trans (hEq x)) hφB
    (fun j hj x hx => (hsource hh hom j hj x hx).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hA))
  refine ⟨φ, v, hφ, hEq, hlow, hv, ⟨?_, ?_, ?_⟩⟩
  · intro j hj x hx
    exact (hlocal j hj x hx).trans ((show K * (T * A) = (K * T) * A by ring).trans_le
      (mul_le_mul_of_nonneg_right (le_max_left ..) hA))
  · intro j hj x hx
    have heq : (fun y => (psi w φ y).re) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds
        (show x ∈ ({0}ᶜ : Set ℝ²) from mem_compl_singleton_iff.mpr (norm_pos_iff.mp (zero_lt_one.trans_le hx)))]
        with y hy
      simp [hψ y (mem_compl_singleton_iff.mp hy)]
    rw [(heq.iteratedFDeriv ℝ j).eq_of_nhds]
    simp
    positivity
  · intro j hj x hx
    let i : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    have heq : (fun y => (psi w φ y).im) =ᶠ[𝓝 x] fun y => v ‖y‖ := by
      filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds
        (show x ∈ ({0}ᶜ : Set ℝ²) from mem_compl_singleton_iff.mpr (norm_pos_iff.mp (zero_lt_one.trans_le hx)))]
        with y hy
      simp [hψ y (mem_compl_singleton_iff.mp hy)]
    rw [(heq.iteratedFDeriv ℝ j).eq_of_nhds]
    simp only [pow_zero, mul_one]
    have h := hcartesian i hvm (fun l hl => hvr l (hl.trans hj)) x hx
    refine h.trans ?_
    have hQi : Q i ≤ Q₀ := Finset.single_le_sum (fun i _ => hQ i) (Finset.mem_univ i)
    have hk : Q i * D * S ≤ C := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hQi hD) hS).trans (le_max_right ..)
    exact (show Q i * (D * (S * A)) * ‖x‖ ^ (q - j) =
      (Q i * D * S) * A * ‖x‖ ^ (q - j) by ring).trans_le
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hA) (Real.rpow_nonneg (norm_nonneg _) _))

end GPFilament
