/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftGramCoordinates
public import GPFilament.Linear.LiftEnergyRadial
import GPFilament.Linear.LiftEnergyVortex
import GPFilament.Linear.LiftTube

/-! # Pointwise bounds for the translation lifts -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament.LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

private theorem translation_norm_le {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (s : ℝ) (j : Fin 2) {y : ℝ²} (hy : y ∈ ball (0 : ℝ²) B.R) :
    ‖B.translation t j s y‖ ≤ ‖fderiv ℝ (fun z ↦ B.v s z t) y‖ +
      ‖fderiv ℝ (fun z ↦ B.Θ s z t) y‖ * ‖B.v s y t‖ := by
  let e := EuclideanSpace.single j (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  rw [translation_eq_core H s j hy, norm_mul, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
    zero_mul, mul_zero, sub_zero, Real.exp_zero, one_mul]
  unfold translationCore
  dsimp only
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hcut : |matchingCutoff (B.R / 4) y| ≤ 1 := by
    unfold matchingCutoff
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  refine (mul_le_mul_of_nonneg_right hcut (norm_nonneg _)).trans ?_
  rw [one_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa only [he, mul_one] using (fderiv ℝ (fun z ↦ B.v s z t) y).le_opNorm e
  · rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [he, mul_one, Real.norm_eq_abs] using
        (fderiv ℝ (fun z ↦ B.Θ s z t) y).le_opNorm e) (norm_nonneg _)

/-- The normal jet of the amplitude in the exterior factors out the modulus correction. -/
theorem lift_v_normal_eq {w K P B μ t} (hw : IsVortexProfile w)
    (H : IsLiftBackground w K P B μ t) (s : ℝ) {y : ℝ²}
    (hy : y ∈ ball (0 : ℝ²) B.R) (hr : B.r₁ ≤ ‖y‖) (u : ℝ²) :
    fderiv ℝ (fun z ↦ B.v s z t) y u = Complex.exp (μ s y t) *
      (fderiv ℝ (GLSolvability.vortex w) y u + GLSolvability.vortex w y *
        fderiv ℝ (fun z ↦ μ s z t) y u) := by
  let D : Set ℝ² := {z | B.r₁ / 2 < ‖z‖ ∧ ‖z‖ < 8 * B.d / B.ε}
  have hD : IsOpen D := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hr₁ := H.scales.2.2.2.2.2.1
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hyD : y ∈ D := by
    change B.r₁ / 2 < ‖y‖ ∧ ‖y‖ < 8 * B.d / B.ε
    rw [LiftGeometry.radius_eq]
    exact ⟨by linarith, (mem_ball_zero_iff.mp hy).trans (by
      linarith [LiftGeometry.radius_pos H.toIsMovingTube])⟩
  let F (z : ℝ²) := ((s,z),t)
  have hF : ContDiff ℝ ∞ F := (contDiff_const.prodMk contDiff_id).prodMk contDiff_const
  have hm : MapsTo F D ((univ ×ˢ D) ×ˢ Icc 0 B.T) := fun z hz ↦ ⟨⟨mem_univ s,hz⟩,ht⟩
  have hμ : DifferentiableAt ℝ (fun z ↦ μ s z t) y :=
    ((H.tubeSmooth.2.2.comp hF.contDiffOn hm).contDiffAt (hD.mem_nhds hyD)).differentiableAt (by simp)
  have hW := hw.toGL.contDiff_vortex.differentiable (by simp) y
  have hexp := ((Complex.hasDerivAt_exp (μ s y t)).hasFDerivAt.restrictScalars ℝ).comp y hμ.hasFDerivAt
  have hp := hW.hasFDerivAt.mul hexp
  change HasFDerivAt (fun z ↦ GLSolvability.vortex w z * Complex.exp (μ s z t)) _ y at hp
  have hEq : (fun z ↦ B.v s z t) =ᶠ[𝓝 y] fun z ↦ GLSolvability.vortex w z * Complex.exp (μ s z t) := by
    filter_upwards [hD.mem_nhds hyD] with z hz
    exact (H.tubeField t ht s z (mem_ball_zero_iff.mpr hz.2)).2 hz.1
  rw [hEq.fderiv_eq, hp.fderiv]
  simp [smul_eq_mul]
  ring

private theorem modulus_exp_fderiv {w K P B μ t} (hw : IsVortexProfile w)
    (H : IsLiftBackground w K P B μ t) (s : ℝ) {y : ℝ²}
    (hy : y ∈ ball (0 : ℝ²) B.R) (hr : B.r₁ ≤ ‖y‖) :
    ‖fderiv ℝ (fun z ↦ B.v s z t) y‖ ≤ ‖Complex.exp (μ s y t)‖ *
      (‖fderiv ℝ (GLSolvability.vortex w) y‖ + ‖GLSolvability.vortex w y‖ *
        ‖fderiv ℝ (fun z ↦ μ s z t) y‖) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  rw [lift_v_normal_eq hw H s hy hr u, norm_mul]
  calc
    _ ≤ ‖Complex.exp (μ s y t)‖ *
        (‖fderiv ℝ (GLSolvability.vortex w) y‖ * ‖u‖ +
          ‖GLSolvability.vortex w y‖ * (‖fderiv ℝ (fun z ↦ μ s z t) y‖ * ‖u‖)) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      refine (norm_add_le _ _).trans (add_le_add ((fderiv ℝ (GLSolvability.vortex w) y).le_opNorm u) ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((fderiv ℝ (fun z ↦ μ s z t) y).le_opNorm u) (norm_nonneg _)
    _ = _ := by ring

/-- The translation fields have a common inverse-radius envelope, uniform in the tube size. -/
theorem lift_translation_le {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ C ≥ 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ},
      IsLiftBackground w K P B μ t → B.d ≤ 1 → B.ε ≤ 1 →
      ∀ s j, ∀ y ∈ ball (0 : ℝ²) B.R, ‖B.translation t j s y‖ ≤ C * (max 1 ‖y‖)⁻¹ := by
  obtain ⟨A, hA, hAW⟩ := lift_vortex_fderiv_le hw
  let M := max K 0 * (4 * (P.factorial : ℝ) * Real.exp 1) + 4
  let C₀ := (A + 3) * max 1 K
  let C₁ := Real.exp M * (A + M + 16 * max K 0)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  refine ⟨max C₀ C₁, hC₀.trans (le_max_left _ _), ?_⟩
  intro B μ t H hd hε₁ s j y hy
  obtain ⟨hL,hLK,_,hε,_,hr₁,hrK,_,_⟩ := H.scales
  have hK : 0 ≤ K := (hL.trans_le hLK).le
  have hW := lift_vortex_norm_le hw y
  have hrw : 0 ≤ (max 1 ‖y‖)⁻¹ := by positivity
  have hsmall : B.ε ^ (7 / 8 : ℝ) ≤ 1 := Real.rpow_le_one hε.le hε₁ (by norm_num)
  by_cases hr : B.r₁ ≤ ‖y‖
  · have hy' := (mem_ball_zero_iff.mp hy).le
    have hr' := hr₁.trans hr
    have hr₀ := zero_lt_one.trans_le hr'
    have hΘ := lift_phase_normal_le H hd s hr hy'
    have hμ₀ := lift_modulus_jet_le H hd hε₁ (i := 0) (k := 0) (by decide) s hr hy'
    simp only [tubeJet, iteratedDerivWithin_zero, iteratedDeriv_zero, norm_iteratedFDeriv_zero,
      Nat.cast_zero, sub_zero, Real.rpow_neg_one] at hμ₀
    have hμ₁ := lift_modulus_jet_le H hd hε₁ (i := 1) (k := 0) (by decide) s hr hy'
    have hpw : ‖y‖ ^ (-1 - (1 : ℕ) : ℝ) = ‖y‖⁻¹ ^ 2 := by
      push_cast
      rw [show (-1 - (1 : ℝ)) = -(2 : ℝ) by norm_num, Real.rpow_neg hr₀.le,
        Real.rpow_two, inv_pow]
    simp only [tubeJet, iteratedDerivWithin_zero, iteratedDeriv_zero, norm_iteratedFDeriv_one,
      hpw] at hμ₁
    have hri : ‖y‖⁻¹ ≤ 1 := (inv_le_one₀ hr₀).2 hr'
    have hm0 : ‖μ s y t‖ ≤ M * ‖y‖⁻¹ := by simpa [M, max_eq_left hK] using hμ₀
    have hμ₀' : ‖μ s y t‖ ≤ M := hm0.trans (mul_le_of_le_one_right hM hri)
    have hμ₁' : ‖fderiv ℝ (fun z ↦ μ s z t) y‖ ≤ M * ‖y‖⁻¹ :=
      (show ‖fderiv ℝ (fun z ↦ μ s z t) y‖ ≤ M * ‖y‖⁻¹ ^ 2 from by simpa [M, max_eq_left hK] using hμ₁).trans (mul_le_mul_of_nonneg_left (by rw [pow_two]; exact mul_le_of_le_one_right (inv_nonneg.mpr hr₀.le) hri) hM)
    have hexp : ‖Complex.exp (μ s y t)‖ ≤ Real.exp M := by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hμ₀'))
    have hv : ‖B.v s y t‖ ≤ Real.exp M := by
      have ht := H.scales.2.2.2.2.2.2.2.2
      have hyS : y ∈ ball (0 : ℝ²) (8 * B.d / B.ε) := by
        rw [LiftGeometry.radius_eq]
        exact mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hy).trans (by
          linarith [LiftGeometry.radius_pos H.toIsMovingTube]))
      rw [(H.tubeField t ht s y hyS).2 (by linarith), norm_mul]
      exact (mul_le_mul_of_nonneg_left hexp (norm_nonneg _)).trans
        (mul_le_of_le_one_left (Real.exp_pos _).le hW)
    have hDv := modulus_exp_fderiv hw H s hy hr
    have hAW' := hAW y
    rw [max_eq_right hr'] at hAW' ⊢
    calc
      _ ≤ ‖Complex.exp (μ s y t)‖ *
          (‖fderiv ℝ (GLSolvability.vortex w) y‖ + ‖GLSolvability.vortex w y‖ *
            ‖fderiv ℝ (fun z ↦ μ s z t) y‖) + ‖fderiv ℝ (fun z ↦ B.Θ s z t) y‖ * ‖B.v s y t‖ :=
        (translation_norm_le H s j hy).trans (add_le_add_left hDv _)
      _ ≤ Real.exp M * (A * ‖y‖⁻¹ + M * ‖y‖⁻¹) +
          (16 * K / ‖y‖) * Real.exp M := by
        have hprod := (mul_le_mul_of_nonneg_right hW
          (norm_nonneg (fderiv ℝ (fun z ↦ μ s z t) y))).trans (by simpa using hμ₁')
        exact add_le_add
          (mul_le_mul hexp (add_le_add hAW' hprod) (by positivity) (Real.exp_pos _).le)
          (mul_le_mul hΘ hv (norm_nonneg _) (by positivity))
      _ = C₁ * ‖y‖⁻¹ := by simp only [C₁, max_eq_left hK, div_eq_mul_inv]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr hr₀.le)
  · have hyr : ‖y‖ ≤ K := (le_of_not_ge hr).trans hrK
    have hyc : y ∈ closedBall (0 : ℝ²) (2 * B.r₁) :=
      mem_closedBall_zero_iff.mpr (by linarith [le_of_not_ge hr])
    have hcore := H.core s y hyc
    have hΘ := (H.corePhase s y hyc).1.trans hsmall
    have hv : ‖B.v s y t‖ ≤ 2 := by
      calc
        ‖B.v s y t‖ = ‖B.v s y t - GLSolvability.vortex w y + GLSolvability.vortex w y‖ := by rw [sub_add_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (by linarith [hcore.1.trans hsmall])
    have hDv : ‖fderiv ℝ (fun z ↦ B.v s z t) y‖ ≤ A + 1 := by
      have hW₁ : ‖fderiv ℝ (GLSolvability.vortex w) y‖ ≤ A :=
        (hAW y).trans (mul_le_of_le_one_right hA
          ((inv_le_one₀ (zero_lt_one.trans_le (le_max_left 1 ‖y‖))).2 (le_max_left _ _)))
      have hvd : DifferentiableAt ℝ (fun z ↦ B.v s z t) y := by
        have hyS : y ∈ ball (0 : ℝ²) (8 * B.d / B.ε) := by
          rw [LiftGeometry.radius_eq]
          exact mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hy).trans (by
            linarith [LiftGeometry.radius_pos H.toIsMovingTube]))
        exact ((H.smooth.2.comp (contDiff_const.prodMk contDiff_id).contDiffOn
          (fun z hz ↦ ⟨mem_univ s,hz⟩)).contDiffAt (isOpen_ball.mem_nhds hyS)).differentiableAt (by simp)
      have hdW := hw.toGL.contDiff_vortex.differentiable (by simp) y
      have hD := hcore.2.1.trans hsmall
      change ‖fderiv ℝ ((fun z ↦ B.v s z t) - GLSolvability.vortex w) y‖ ≤ 1 at hD
      rw [fderiv_sub hvd hdW] at hD
      calc
        _ = ‖(fderiv ℝ (fun z ↦ B.v s z t) y - fderiv ℝ (GLSolvability.vortex w) y) +
            fderiv ℝ (GLSolvability.vortex w) y‖ := by rw [sub_add_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (by linarith)
    have hC : A + 3 ≤ C₀ * (max 1 ‖y‖)⁻¹ := by
      dsimp [C₀]
      rw [← div_eq_mul_inv]
      apply (le_div_iff₀ (zero_lt_one.trans_le (le_max_left 1 ‖y‖))).2
      gcongr
    exact (translation_norm_le H s j hy).trans
      ((add_le_add hDv (mul_le_mul hΘ hv (norm_nonneg _) zero_le_one)).trans
        ((by linarith : A + 1 + 1 * 2 ≤ A + 3).trans
          (hC.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hrw))))

/-- On the fixed core the dephased translations differ from the vortex translations by a small error. -/
theorem lift_translation_core_error {w K P B μ t} (hw : IsVortexProfile w)
    (H : IsLiftBackground w K P B μ t) (hε₁ : B.ε ≤ 1) (s : ℝ) (j : Fin 2)
    {y : ℝ²} (hy : ‖y‖ ≤ B.r₁) :
    ‖translationCore B t s j y -
      fderiv ℝ (GLSolvability.vortex w) y (EuclideanSpace.single j 1)‖ ≤
      3 * B.ε ^ (7 / 8 : ℝ) := by
  let e := EuclideanSpace.single j (1 : ℝ)
  let δ := B.ε ^ (7 / 8 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  have hR := LiftGeometry.radius_pos H.toIsMovingTube
  obtain ⟨_,_,_,hε,_,hr₁,_,hrR,_⟩ := H.scales
  have hc : matchingCutoff (B.R / 4) y = 1 := Matching.cutoff_one (by positivity) (by linarith)
  have hyc : y ∈ closedBall (0 : ℝ²) (2 * B.r₁) := mem_closedBall_zero_iff.mpr (by linarith)
  have hcore := H.core s y hyc
  have hΘ := (H.corePhase s y hyc).1
  have hδ : δ ≤ 1 := Real.rpow_le_one hε.le hε₁ (by norm_num)
  have hv : ‖B.v s y t‖ ≤ 2 := by
    calc
      ‖B.v s y t‖ = ‖B.v s y t - GLSolvability.vortex w y + GLSolvability.vortex w y‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by linarith [hcore.1.trans hδ, lift_vortex_norm_le hw y])
  have hyS : y ∈ ball (0 : ℝ²) (8 * B.d / B.ε) := by
    rw [LiftGeometry.radius_eq]
    exact mem_ball_zero_iff.mpr (by linarith)
  have hvd : DifferentiableAt ℝ (fun z ↦ B.v s z t) y :=
    ((H.smooth.2.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun z hz ↦ ⟨mem_univ s,hz⟩)).contDiffAt (isOpen_ball.mem_nhds hyS)).differentiableAt (by simp)
  have hdW := hw.toGL.contDiff_vortex.differentiable (by simp) y
  have hD := hcore.2.1
  change ‖fderiv ℝ ((fun z ↦ B.v s z t) - GLSolvability.vortex w) y‖ ≤ δ at hD
  rw [fderiv_sub hvd hdW] at hD
  have hD₁ : ‖fderiv ℝ (fun z ↦ B.v s z t) y e -
      fderiv ℝ (GLSolvability.vortex w) y e‖ ≤ δ := by
    have hh := ((fderiv ℝ (fun z ↦ B.v s z t) y - fderiv ℝ (GLSolvability.vortex w) y).le_opNorm e).trans
      (mul_le_mul_of_nonneg_right hD (norm_nonneg e))
    rw [he, mul_one] at hh
    exact hh
  have hΘ₁ : |fderiv ℝ (fun z ↦ B.Θ s z t) y e| ≤ δ := by
    simpa only [Real.norm_eq_abs, he, mul_one] using
      (((fderiv ℝ (fun z ↦ B.Θ s z t) y).le_opNorm e).trans
        (mul_le_mul_of_nonneg_right hΘ (norm_nonneg e)))
  unfold translationCore
  simp only [hc, Complex.ofReal_one, one_mul]
  change ‖(fderiv ℝ (fun z ↦ B.v s z t) y e +
    Complex.I * (fderiv ℝ (fun z ↦ B.Θ s z t) y e : ℝ) * B.v s y t) -
    fderiv ℝ (GLSolvability.vortex w) y e‖ ≤ 3 * δ
  rw [add_sub_right_comm]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (add_le_add hD₁ (mul_le_mul hΘ₁ hv (norm_nonneg _) (by dsimp [δ]; positivity))).trans_eq (by ring)

end GPFilament.LiftSize

end
