/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.ProjectionsReducedRate
import GPFilament.Linear.ProjectionsSmooth
import GPFilament.Linear.ProjectionsPlanar
import GPFilament.Linear.ProjectionsRadialPhase
import GPFilament.Linear.RegionalGeometry
import GPFilament.Linear.RegionalDisc
import GPFilament.Linear.RegionalLongitudinal
import GPFilament.Linear.DiscSeries
import GPFilament.Linear.LiftTube
import GPFilament.Linear.LiftEnergyVortex
import GPFilament.Analysis.SobolevEmbedding
import GPFilament.Planar.InverseNormal
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # The axial derivatives of the fixed-core measurements -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Function Filter Real
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.Projections

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem angular_deriv_le {w : ℝ → ℝ} (f : ℝ² → ℂ) (y : ℝ²) :
    ‖fderiv ℝ f y (Exterior.quarterTurn y)‖ ≤ 2 * ‖y‖ * √(planarEnergyDensity w f y) := by
  let L := fderiv ℝ f y
  let e (j : Fin 2) := EuclideanSpace.single j (1 : ℝ)
  let E := planarEnergyDensity w f y
  have hn : 0 ≤ E := by unfold E planarEnergyDensity planarGradSq; positivity
  have hf (j : Fin 2) : ‖L (e j)‖ ≤ √E := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hn]
    exact (Finset.single_le_sum (f := fun j ↦ ‖L (e j)‖ ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
      (by
        unfold E planarEnergyDensity
        exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (sq_nonneg _)))
  have hy : Exterior.quarterTurn y = -(y 1) • e 0 + (y 0) • e 1 := by
    ext j
    fin_cases j <;> simp [e,Exterior.quarterTurn]
  rw [hy, map_add,map_smul,map_smul]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul,Real.norm_eq_abs,abs_neg]
  exact (add_le_add (mul_le_mul (EuclideanSpace.abs_apply_le_norm y 1) (hf 0) (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul (EuclideanSpace.abs_apply_le_norm y 0) (hf 1) (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)

theorem norm_le_planar_density {w : ℝ → ℝ} (f : ℝ² → ℂ) {M : ℝ}
    {y : ℝ²} (hy : ‖y‖ ≤ M) :
    ‖f y‖ ≤ √(1 + M ^ 2) * √(planarEnergyDensity w f y) := by
  have hE : 0 ≤ planarEnergyDensity w f y := by unfold planarEnergyDensity planarGradSq; positivity
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hE]
  have hD : ‖f y‖ ^ 2 / (1 + ‖y‖ ^ 2) ≤ planarEnergyDensity w f y := by
    unfold planarEnergyDensity
    exact (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans
      (le_add_of_nonneg_right (sq_nonneg _))
  have hr := pow_le_pow_left₀ (norm_nonneg _) hy 2
  exact ((div_le_iff₀ (by positivity)).1 hD).trans
    ((mul_le_mul_of_nonneg_left (add_le_add (show (1 : ℝ) ≤ 1 from le_rfl) hr) hE).trans_eq (mul_comm _ _))

/-- The square of a measurement of a field dominated by a square-integrable envelope. -/
theorem disc_measurement_sq_le {M C : ℝ} (hC : 0 ≤ C) {F Q : ℝ² → ℝ}
    (hQ : IntegrableOn Q (ball 0 M))
    (hp : ∀ᵐ y ∂volume.restrict (ball (0 : ℝ²) M), 0 ≤ Q y)
    (h : ∀ᵐ y ∂volume.restrict (ball (0 : ℝ²) M), ‖F y‖ ≤ C * √(Q y)) :
    (∫ y in ball 0 M, F y) ^ 2 ≤ C ^ 2 * volume.real (ball (0 : ℝ²) M) *
      (∫ y in ball 0 M, Q y) := by
  let ν := volume.restrict (ball (0 : ℝ²) M)
  have : IsFiniteMeasure ν :=
    ⟨by unfold ν; rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hroot : AEStronglyMeasurable (fun y ↦ √(Q y)) ν :=
    continuous_sqrt.comp_aestronglyMeasurable hQ.aestronglyMeasurable
  have hh : (fun y ↦ √(Q y) ^ 2) =ᵐ[ν] Q :=
    hp.mono fun y hy ↦ Real.sq_sqrt hy
  have hi : Integrable (fun y ↦ √(Q y) ^ 2) ν := hQ.congr hh.symm
  have hI : Integrable (fun y ↦ √(Q y)) ν := by
    simpa only [one_mul] using SobolevEmbedding.integrable_mul_of_sq (μ := ν)
      (aestronglyMeasurable_const (b := (1 : ℝ))) hroot (by simp) hi
  have hs := SobolevEmbedding.integral_mul_le_sqrt (μ := ν)
    (aestronglyMeasurable_const (b := (1 : ℝ))) hroot (by simp) hi
  have hv : ν.real univ = volume.real (ball (0 : ℝ²) M) := by
    unfold ν Measure.real
    rw [Measure.restrict_apply_univ]
  simp only [one_mul,abs_of_nonneg (Real.sqrt_nonneg _),one_pow,integral_const,
    smul_eq_mul,mul_one,hv,integral_congr_ae hh] at hs
  have ha := norm_integral_le_of_norm_le (hI.const_mul C) h
  rw [integral_const_mul] at ha
  have hbound := ha.trans (mul_le_mul_of_nonneg_left hs hC)
  have hsquare := pow_le_pow_left₀ (norm_nonneg _) hbound 2
  rw [Real.norm_eq_abs,sq_abs,mul_pow,mul_pow,Real.sq_sqrt measureReal_nonneg,
    Real.sq_sqrt (integral_nonneg_of_ae hp)] at hsquare
  exact hsquare.trans_eq (by ring)

set_option maxHeartbeats 1500000 in
theorem coreMoment_rate {w χ : ℝ → ℝ} (hw : IsVortexProfile w) (hc : Continuous χ)
    {ρ : ℝ} (hχ : ∀ r, ρ ≤ r → χ r = 0) (K : ℝ) :
    ∃ C ≥ 0, ∃ D ≥ 0, ∀ {P B μ t}, IsLiftBackground w K P B μ t →
      B.ε ^ (3 / 4 : ℝ) ≤ 1 / 2 → B.ε ≤ 1 → D * B.ε ^ (7 / 8 : ℝ) ≤ 1 / 2 →
      max 1 ρ ≤ B.R → ∀ {h : ℝ³ → ℂ}, ContDiff ℝ ∞ h → ∀ i s,
        deriv (fun u ↦ B.coreMoment t w χ h i u) s ^ 2 ≤
          C * (B.ε⁻¹ * (∫ y in ball 0 B.R, Regional.longDensity B t h (s,y)) +
            splitEnergy w B.R (B.reduced t w h s) +
            (B.ε ^ (7 / 8 : ℝ) + K * B.ε * |Real.log B.ε|) ^ 2 *
              ∫ y in ball (0 : ℝ²) (4 * B.r₁), ‖B.reduced t w h s y‖ ^ 2) := by
  obtain ⟨A,hA,D,hD,hRate⟩ := reduced_axial_rate hw K
  obtain ⟨G,hG,hGw⟩ := LiftSize.lift_vortex_fderiv_le hw
  let M := max 1 ρ
  obtain ⟨Bχ,hBχ⟩ := (isCompact_closedBall (0 : ℝ²) M).exists_bound_of_continuousOn
    (hc.comp continuous_norm).continuousOn
  let Hχ := max Bχ 0
  let C₁ := Hχ * G * (2 * A + 2 * max K 0 * M + max K 0 * √(1 + M ^ 2))
  refine ⟨C₁ ^ 2 * volume.real (ball (0 : ℝ²) M),by positivity,D,hD,?_⟩
  intro P B μ t H hmod he hsmall hR h hh i s
  have hstat := H.toIsRateBackground.toIsStaticBackground
  have hR₀ := Regional.scales hstat |>.2.2.2.1
  have hε := H.scales.2.2.2.1
  have hK := Regional.scales hstat |>.1
  have hM : 0 ≤ M := zero_le_one.trans (le_max_left _ _)
  let T := ball (0 : ℝ²) M
  let U := ball (0 : ℝ²) B.R
  let V := ball (0 : ℝ²) (4 * B.r₁)
  let a := frameConnection (B.e₁ · t) (B.e₂ · t) s
  let η := B.reduced t w h s
  obtain ⟨Z,hZ,hZE⟩ := Regional.extend_reduced hstat hw hmod hh
  let z (y : ℝ²) := Z (s,y)
  have hzs : ContDiff ℝ 1 z :=
    (hZ.comp (show ContDiff ℝ ∞ (fun y : ℝ² ↦ (s,y)) from contDiff_const.prodMk contDiff_id)).of_le (by simp)
  have hz : EqOn z η (closedBall 0 B.R) := hZE s
  let η₀ (y : ℝ²) := zeroPhase w z ‖y‖ • phaseField w y
  let ζ := withoutZeroPhase w z
  let J (y : ℝ²) := Regional.longDensity B t h (s,y)
  let Q₀ (y : ℝ²) := planarEnergyDensity w ζ y
  let Q₁ (y : ℝ²) := V.indicator (fun y ↦ ‖η y‖ ^ 2) y
  let δ := B.ε ^ (7 / 8 : ℝ) + K * B.ε * |Real.log B.ε|
  let Q (y : ℝ²) := B.ε⁻¹ * J y + Q₀ y + δ ^ 2 * Q₁ y
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hVT : V ⊆ U := ball_subset_ball (by linarith [H.scales.2.2.2.2.2.1,H.scales.2.2.2.2.2.2.2.1])
  have hTU : T ⊆ U := ball_subset_ball hR
  have hJU (y : ℝ²) (hy : y ∈ U) : 0 ≤ J y := Regional.longDensity_nonneg hstat h (s,y)
    ((mem_ball_zero_iff.mp hy).le.trans (by rw [Regional.radius,LiftGeometry.radius_eq]; linarith))
  have hQ₀ (y : ℝ²) : 0 ≤ Q₀ y := by unfold Q₀ planarEnergyDensity planarGradSq; positivity
  have hQ₁ (y : ℝ²) : 0 ≤ Q₁ y := indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
  have hLp (y : ℝ²) (hy : y ∈ U) : 0 ≤ B.ε⁻¹ * J y := mul_nonneg (inv_nonneg.mpr hε.le) (hJU y hy)
  have hQ (y : ℝ²) (hy : y ∈ U) : 0 ≤ Q y := by
    exact add_nonneg (add_nonneg (hLp y hy) (hQ₀ y)) (mul_nonneg (sq_nonneg _) (hQ₁ y))
  have hI₀ : IntegrableOn Q₀ U := DiscCoercivity.removed_energy_integrable hw hzs hR₀.le
  obtain ⟨aV,haV,hV⟩ := Regional.lower_V_off_core hw
  have hJc : ContinuousOn J (closedBall (0 : ℝ²) B.R) :=
    (Regional.longDensity_continuousOn hstat haV (hV hstat hmod) hh).comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy ↦ ⟨mem_univ _,mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hy).trans_lt
        (by rw [Regional.radius,LiftGeometry.radius_eq]; linarith))⟩)
  have hIJ : IntegrableOn J U :=
    (hJc.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hI₁ : IntegrableOn (fun y ↦ ‖η y‖ ^ 2) V := by
    have hh' : IntegrableOn (fun y ↦ ‖z y‖ ^ 2) V :=
      ((hzs.continuous.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
    exact hh'.congr_fun (fun y hy ↦ congrArg (fun v : ℂ ↦ ‖v‖ ^ 2) (hz (ball_subset_closedBall (hVT hy)))) measurableSet_ball
  have hI₁' : Integrable Q₁ := (integrable_indicator_iff measurableSet_ball).mpr hI₁
  have hIQ : IntegrableOn Q U := ((hIJ.const_mul _).add hI₀).add (hI₁'.integrableOn.const_mul _)
  let I (y : ℝ²) :=
    χ ‖y‖ * ⟪planarTranslation w i y, deriv (fun u ↦ B.reduced t w h u y) s⟫_ℝ
  let G₀ (r : ℝ) := ((χ r * (a - radialPhaseRate B t s r) * zeroPhase w z r : ℝ) : ℂ) *
    (Complex.I * Complex.I)
  let F (y : ℝ²) := I y - ⟪planarTranslation w i y,G₀ ‖y‖ * GLSolvability.vortex w y⟫_ℝ
  have hcut : (∫ y in U, I y) = ∫ y in T, I y := by
    have heq (r : ℝ) (hr : M ≤ r) :
        (∫ y in ball (0 : ℝ²) r, I y) = ∫ y, I y :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
        have h := le_of_not_gt (fun h ↦ hy (mem_ball_zero_iff.mpr h))
        rw [show I y = χ ‖y‖ * _ from rfl, hχ ‖y‖ ((le_max_right 1 ρ).trans (hr.trans h)),zero_mul]
    exact (heq B.R hR).trans (heq M le_rfl).symm
  have hpoint (y : ℝ²) (hy : y ∈ T) (hy₀ : y ≠ 0) : ‖F y‖ ≤ C₁ * √(Q y) := by
    let am := radialPhaseRate B t s ‖y‖
    let U₀ := axialSection a (B.reduced t w h) s y + Complex.I * (am : ℂ) * η y
    have hyU := hTU hy
    have hyg : ‖y‖ ≤ M := (mem_ball_zero_iff.mp hy).le
    have hη : η =ᶠ[𝓝 y] z := by
      filter_upwards [isOpen_ball.mem_nhds hyU] with x hx using (hz (ball_subset_closedBall hx)).symm
    have hζ := DiscPhase.without_smoothAt hw hzs hy₀
    have hη₀ : DifferentiableAt ℝ η₀ y := by
      have hh := (DiscPhase.zeroPhase_smoothAt hw hzs (norm_pos_iff.mpr hy₀)).comp y
        ((contDiffAt_id.norm ℝ hy₀).of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
      have hW : ContDiff ℝ (∞ : ℕ∞ω) (GLSolvability.vortex w) := hw.toGL.contDiff_vortex
      have hW' : ContDiff ℝ (∞ : ℕ∞ω) (fun v ↦ Complex.I * GLSolvability.vortex w v) :=
        contDiff_const.mul hW
      exact (hh.smul (hW'.contDiffAt.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))).differentiableAt (by simp)
    have hz' : z = ζ + η₀ := by funext x; exact (sub_add_cancel _ _).symm
    have hω : angularSection (B.reduced t w h) s y =
        fderiv ℝ ζ y (Exterior.quarterTurn y) + Complex.I * η₀ y := by
      unfold angularSection
      rw [hη.fderiv_eq,hz',(hζ.differentiableAt (by simp) |>.hasFDerivAt.add hη₀.hasFDerivAt).fderiv]
      rw [add_apply]
      exact congrArg (_ + ·) (radial_phase_angular hw hzs hy₀)
    have heq : F y = χ ‖y‖ * ⟪planarTranslation w i y,
        U₀ + a • fderiv ℝ ζ y (Exterior.quarterTurn y) - Complex.I * (am : ℂ) * ζ y⟫_ℝ := by
      have hd : deriv (fun u ↦ B.reduced t w h u y) s =
          (U₀ + a • fderiv ℝ ζ y (Exterior.quarterTurn y) - Complex.I * (am : ℂ) * ζ y) +
            (a - am) • (Complex.I * η₀ y) := by
        unfold U₀ axialSection
        rw [hω,hη.eq_of_nhds,hz']
        simp only [Pi.add_apply,Complex.real_smul,Complex.ofReal_sub]
        ring
      unfold F I G₀
      rw [hd,inner_add_right,mul_add]
      have hEt : ((χ ‖y‖ * (a - am) * zeroPhase w z ‖y‖ : ℝ) : ℂ) *
          (Complex.I * Complex.I) * GLSolvability.vortex w y =
          χ ‖y‖ • ((a - am) • (Complex.I * η₀ y)) := by
        unfold η₀ phaseField
        push_cast
        simp only [Complex.real_smul,Complex.ofReal_sub]
        ring
      rw [hEt]
      simp only [real_inner_smul_right,add_sub_cancel_right]
    have hχy : |χ ‖y‖| ≤ Hχ :=
      (hBχ y (ball_subset_closedBall hy)).trans (le_max_left _ _)
    have hZi : ‖planarTranslation w i y‖ ≤ G := by
      have h := (fderiv ℝ (GLSolvability.vortex w) y).le_opNorm (EuclideanSpace.single i 1)
      have he : ‖(EuclideanSpace.single i (1 : ℝ) : ℝ²)‖ = 1 := by
        simp [EuclideanSpace.single,PiLp.norm_single]
      rw [he,mul_one] at h
      exact h.trans ((hGw y).trans (mul_le_of_le_one_right hG
        ((inv_le_one₀ (zero_lt_one.trans_le (le_max_left _ _))).2 (le_max_left _ _))))
    have hQa : √(B.ε⁻¹ * J y) ≤ √(Q y) :=
      Real.sqrt_le_sqrt ((le_add_of_nonneg_right (hQ₀ y)).trans (le_add_of_nonneg_right (by positivity [hQ₁ y])))
    have hQb : √(Q₀ y) ≤ √(Q y) :=
      Real.sqrt_le_sqrt ((le_add_of_nonneg_left (hLp y hyU)).trans (le_add_of_nonneg_right (by positivity [hQ₁ y])))
    have hQc : reducedRateError B K y * ‖η y‖ ≤ √(Q y) := by
      unfold reducedRateError
      split
      · have hy' : y ∈ V := mem_ball_zero_iff.mpr (by linarith [H.scales.2.2.2.2.2.1])
        have he : δ ^ 2 * Q₁ y = (δ * ‖η y‖) ^ 2 := by simp only [Q₁,indicator_of_mem hy',mul_pow]
        rw [← Real.sqrt_sq (show 0 ≤ δ * ‖η y‖ by positivity),← he]
        exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (add_nonneg (hLp y hyU) (hQ₀ y)))
      · rw [zero_mul]; exact Real.sqrt_nonneg _
    have hU₀ : ‖U₀‖ ≤ (2 * A) * √(Q y) :=
      (hRate H hmod he hsmall hh s hyU hy₀).trans (by
        change A * (√(B.ε⁻¹ * J y) + reducedRateError B K y * ‖η y‖) ≤ _
        exact (mul_le_mul_of_nonneg_left (add_le_add hQa hQc) hA).trans_eq (by ring))
    have ha : |a| ≤ max K 0 := (H.connection s).trans (le_max_left _ _)
    have ham : |am| ≤ max K 0 := by
      have hcut := Regional.cut_mem B ‖y‖
      have hz := (H.corePhase s 0 (mem_closedBall_self (by linarith [H.scales.2.2.2.2.2.1]))).2
      unfold am radialPhaseRate
      refine (abs_add_le _ _).trans ?_
      simp only [abs_mul,abs_of_nonneg (sub_nonneg.mpr hcut.2),abs_of_nonneg hcut.1]
      exact (add_le_add (mul_le_mul_of_nonneg_left (hz.trans (le_max_left _ _)) (sub_nonneg.mpr hcut.2))
        (mul_le_mul_of_nonneg_left ha hcut.1)).trans_eq (by ring)
    let v := U₀ + a • fderiv ℝ ζ y (Exterior.quarterTurn y) - Complex.I * (am : ℂ) * ζ y
    have hv₀ : ‖v‖ ≤ ‖U₀‖ + |a| * ‖fderiv ℝ ζ y (Exterior.quarterTurn y)‖ + |am| * ‖ζ y‖ := by
      unfold v
      refine (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl) |>.trans_eq ?_
      simp only [norm_smul,Real.norm_eq_abs,norm_mul,Complex.norm_I,one_mul,Complex.norm_real]
    have hA₁ : |a| * ‖fderiv ℝ ζ y (Exterior.quarterTurn y)‖ ≤
        (2 * max K 0 * M) * √(Q y) := by
      have hangular : ‖fderiv ℝ ζ y (Exterior.quarterTurn y)‖ ≤ (2 * M) * √(Q y) :=
        (angular_deriv_le (w := w) ζ y).trans
          (mul_le_mul (mul_le_mul_of_nonneg_left hyg (by norm_num)) hQb (Real.sqrt_nonneg _)
            (mul_nonneg two_pos.le hM))
      exact (mul_le_mul ha hangular (norm_nonneg _) (le_max_right _ _)).trans_eq (by ring)
    have hA₂ : |am| * ‖ζ y‖ ≤ (max K 0 * √(1 + M ^ 2)) * √(Q y) :=
      (mul_le_mul ham ((norm_le_planar_density (w := w) ζ hyg).trans
        (mul_le_mul_of_nonneg_left hQb (Real.sqrt_nonneg _))) (norm_nonneg _) (le_max_right _ _)).trans_eq (by ring)
    have hv : ‖v‖ ≤
        (2 * A + 2 * max K 0 * M + max K 0 * √(1 + M ^ 2)) * √(Q y) :=
      hv₀.trans ((add_le_add (add_le_add hU₀ hA₁) hA₂).trans_eq (by ring))
    rw [heq,Real.norm_eq_abs,abs_mul]
    change |χ ‖y‖| * |⟪planarTranslation w i y,v⟫_ℝ| ≤ C₁ * √(Q y)
    calc
      _ ≤ Hχ * (‖planarTranslation w i y‖ * ‖v‖) :=
        mul_le_mul hχy (abs_real_inner_le_norm _ _) (abs_nonneg _) (le_max_right _ _)
      _ ≤ Hχ * (G * ((2 * A + 2 * max K 0 * M + max K 0 * √(1 + M ^ 2)) * √(Q y))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hZi hv (norm_nonneg _) hG) (le_max_right _ _)
      _ = _ := by unfold C₁; ring
  have hI_int : IntegrableOn I T := by
    let Y (y : ℝ²) := fderiv ℝ Z (s,y) (1,0)
    have hY : Continuous Y :=
      ((hZ.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id)).clm_apply continuous_const
    have hIc : Continuous (fun y : ℝ² ↦ χ ‖y‖ * ⟪planarTranslation w i y,Y y⟫_ℝ) :=
      (hc.comp continuous_norm).mul ((planarTranslation_continuous hw i).inner hY)
    have hInt : IntegrableOn (fun y : ℝ² ↦ χ ‖y‖ * ⟪planarTranslation w i y,Y y⟫_ℝ) T :=
      (hIc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℝ²) M)).mono_set
        ball_subset_closedBall
    refine hInt.congr_fun ?_ measurableSet_ball
    intro y hy
    have hEq : (fun u ↦ B.reduced t w h u y) = fun u ↦ Z (u,y) :=
      funext fun u ↦ (hZE u (ball_subset_closedBall (hTU hy))).symm
    have hdy : deriv (fun u ↦ Z (u,y)) s = Y y :=
      ((hZ.differentiable (by simp) (s,y)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s y))).deriv
    unfold I
    rw [hEq,hdy]
  have hae : ∀ᵐ y ∂volume.restrict T, y ∈ T ∧ y ≠ 0 := by
    refine (ae_restrict_mem measurableSet_ball).and (ae_restrict_of_ae ?_)
    rw [ae_iff]
    change volume {y : ℝ² | ¬y ≠ 0} = 0
    rw [show {y : ℝ² | ¬y ≠ 0} = {0} from by ext y; simp,measure_singleton]
  have hF_meas : AEStronglyMeasurable F (volume.restrict T) := by
    have hφ : ContinuousOn (zeroPhase w z) (Ioi 0) := fun r hr ↦
      (DiscPhase.zeroPhase_smoothAt hw hzs hr).continuousAt.continuousWithinAt
    have hφ' : Measurable (zeroPhase w z ∘ (fun y : ℝ² ↦ ‖y‖)) :=
      measurable_of_continuousOn_compl_singleton 0
        (hφ.comp continuous_norm.continuousOn (fun y hy ↦ norm_pos_iff.mpr hy))
    have hm : Continuous (radialPhaseRate B t s) := by
      unfold radialPhaseRate
      have hk := (Regional.cut_smooth B).continuous
      exact ((continuous_const.sub hk).mul continuous_const).add (hk.mul continuous_const)
    have hg : Measurable (fun y : ℝ² ↦ χ ‖y‖ * (a - radialPhaseRate B t s ‖y‖)) :=
      ((hc.comp continuous_norm).mul (continuous_const.sub (hm.comp continuous_norm))).measurable
    have hG₀ : Measurable (fun y : ℝ² ↦ G₀ ‖y‖ * GLSolvability.vortex w y) :=
      ((Complex.continuous_ofReal.measurable.comp (hg.mul hφ')).mul measurable_const).mul
        hw.toGL.contDiff_vortex.continuous.measurable
    exact hI_int.aestronglyMeasurable.sub
      (((planarTranslation_continuous hw i).measurable.inner hG₀).aestronglyMeasurable)
  have hFin : IntegrableOn F T := by
    have hQm := (hIQ.mono_set hTU).aestronglyMeasurable
    have hsqrt := continuous_sqrt.comp_aestronglyMeasurable hQm
    have hsqi : IntegrableOn (fun y ↦ √(Q y) ^ 2) T :=
      (hIQ.mono_set hTU).congr (hae.mono fun y hy ↦ (Real.sq_sqrt (hQ y (hTU hy.1))).symm)
    have : IsFiniteMeasure (volume.restrict T) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have hg : Integrable (fun y ↦ √(Q y)) (volume.restrict T) := by
      simpa only [one_mul] using SobolevEmbedding.integrable_mul_of_sq
        (aestronglyMeasurable_const (b := (1 : ℝ))) hsqrt (by simp) hsqi
    exact (hg.const_mul C₁).mono' hF_meas (hae.mono fun y hy ↦ hpoint y hy.1 hy.2)
  have hf_eq : (∫ y in T, F y) = ∫ y in T, I y := by
    have hh' : IntegrableOn (fun y ↦ ⟪planarTranslation w i y,G₀ ‖y‖ * GLSolvability.vortex w y⟫_ℝ) T :=
      (hI_int.sub hFin).congr_fun (fun y _ ↦ by change I y - F y = _; unfold F; ring) measurableSet_ball
    rw [show F = (fun y ↦ I y - ⟪planarTranslation w i y,G₀ ‖y‖ * GLSolvability.vortex w y⟫_ℝ) from rfl,
      integral_sub hI_int hh',integral_radial_translation_zero hw i M G₀,sub_zero]
  rw [coreMoment_deriv hstat hw hmod hc hh]
  change (∫ y in U, I y) ^ 2 ≤ _
  rw [hcut,← hf_eq]
  refine (disc_measurement_sq_le (M := M) (C := C₁) (by unfold C₁ Hχ; positivity)
    (hIQ.mono_set hTU) (hae.mono fun y hy ↦ hQ y (hTU hy.1))
    (hae.mono fun y hy ↦ hpoint y hy.1 hy.2)).trans ?_
  gcongr
  refine (setIntegral_mono_set hIQ ((ae_restrict_mem measurableSet_ball).mono (fun y hy ↦ hQ y hy)) (Filter.Eventually.of_forall hTU)).trans ?_
  unfold Q
  have hsum₁ := integral_add ((hIJ.const_mul B.ε⁻¹).add hI₀)
    ((hI₁'.integrableOn (s := U)).const_mul (δ ^ 2))
  have hsum₂ := integral_add (hIJ.const_mul B.ε⁻¹) hI₀
  simp only [Pi.add_apply] at hsum₁ hsum₂
  rw [hsum₁,hsum₂,integral_const_mul,integral_const_mul]
  have hQ₀' : (∫ y in U, Q₀ y) ≤ splitEnergy w B.R η := by
    rw [← DiscPhase.splitEnergy_agree hR₀ hz]
    unfold splitEnergy
    exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg hR₀.le fun r hr ↦ mul_nonneg (sq_nonneg _) hr.1)
  have hQ₁' : (∫ y in U, Q₁ y) = ∫ y in V, ‖η y‖ ^ 2 := by
    rw [show Q₁ = V.indicator (fun y ↦ ‖η y‖ ^ 2) from rfl,integral_indicator measurableSet_ball,
      Measure.restrict_restrict measurableSet_ball,inter_eq_left.mpr hVT]
  rw [hQ₁']
  exact add_le_add (add_le_add le_rfl hQ₀') le_rfl

end GPFilament.Projections

end
