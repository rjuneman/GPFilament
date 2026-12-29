/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.Regional
public import GPFilament.Linear.RegionalTransition
import GPFilament.Linear.MovingCalculus

/-! # Slice estimates for the pairing in the tube -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Real InnerProductSpace
open scoped ContDiff InnerProductSpace

namespace GPFilament.TubePairing

open Regional DiscPhase

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def phaseSize (R : ℝ) (p : ℝ → ℝ) : ℝ :=
  (∫ r in (1 : ℝ)..R, p r * √(1 + Real.log (R/r)) * r) + √(∫ r in (1 : ℝ)..R, p r^2*r^3)

def amplitudeSize (R : ℝ) (q : ℝ → ℝ) : ℝ := √(∫ r in (1 : ℝ)..R, q r^2*r)

theorem phaseSize_nonneg {R : ℝ} (hR : 1 ≤ R) {p : ℝ → ℝ}
    (hp : ∀ r ∈ Icc 1 R, 0 ≤ p r) : 0 ≤ phaseSize R p :=
  add_nonneg (intervalIntegral.integral_nonneg hR fun r hr ↦
    mul_nonneg (mul_nonneg (hp r hr) (Real.sqrt_nonneg _)) (zero_le_one.trans hr.1)) (Real.sqrt_nonneg _)

theorem amplitudeSize_nonneg (R : ℝ) (q : ℝ → ℝ) : 0 ≤ amplitudeSize R q := Real.sqrt_nonneg _

private theorem on_closed_shell {R : ℝ} (y : ℝ²) (hy : y ∈ closedBall 0 R \ ball 0 1) :
    ‖y‖ ∈ Icc 1 R :=
  ⟨le_of_not_gt fun h ↦ hy.2 (mem_ball_zero_iff.mpr h),mem_closedBall_zero_iff.mp hy.1⟩

private theorem quotient_on_shell {w : ℝ → ℝ} (hw : IsVortexProfile w)
    {R : ℝ} {U : Set ℝ²} {z : ℝ² → ℂ} (hU : IsOpen U) (hRU : closedBall 0 R ⊆ U)
    (hz : ContDiffOn ℝ 1 z U) {y : ℝ²} (hy : y ∈ closedBall 0 R \ ball 0 1) :
    ContDiffAt ℝ 1 (planarQuotient w z) y :=
  quotient_smoothAt hw (norm_ne_zero_iff.mp (zero_lt_one.trans_le (on_closed_shell y hy).1).ne')
    (hz.contDiffAt (hU.mem_nhds (hRU hy.1)))

theorem disc_source_bounds {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ Cp ≥ 0, ∃ Cq ≥ 0, ∀ {R : ℝ}, 2 ≤ R → ∀ {p q : ℝ → ℝ},
      ContinuousOn p (Icc 1 R) → ContinuousOn q (Icc 1 R) →
      (∀ r ∈ Icc 1 R, 0 ≤ p r ∧ 0 ≤ q r) →
      ∀ {U : Set ℝ²} {z : ℝ² → ℂ}, IsOpen U → closedBall 0 R ⊆ U → ContDiffOn ℝ 1 z U →
      (∫ y in shell 1 R, (p ‖y‖ * |(planarQuotient w z y).re| + q ‖y‖ * |(planarQuotient w z y).im|)) ≤
        Cp * phaseSize R p * √(splitEnergy w R z + shellMass w R z) +
          Cq * amplitudeSize R q * √(splitEnergy w R z) := by
  obtain ⟨Cp,hp⟩ := disc_pairing hw
  obtain ⟨Cq,hq⟩ := disc_phaseEnergy hw
  refine ⟨max Cp 0,le_max_right ..,√(2*π)*√(max Cq 0),by positivity,?_⟩
  intro R hR p q hpcont hqcont hpq U z hU hRU hz
  have hR₁ : 1 ≤ R := by linarith
  let S := shell 1 R
  let A := closedBall (0:ℝ²) R \ ball 0 1
  let ψ := planarQuotient w z
  have hSA : S ⊆ A := sdiff_subset_sdiff_left ball_subset_closedBall
  have hA : IsCompact A := (isCompact_closedBall _ _).diff isOpen_ball
  have hAS : volume S < ⊤ := (measure_mono hSA).trans_lt hA.measure_lt_top
  have hψ : ContinuousOn ψ A := fun y hy ↦ (quotient_on_shell hw hU hRU hz hy).continuousAt.continuousWithinAt
  have hpc : ContinuousOn (fun y : ℝ² ↦ p ‖y‖) A := hpcont.comp continuous_norm.continuousOn on_closed_shell
  have hqc : ContinuousOn (fun y : ℝ² ↦ q ‖y‖) A := hqcont.comp continuous_norm.continuousOn on_closed_shell
  have hre := Complex.continuous_re.comp_continuousOn hψ
  have him := Complex.continuous_im.comp_continuousOn hψ
  have hP := hp R hR hpcont (continuousOn_const (c := (0:ℝ)))
    (fun r hr ↦ ⟨(hpq r hr).1,le_rfl⟩) hU hRU hz
  have hP' : (∫ y in S, p ‖y‖ * |(ψ y).re|) ≤ Cp * phaseSize R p * √(splitEnergy w R z + shellMass w R z) := by
    simpa [S,ψ,shell,phaseSize,shellMass] using hP
  have hEn := splitEnergy_nonneg w z (zero_le_one.trans hR₁)
  have hgrad : ContinuousOn (planarGradSq ψ) A := by
    have hD : ContinuousOn (fderiv ℝ ψ) A := fun y hy ↦
      ((quotient_on_shell hw hU hRU hz hy).continuousAt_fderiv (by simp)).continuousWithinAt
    unfold planarGradSq
    exact continuousOn_finsetSum _ fun i _ ↦ (hD.clm_apply continuousOn_const).norm.pow 2
  have hIm : (∫ y in S, (ψ y).im^2) ≤ max Cq 0 * splitEnergy w R z :=
    (setIntegral_mono_on (integrable_shell (him.pow 2)) (integrable_shell (hgrad.add (him.pow 2)))
      (measurable_shell _ _) (fun y _ ↦ le_add_of_nonneg_left (by unfold planarGradSq; positivity))).trans
      ((hq R hR₁ hU hRU hz).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hEn))
  have hQ := integral_cauchy hA (measurable_shell 1 R) hSA hAS hqc him
  have hrad : (∫ y in shell 1 R, q ‖y‖^2) = (2*π)*(∫ r in (1:ℝ)..R, q r^2*r) :=
    radial_shell_integral zero_le_one hR₁ (hqcont.pow 2)
  rw [hrad,Real.sqrt_mul Real.two_pi_pos.le] at hQ
  change (∫ y in S, |q ‖y‖| * |(ψ y).im|) ≤ _ at hQ
  rw [← setIntegral_congr_fun (μ := volume) (measurable_shell 1 R)
    (show EqOn (fun y ↦ q ‖y‖ * |(ψ y).im|) (fun y ↦ |q ‖y‖| * |(ψ y).im|) S from
      fun y hy ↦ by simp only [abs_of_nonneg (hpq _ (on_closed_shell y (hSA hy))).2])] at hQ
  have hQ' : (∫ y in S, q ‖y‖ * |(ψ y).im|) ≤ √(2*π)*√(max Cq 0)*amplitudeSize R q*√(splitEnergy w R z) := by
    refine hQ.trans ?_
    have h := Real.sqrt_le_sqrt hIm
    rw [Real.sqrt_mul (le_max_right Cq 0)] at h
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by unfold amplitudeSize; ring)
  have hiP : IntegrableOn (fun y ↦ p ‖y‖ * |(ψ y).re|) S := integrable_shell (hpc.mul hre.abs)
  have hiQ : IntegrableOn (fun y ↦ q ‖y‖ * |(ψ y).im|) S := integrable_shell (hqc.mul him.abs)
  change (∫ y in S, p ‖y‖ * |(ψ y).re| + q ‖y‖ * |(ψ y).im|) ≤ _
  rw [integral_add hiP hiQ]
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left Cp 0) (phaseSize_nonneg hR₁ fun r hr ↦ (hpq r hr).1))
    (Real.sqrt_nonneg (splitEnergy w R z + shellMass w R z))
  exact add_le_add (hP'.trans hm) hQ'

variable {w : ℝ → ℝ} {K : ℝ} {B : FilamentData} {t : ℝ}

theorem core_norm (H : IsStaticBackground w K B t)
    (hM : ∀ s (y : ℝ²), B.r₁ ≤ ‖y‖ → ‖y‖ ≤ 2*B.r₁ → ‖coreMultiplier B t w s y-1‖ ≤ 1/2)
    (h : ℝ³ → ℂ) (s : ℝ) {y : ℝ²} (hy : ‖y‖ ≤ 2*B.r₁) :
    ‖h (B.point t s y)‖ ≤ 2*‖B.reduced t w h s y‖ := by
  rw [reduced_eq_mul,norm_mul,norm_mul,norm_rotateBack,one_mul]
  have hm : 1/2 ≤ ‖coreMultiplier B t w s y‖ := by
    by_cases hr : ‖y‖ ≤ B.r₁
    · norm_num [coreMultiplier,cut_zero H (norm_nonneg y) hr]
    · let m := coreMultiplier B t w s y
      have hh := norm_sub_le m (m-1)
      rw [show m-(m-1)=1 by ring, norm_one] at hh
      have hsmall : ‖m-1‖ ≤ 1/2 := hM s y (le_of_not_ge hr) hy
      change 1/2 ≤ ‖m‖
      linarith
  nlinarith [mul_le_mul_of_nonneg_right hm (norm_nonneg (h (B.point t s y)))]

private theorem inner_mul_phase (G V ψ : ℂ) :
    ⟪G, (Complex.I*V)*ψ⟫_ℝ = ψ.re*⟪Complex.I*V,G⟫_ℝ-ψ.im*⟪V,G⟫_ℝ := by
  simp only [Moving.real_inner_complex,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]
  ring

theorem outer_source (H : IsStaticBackground w K B t) (hw : IsVortexProfile w)
    (hε : B.ε^(3/4:ℝ) ≤ 1/2) {h : ℝ³ → ℂ} (s : ℝ) {y : ℝ²}
    (hy : ‖y‖ < radius B) (hr : 2*B.r₁ ≤ ‖y‖) (G : ℂ) {a P Q : ℝ}
    (hP : |⟪Complex.I * B.V (B.point t s y) t,G⟫_ℝ| ≤ P* |a|)
    (hQ : |⟪B.V (B.point t s y) t,G⟫_ℝ| ≤ Q* |a|) :
    |⟪G,h (B.point t s y)⟫_ℝ| ≤
      |a| * (P* |(planarQuotient w (B.reduced t w h s) y).re| + Q* |(planarQuotient w (B.reduced t w h s) y).im|) := by
  have hr' : B.r₁ ≤ ‖y‖ := by linarith [(scales H).2.2.1]
  have hv : V B t (B.point t s y) ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [norm_V_point H s hy]
    exact ((half_pos (hw.pos ((scales H).2.2.1.trans_le hr'))).trans_le
      (modulus_bounds H hw hε s hy hr').1).ne'
  let ψ := planarQuotient w (B.reduced t w h s) y
  have he : h (B.point t s y) = (Complex.I*V B t (B.point t s y))*ψ := by
    dsimp only [ψ]
    rw [planarQuotient_eq H hw hε s hy hr]
    change h (B.point t s y) =
      (Complex.I*V B t (B.point t s y))*(h (B.point t s y)/(Complex.I*V B t (B.point t s y)))
    rw [mul_div_cancel₀ _ (mul_ne_zero Complex.I_ne_zero hv)]
  rw [he,inner_mul_phase]
  calc
    _ ≤ |ψ.re| * |⟪Complex.I*V B t (B.point t s y),G⟫_ℝ| +
          |ψ.im| * |⟪V B t (B.point t s y),G⟫_ℝ| := by
      simpa only [abs_mul,abs_neg,sub_eq_add_neg] using abs_add_le
        (ψ.re*⟪Complex.I*V B t (B.point t s y),G⟫_ℝ) (-(ψ.im*⟪V B t (B.point t s y),G⟫_ℝ))
    _ ≤ |ψ.re| * (P* |a|)+|ψ.im| * (Q* |a|) := by gcongr
    _ = _ := by ring

def coreSize (K : ℝ) : ℝ :=
  2*√((volume (closedBall (0:ℝ²) (4* |K|))).toReal)

theorem coreSize_nonneg (K : ℝ) : 0 ≤ coreSize K := by unfold coreSize; positivity

theorem slice_source (H : IsStaticBackground w K B t) (hw : IsVortexProfile w)
    (hε : B.ε^(3/4:ℝ) ≤ 1/2) {h : ℝ³ → ℂ} (hh : ContDiff ℝ ∞ h)
    (hM : ∀ s (y : ℝ²), B.r₁ ≤ ‖y‖ → ‖y‖ ≤ 2*B.r₁ → ‖coreMultiplier B t w s y-1‖ ≤ 1/2)
    (s : ℝ) {G : ℝ² → ℂ} {a k : ℝ} (hk : 0 ≤ k)
    (hG : ContinuousOn G (closedBall 0 B.R)) {p q : ℝ → ℝ}
    (hp : ContinuousOn p (Icc 1 B.R)) (hq : ContinuousOn q (Icc 1 B.R))
    (hpq : ∀ r ∈ Icc 1 B.R, 0 ≤ p r ∧ 0 ≤ q r)
    (hcore : ∀ y, ‖y‖ ≤ 2*B.r₁ → ‖G y‖ ≤ k* |a|)
    (houter : ∀ y, 2*B.r₁ ≤ ‖y‖ → ‖y‖ ≤ B.R →
      |⟪Complex.I*B.V (B.point t s y) t,G y⟫_ℝ| ≤ p ‖y‖* |a| ∧
        |⟪B.V (B.point t s y) t,G y⟫_ℝ| ≤ q ‖y‖* |a|) :
    let z := B.reduced t w h s
    (∫ y in ball 0 B.R, |⟪G y,h (B.point t s y)⟫_ℝ|) ≤
      coreSize K*k*(|a| * √(∫ y in ball 0 (4*B.r₁), ‖z y‖^2)) +
      |a| * (∫ y in shell 1 B.R, (p ‖y‖* |(planarQuotient w z y).re| + q ‖y‖* |(planarQuotient w z y).im|)) := by
  dsimp only
  let z := B.reduced t w h s
  let ψ := planarQuotient w z
  let f (y : ℝ²) := |⟪G y,h (B.point t s y)⟫_ℝ|
  let g (y : ℝ²) := p ‖y‖* |(ψ y).re| + q ‖y‖* |(ψ y).im|
  let S := ball (0:ℝ²) B.R
  let A := ball (0:ℝ²) (2*B.r₁)
  let M := ball (0:ℝ²) (4*B.r₁)
  have hr := (scales H).2.2.1
  have hR := (scales H).2.2.2.1
  have h₈ := (scales H).2.2.2.2.2
  have hA : A ⊆ S := ball_subset_ball (by linarith)
  have hAM : A ⊆ M := ball_subset_ball (by linarith)
  have hMR : 4*B.r₁ ≤ B.R := by linarith
  have hRU : closedBall (0:ℝ²) B.R ⊆ ball 0 (radius B) := by
    apply closedBall_subset_ball
    rw [(scales H).2.2.2.2.1]
    linarith
  have hz := contDiff_slice_reduced H hw hε hh s
  have hzM : ContinuousOn z (closedBall 0 (4*B.r₁)) :=
    hz.continuousOn.mono ((closedBall_subset_closedBall hMR).trans hRU)
  have hfcont : ContinuousOn f (closedBall 0 B.R) :=
    (hG.inner (hh.continuous.comp ((point_smooth H).continuous.comp
      (continuous_const.prodMk continuous_id))).continuousOn).abs
  have hf : IntegrableOn f S := (hfcont.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hnorm : IntegrableOn (fun y ↦ ‖z y‖) M :=
    (hzM.norm.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hcoreI : (∫ y in A, f y) ≤ coreSize K*k*(|a| * √(∫ y in M, ‖z y‖^2)) := by
    have h₁ := setIntegral_mono_on (hf.mono_set hA) ((hnorm.mono_set hAM).const_mul (2*k* |a|))
      measurableSet_ball (fun y hy ↦ ?_)
    · have h₂ : (∫ y in A, ‖z y‖) ≤ ∫ y in M, ‖z y‖ :=
        setIntegral_mono_set hnorm (.of_forall fun _ ↦ norm_nonneg _)
          (Filter.Eventually.of_forall fun _ hy ↦ hAM hy)
      have hvol : volume M < ⊤ := (measure_mono ball_subset_closedBall).trans_lt
        (isCompact_closedBall (0:ℝ²) (4*B.r₁)).measure_lt_top
      have hcs := integral_cauchy (isCompact_closedBall (0:ℝ²) (4*B.r₁))
        measurableSet_ball ball_subset_closedBall hvol (continuousOn_const (c := (1:ℝ))) hzM.norm
      simp only [abs_one,abs_norm,one_mul,one_pow,integral_const,smul_eq_mul,mul_one,
        measureReal_def,Measure.restrict_apply MeasurableSet.univ,univ_inter] at hcs
      have hrad : 4*B.r₁ ≤ 4* |K| :=
        mul_le_mul_of_nonneg_left (H.scales.2.2.2.2.2.2.1.trans (le_abs_self K)) (by norm_num)
      have hv : (volume M).toReal ≤ (volume (closedBall (0:ℝ²) (4* |K|))).toReal :=
        ENNReal.toReal_mono (isCompact_closedBall _ _).measure_lt_top.ne
          (measure_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall hrad)))
      rw [integral_const_mul] at h₁
      refine h₁.trans ((mul_le_mul_of_nonneg_left (h₂.trans hcs) (by positivity)).trans ?_)
      unfold coreSize
      have hs := Real.sqrt_le_sqrt hv
      calc
        _ ≤ (2*k* |a|)*(√((volume (closedBall (0:ℝ²) (4* |K|))).toReal)*√(∫ y in M, ‖z y‖^2)) := by gcongr
        _ = _ := by ring
    · have hy' := (mem_ball_zero_iff.mp hy).le
      calc
        f y ≤ ‖G y‖*‖h (B.point t s y)‖ := abs_real_inner_le_norm _ _
        _ ≤ (k* |a|)*(2*‖z y‖) := mul_le_mul (hcore y hy') (core_norm H hM h s hy')
          (norm_nonneg _) (by positivity)
        _ = _ := by ring
  have hsub : S \ A ⊆ shell 1 B.R := by
    intro y hy
    refine mem_shell.mpr ⟨?_,mem_ball_zero_iff.mp hy.1⟩
    have hy' : 2*B.r₁ ≤ ‖y‖ := le_of_not_gt fun h ↦ hy.2 (mem_ball_zero_iff.mpr h)
    linarith [H.scales.2.2.2.2.2.1]
  have hψ : ContinuousOn ψ (closedBall 0 B.R \ ball 0 1) := fun y hy ↦
    (quotient_on_shell hw isOpen_ball hRU (hz.of_le (by simp)) hy).continuousAt.continuousWithinAt
  have hg : IntegrableOn g (shell 1 B.R) :=
    integrable_shell (((hp.comp continuous_norm.continuousOn on_closed_shell).mul
      (Complex.continuous_re.comp_continuousOn hψ).abs).add
      ((hq.comp continuous_norm.continuousOn on_closed_shell).mul
        (Complex.continuous_im.comp_continuousOn hψ).abs))
  have houtI : (∫ y in S \ A, f y) ≤ |a| * (∫ y in shell 1 B.R, g y) := by
    have hmono := setIntegral_mono_on (hf.mono_set sdiff_subset) ((hg.mono_set hsub).const_mul |a|)
      (measurableSet_ball.diff measurableSet_ball) (fun y hy ↦ ?_)
    · rw [integral_const_mul] at hmono
      refine hmono.trans (mul_le_mul_of_nonneg_left (setIntegral_mono_set hg ?_ ?_) (abs_nonneg _))
      · filter_upwards [ae_restrict_mem (measurable_shell 1 B.R) (μ := volume)] with y hy
        obtain ⟨hl,hu⟩ := mem_shell.mp hy
        exact add_nonneg (mul_nonneg (hpq _ ⟨hl,hu.le⟩).1 (abs_nonneg _))
          (mul_nonneg (hpq _ ⟨hl,hu.le⟩).2 (abs_nonneg _))
      · exact Filter.Eventually.of_forall fun _ hy ↦ hsub hy
    · have hy₀ : 2*B.r₁ ≤ ‖y‖ := le_of_not_gt fun h ↦ hy.2 (mem_ball_zero_iff.mpr h)
      have hyR := (mem_ball_zero_iff.mp hy.1).le
      exact outer_source H hw hε s (mem_ball_zero_iff.mp (hRU (mem_closedBall_zero_iff.mpr hyR))) hy₀
        (G y) (houter y hy₀ hyR).1 (houter y hy₀ hyR).2
  change (∫ y in S, f y) ≤ _
  rw [← integral_inter_add_sdiff (t := A) measurableSet_ball hf,inter_eq_right.mpr hA]
  exact add_le_add hcoreI houtI

end GPFilament.TubePairing
