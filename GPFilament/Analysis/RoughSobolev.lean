/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.RoughFourier
public import GPFilament.Analysis.SobolevBasic
import all GPFilament.Analysis.FreeSchrodinger
import all GPFilament.Analysis.SobolevCutoff

/-! # Comparison of the smooth jet norm and the completed Sobolev norm -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Function FourierTransform TemperedDistribution InnerProductSpace
open scoped ContDiff Topology ComplexConjugate Laplacian BesselPotentialSpace SchwartzMap Real

namespace GPFilament.Rough

open LineDeriv

set_option maxHeartbeats 600000

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²" => Lp ℂ 2 (volume : Measure ℝ³)

theorem toDistr_injective : Injective (fun f : L² ↦ (f : 𝓢'(ℝ³, ℂ))) :=
  LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot

def schwartzSobolev (f : 𝓢(ℝ³, ℂ)) : H^{1}(ℝ³) :=
  f.memSobolev.toBesselPotentialSpace

theorem schwartzSobolev_incl (f : 𝓢(ℝ³, ℂ)) : sobolevToL2 (schwartzSobolev f) = f.toLp 2 := by
  apply toDistr_injective
  dsimp only
  rw [sobolevToL2_toDistr, Lp.toTemperedDistribution_toLp_eq]
  exact (f.memSobolev (s := 1) (p := 2)).toBesselPotentialSpace_toDistr

theorem schwartzSobolev_sub (f g : 𝓢(ℝ³, ℂ)) :
    schwartzSobolev (f - g) = schwartzSobolev f - schwartzSobolev g := by
  apply sobolevToL2_injective
  rw [schwartzSobolev_incl, ← sobolevIncl_apply, map_sub]
  simp only [sobolevIncl_apply,schwartzSobolev_incl]
  exact (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ³)).map_sub f g

private def weightOne (x : ℝ³) : ℂ := ((1 + ‖x‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ)

private theorem weightOne_growth : weightOne.HasTemperateGrowth :=
  Complex.ofRealCLM.hasTemperateGrowth.comp (Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ³ _)

private theorem schwartzSobolev_fourier (f : 𝓢(ℝ³, ℂ)) :
    𝓕 (schwartzSobolev f).toLp = (SchwartzMap.smulLeftCLM ℂ weightOne (𝓕 f)).toLp 2 := by
  apply toDistr_injective
  dsimp only
  rw [← Lp.fourier_toTemperedDistribution_eq, ← (schwartzSobolev f).bessel_toDistr_eq_toLp,
    fourier_besselPotential_eq_smulLeftCLM_fourier_apply, Lp.toTemperedDistribution_toLp_eq]
  have hD : (schwartzSobolev f).toDistr = (f : 𝓢'(ℝ³, ℂ)) :=
    (f.memSobolev (s := 1) (p := 2)).toBesselPotentialSpace_toDistr
  change smulLeftCLM ℂ weightOne (𝓕 (schwartzSobolev f).toDistr) = _
  rw [hD]
  rw [TemperedDistribution.fourier_toTemperedDistributionCLM_eq]
  ext u
  simp only [smulLeftCLM_apply_apply, SchwartzMap.toTemperedDistributionCLM_apply_apply,
    SchwartzMap.smulLeftCLM_apply_apply weightOne_growth]
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦ by
    simp only [smul_eq_mul]
    ring

private theorem norm_schwartzLp_sq (f : 𝓢(ℝ³, ℂ)) :
    ‖f.toLp 2‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [SchwartzMap.toLp, dite_eq_right (by simp : (2 : ENNReal) ≠ 0), norm_toLp_eq_sqrt, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]

private theorem norm_schwartzSobolev_sq (f : 𝓢(ℝ³, ℂ)) :
    ‖schwartzSobolev f‖ ^ 2 = ∫ ξ, (1 + ‖ξ‖ ^ 2) * ‖𝓕 f ξ‖ ^ 2 := by
  rw [← BesselPotentialSpace.norm_fourier_toLp_eq, schwartzSobolev_fourier, norm_schwartzLp_sq]
  apply integral_congr_ae
  exact ae_of_all _ fun ξ ↦ by
    change ‖SchwartzMap.smulLeftCLM ℂ weightOne (𝓕 f) ξ‖^2 = _
    rw [SchwartzMap.smulLeftCLM_apply_apply weightOne_growth, smul_eq_mul, norm_mul, mul_pow]
    unfold weightOne
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]

private theorem norm_lineDeriv_sq (f : 𝓢(ℝ³, ℂ)) (v : ℝ³) :
    (∫ x, ‖fderiv ℝ f x v‖ ^ 2) =
      (2 * π)^2 * ∫ ξ, ‖inner ℝ ξ v‖^2 * ‖𝓕 f ξ‖^2 := by
  let d : 𝓢(ℝ³, ℂ) := lineDerivOp v f
  calc
    _ = ‖d.toLp 2‖^2 := by rw [norm_schwartzLp_sq]; rfl
    _ = ‖(𝓕 d).toLp 2 (volume : Measure ℝ³)‖^2 := by rw [← SchwartzMap.toLp_fourier_eq, Lp.norm_fourier_eq]
    _ = _ := by
      rw [norm_schwartzLp_sq, ← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun ξ ↦ by
        change ‖𝓕 (lineDerivOp v f) ξ‖^2 = _
        rw [SchwartzMap.fourier_lineDerivOp_eq]
        have hg : (fun x : ℝ³ ↦ inner ℝ x v).HasTemperateGrowth :=
          ((innerSL ℝ).flip v).hasTemperateGrowth
        rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hg]
        simp only [Complex.real_smul, smul_eq_mul, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Complex.norm_ofNat, Real.norm_of_nonneg Real.pi_pos.le]
        ring

private theorem derivative_sum (f : 𝓢(ℝ³, ℂ)) :
    (∑ i, ∫ x, ‖fderiv ℝ f x ((EuclideanSpace.basisFun (Fin 3) ℝ) i)‖^2) =
      (2 * π)^2 * ∫ ξ, ‖ξ‖^2 * ‖𝓕 f ξ‖^2 := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hi (i : Fin 3) : Integrable fun ξ : ℝ³ ↦ ‖inner ℝ ξ (e i)‖^2 * ‖𝓕 f ξ‖^2 := by
    let u := SchwartzMap.smulLeftCLM ℂ (inner ℝ · (e i)) (𝓕 f)
    have hu := (memLp_two_iff_integrable_sq_norm (u.memLp 2 (by simp)).aestronglyMeasurable).mp (u.memLp 2 (by simp))
    refine hu.congr (ae_of_all _ fun ξ ↦ ?_)
    change ‖u ξ‖^2 = _
    have hg : (fun x : ℝ³ ↦ inner ℝ x (e i)).HasTemperateGrowth :=
      ((innerSL ℝ).flip (e i)).hasTemperateGrowth
    dsimp only [u]
    rw [SchwartzMap.smulLeftCLM_apply_apply hg]
    simp only [Complex.real_smul,norm_mul,Complex.norm_real,mul_pow]
  change (∑ i, ∫ x, ‖fderiv ℝ f x (e i)‖^2) = _
  simp_rw [norm_lineDeriv_sq, ← Finset.mul_sum]
  congr 1
  rw [← integral_finsetSum _ (fun i _ ↦ hi i)]
  apply integral_congr_ae
  exact ae_of_all _ fun ξ ↦ by
    change (∑ i, ‖inner ℝ ξ (e i)‖^2 * ‖𝓕 f ξ‖^2) = _
    rw [← Finset.sum_mul, e.sum_sq_norm_inner_left]

theorem norm_comparison (f : 𝓢(ℝ³, ℂ)) :
    ‖schwartzSobolev f‖ ≤ hNorm 1 f ∧ hNorm 1 f ≤ 2 * π * ‖schwartzSobolev f‖ := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let L : ℝ := ∫ x, ‖f x‖^2
  let D : ℝ := ∫ x, ‖fderiv ℝ f x‖^2
  let S : ℝ := ∑ i, ∫ x, ‖fderiv ℝ f x (e i)‖^2
  let M : ℝ := ∫ ξ, ‖ξ‖^2 * ‖𝓕 f ξ‖^2
  have hL : 0 ≤ L := integral_nonneg fun _ ↦ sq_nonneg _
  have hD : Integrable (fun x ↦ ‖fderiv ℝ f x‖^2) := by
    let u := SchwartzMap.fderivCLM ℝ ℝ³ ℂ f
    exact (memLp_two_iff_integrable_sq_norm (u.memLp 2 (by simp)).aestronglyMeasurable).mp (u.memLp 2 (by simp))
  have he (i : Fin 3) : Integrable (fun x ↦ ‖fderiv ℝ f x (e i)‖^2) := by
    let u : 𝓢(ℝ³, ℂ) := lineDerivOp (e i) f
    exact (memLp_two_iff_integrable_sq_norm (u.memLp 2 (by simp)).aestronglyMeasurable).mp (u.memLp 2 (by simp))
  have hDS : D ≤ S := by
    rw [show S = ∫ x, ∑ i, ‖fderiv ℝ f x (e i)‖^2 from
      (integral_finsetSum _ (fun i _ ↦ he i)).symm]
    apply integral_mono hD (integrable_finsetSum _ fun i _ ↦ he i)
    intro x
    have H (y : ℝ³) : ‖fderiv ℝ f x y‖ ≤ (√(∑ i, ‖fderiv ℝ f x (e i)‖^2)) * ‖y‖ := by
      conv_lhs => rw [← e.sum_repr y]
      rw [map_sum]
      simp_rw [map_smul]
      refine (norm_sum_le _ _).trans ?_
      simp_rw [norm_smul]
      exact (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans_eq (by
        rw [show (∑ i, ‖e.repr y i‖ ^ 2) = ‖y‖^2 from by
          rw [← e.sum_sq_norm_inner_right y]; simp [e.repr_apply_apply],
          Real.sqrt_sq (norm_nonneg y),mul_comm])
    have hn := (fderiv ℝ f x).opNorm_le_bound (Real.sqrt_nonneg _) H
    simpa only [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] using
      pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hSD : S ≤ 3 * D := by
    dsimp only [S,D]
    rw [← integral_const_mul, ← integral_finsetSum _ (fun i _ ↦ he i)]
    apply integral_mono (integrable_finsetSum _ fun i _ ↦ he i) (hD.const_mul 3)
    intro x
    calc
      _ ≤ ∑ _ : Fin 3, ‖fderiv ℝ f x‖^2 := by
        apply Finset.sum_le_sum
        intro i _
        apply pow_le_pow_left₀ (norm_nonneg _) _ 2
        simpa [e.norm_eq_one] using (fderiv ℝ f x).le_opNorm (e i)
      _ = _ := by simp
  have hS : S = (2 * π)^2 * M := derivative_sum f
  have hB : ‖schwartzSobolev f‖^2 = L + M := by
    have hf := (memLp_two_iff_integrable_sq_norm ((𝓕 f).memLp 2 (by simp)).aestronglyMeasurable).mp ((𝓕 f).memLp 2 (by simp))
    let u := SchwartzMap.smulLeftCLM ℂ weightOne (𝓕 f)
    have hu := (memLp_two_iff_integrable_sq_norm (u.memLp 2 (by simp)).aestronglyMeasurable).mp (u.memLp 2 (by simp))
    have hm : Integrable (fun ξ ↦ ‖ξ‖^2 * ‖𝓕 f ξ‖^2) := by
      apply (hu.sub hf).congr
      exact ae_of_all _ fun ξ ↦ by
        change ‖u ξ‖^2 - ‖𝓕 f ξ‖^2 = _
        dsimp only [u]
        rw [SchwartzMap.smulLeftCLM_apply_apply weightOne_growth, smul_eq_mul, norm_mul,
          mul_pow, weightOne, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
          ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
        ring
    rw [norm_schwartzSobolev_sq]
    simp_rw [add_mul, one_mul]
    rw [integral_add hf hm, ← norm_schwartzLp_sq, ← SchwartzMap.toLp_fourier_eq, Lp.norm_fourier_eq,
      norm_schwartzLp_sq]
  have hN : hNorm 1 f ^ 2 = L + D := by
    unfold hNorm
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)]
    simp [Finset.sum_range_succ, norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one, L, D]
  have hP : 0 < 2 * π := by positivity
  have hP₃ : 3 ≤ (2 * π)^2 := by nlinarith [Real.one_le_pi_div_two, sq_nonneg (π - 3)]
  have hM : M ≤ D := by
    have hD₀ : 0 ≤ D := integral_nonneg fun _ ↦ sq_nonneg _
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hP)
    calc
      _ = S := hS.symm
      _ ≤ 3 * D := hSD
      _ ≤ _ := mul_le_mul_of_nonneg_right hP₃ hD₀
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) (Sobolev.hNorm_nonneg _ _)).mp
    rw [hB,hN]
    exact add_le_add_right hM _
  · apply (sq_le_sq₀ (Sobolev.hNorm_nonneg _ _) (by positivity)).mp
    rw [mul_pow,hN,hB,mul_add]
    exact add_le_add (le_mul_of_one_le_left hL (by linarith)) (hDS.trans_eq hS)

theorem memLp_smooth {f : ℝ³ → ℂ} (hf : IsSobolevSmooth f) : MemLp f 2 volume :=
  (memLp_two_iff_integrable_sq_norm hf.1.continuous.aestronglyMeasurable).mpr
    (by simpa only [norm_iteratedFDeriv_zero] using hf.2 0)

def smoothToL2 {f : ℝ³ → ℂ} (hf : IsSobolevSmooth f) : L² := (memLp_smooth hf).toLp f

theorem norm_smoothToL2_le {f : ℝ³ → ℂ} (hf : IsSobolevSmooth f) (m : ℕ) :
    ‖smoothToL2 hf‖ ≤ hNorm m f := by
  rw [smoothToL2,norm_toLp_eq_sqrt]
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (Sobolev.hNorm_nonneg _ _)).mp
  rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  simpa only [norm_iteratedFDeriv_zero] using
    Sobolev.jet_integral_le_hNorm_sq (Nat.zero_le m) f

private def cutSchwartz {f : ℝ³ → ℂ} (hf : IsSobolevSmooth f) (n : ℕ) : 𝓢(ℝ³, ℂ) :=
  ((GPFilament.cutoff_compact n).mul_right (f' := f)).toSchwartzMap
    ((GPFilament.cutoff_smooth n).mul hf.1)

private theorem cutSchwartz_eq {f : ℝ³ → ℂ} (hf : IsSobolevSmooth f) (n : ℕ) :
    (cutSchwartz hf n : ℝ³ → ℂ) = GPFilament.cutoff n * f := rfl

private theorem cutSchwartz_cauchy {f : ℝ³ → ℂ} (hf : IsSobolevSmooth f) :
    CauchySeq (fun n ↦ schwartzSobolev (cutSchwartz hf n)) := by
  apply Metric.cauchySeq_iff.mpr
  intro δ hδ
  obtain ⟨N,hN⟩ := Schrodinger.cutInit_cauchy hf 1 (half_pos hδ)
  refine ⟨N,fun n hn m hm ↦ ?_⟩
  rw [dist_eq_norm, ← schwartzSobolev_sub]
  refine ((norm_comparison (cutSchwartz hf n - cutSchwartz hf m)).1.trans ?_).trans_lt (half_lt_self hδ)
  change hNorm 1 ((cutSchwartz hf n : ℝ³ → ℂ) - (cutSchwartz hf m : ℝ³ → ℂ)) ≤ _
  rw [cutSchwartz_eq,cutSchwartz_eq]
  exact hN n hn m hm

@[no_expose] def smoothSobolev {f : ℝ³ → ℂ} (hf : IsSobolevSmooth f) : H^{1}(ℝ³) :=
  Classical.choose (cauchySeq_tendsto_of_complete (cutSchwartz_cauchy hf))

private theorem cutSchwartz_tendsto {f : ℝ³ → ℂ} (hf : IsSobolevSmooth f) :
    Tendsto (fun n ↦ schwartzSobolev (cutSchwartz hf n)) atTop (𝓝 (smoothSobolev hf)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete (cutSchwartz_cauchy hf))

theorem smoothSobolev_incl {f : ℝ³ → ℂ} (hf : IsSobolevSmooth f) :
    sobolevToL2 (smoothSobolev hf) = smoothToL2 hf := by
  have hh := (sobolevIncl.continuous.tendsto _).comp (cutSchwartz_tendsto hf)
  have he (n : ℕ) : sobolevIncl (schwartzSobolev (cutSchwartz hf n)) =
      (cutSchwartz hf n).toLp 2 (volume : Measure ℝ³) :=
    (sobolevIncl_apply _).trans (schwartzSobolev_incl _)
  have h₁ : Tendsto (fun n ↦ (cutSchwartz hf n).toLp 2 (volume : Measure ℝ³)) atTop
      (𝓝 (sobolevToL2 (smoothSobolev hf))) :=
    (sobolevIncl_apply _ ▸ hh).congr he
  apply tendsto_nhds_unique h₁
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h₂ : Tendsto (fun n ↦ hNorm 1 (GPFilament.weight false n * f)) atTop (𝓝 0) :=
    GPFilament.cutoff_norm_limit hf false 1
  apply squeeze_zero (fun n ↦ norm_nonneg _) _ h₂
  intro n
  have he : smoothToL2 hf - (cutSchwartz hf n).toLp 2 (volume : Measure ℝ³) =
      smoothToL2 (Schrodinger.cutInit_error_smooth hf n) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (smoothToL2 hf) ((cutSchwartz hf n).toLp 2 (volume : Measure ℝ³)),
      (memLp_smooth hf).coeFn_toLp, (cutSchwartz hf n).coeFn_toLp (p := 2) (by simp),
      (memLp_smooth (Schrodinger.cutInit_error_smooth hf n)).coeFn_toLp] with x hx₀ hx₁ hx₂ hx₃
    rw [hx₀, Pi.sub_apply]
    change (↑(smoothToL2 hf) : ℝ³ → ℂ) x - ((cutSchwartz hf n).toLp 2 (volume : Measure ℝ³) : ℝ³ → ℂ) x = _
    rw [smoothToL2, smoothToL2, hx₁, hx₂, hx₃]
    rw [cutSchwartz_eq]
    change f x - GPFilament.cutoff n x * f x = (1 - GPFilament.cutoff n x) * f x
    ring
  rw [norm_sub_rev, he]
  exact norm_smoothToL2_le _ 1

theorem norm_comparison_smooth {f : ℝ³ → ℂ} (hf : IsSobolevSmooth f) :
    ‖smoothSobolev hf‖ ≤ hNorm 1 f ∧ hNorm 1 f ≤ 2 * π * ‖smoothSobolev hf‖ := by
  have h₁ := (cutSchwartz_tendsto hf).norm
  have h₂ : Tendsto (fun n ↦ hNorm 1 (cutSchwartz hf n)) atTop (𝓝 (hNorm 1 f)) := by
    apply (GPFilament.cutoff_norm_limit hf true 1).congr
    intro n
    rw [cutSchwartz_eq]
    rfl
  exact ⟨le_of_tendsto_of_tendsto' h₁ h₂ fun n ↦ (norm_comparison _).1,
    le_of_tendsto_of_tendsto' h₂ (h₁.const_mul (2 * π)) fun n ↦ (norm_comparison _).2⟩

theorem smoothSobolev_sub {f g : ℝ³ → ℂ} (hf : IsSobolevSmooth f) (hg : IsSobolevSmooth g)
    (hd : IsSobolevSmooth (f-g)) :
    smoothSobolev hd = smoothSobolev hf - smoothSobolev hg := by
  apply sobolevToL2_injective
  rw [← sobolevIncl_apply (smoothSobolev hf - smoothSobolev hg), map_sub]
  simp only [sobolevIncl_apply, smoothSobolev_incl]
  exact (memLp_smooth hf).toLp_sub (memLp_smooth hg) |>.symm

end GPFilament.Rough

end
