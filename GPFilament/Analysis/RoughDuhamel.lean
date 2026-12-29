/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.RoughFourier
import GPFilament.Analysis.MildEquation
import all GPFilament.Analysis.SchrodingerCompactData
import all GPFilament.Analysis.SchrodingerFourier
import all GPFilament.Analysis.SchrodingerFourierDecay
import Mathlib.MeasureTheory.Integral.Prod

/-! # The Fourier form of Duhamel's formula for smooth functions -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Function FourierTransform TemperedDistribution InnerProductSpace
open scoped ContDiff Topology ComplexConjugate Laplacian BesselPotentialSpace SchwartzMap Real Interval

namespace GPFilament.Rough

open Schrodinger

set_option maxHeartbeats 1500000

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => ℝ³ × ℝ
local notation "L²" => Lp ℂ 2 (volume : Measure ℝ³)

private theorem flowSymbol_eq_rate (c t : ℝ) (ξ : ℝ³) :
    flowSymbol c t ξ = Complex.exp (rate c ξ * (t : ℂ)) := by
  unfold flowSymbol rate symbol
  congr 1
  push_cast
  ring

private theorem spectral_duhamel {T : ℝ} (c : ℝ) (ξ : ℝ³)
    {w g : ℝ → ℂ} (hg : Continuous g) (h₀ : w 0 = 0)
    (hw : ∀ s ∈ Icc 0 T, HasDerivWithinAt w (rate c ξ * w s + sourceFactor c * g s) (Icc 0 T) s)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    w t = ∫ s in 0..t, flowSymbol c (t-s) ξ * (sourceFactor c * g s) := by
  let e (s : ℝ) := Complex.exp (-(rate c ξ * (s : ℂ)))
  have he (s : ℝ) : HasDerivAt e (-(rate c ξ) * e s) s := by
    have hr : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) 1 s := Complex.ofRealCLM.hasFDerivAt.hasDerivAt
    have hh : HasDerivAt (fun r : ℝ ↦ -(rate c ξ * (r : ℂ))) (-(rate c ξ)) s := by
      convert (hr.const_mul (rate c ξ)).neg using 1
      rw [mul_one]
    simpa only [e,mul_comm (Complex.exp _) (-rate c ξ)] using hh.cexp
  have hew (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivWithinAt (fun r ↦ e r * w r) (e s * (sourceFactor c * g s)) (Icc 0 T) s := by
    convert (he s).hasDerivWithinAt.mul (hw s hs) using 1
    ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (fun s hs ↦ (hew s ⟨hs.1,hs.2.trans ht.2⟩).continuousWithinAt.mono (Icc_subset_Icc_right ht.2))
    (fun s hs ↦ (hew s ⟨hs.1.le,hs.2.le.trans ht.2⟩).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)))
    (((Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).neg)).mul
      (continuous_const.mul hg)).intervalIntegrable 0 t)
  rw [h₀,mul_zero,sub_zero] at hint
  have hex (s : ℝ) :
      flowSymbol c t ξ * e s = flowSymbol c (t-s) ξ := by
    dsimp only [e]
    rw [flowSymbol_eq_rate, flowSymbol_eq_rate, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have ht' : flowSymbol c t ξ * e t = 1 := by
    rw [hex,sub_self,flowSymbol_eq_rate,Complex.ofReal_zero,mul_zero,Complex.exp_zero]
  calc
    w t = flowSymbol c t ξ * (e t * w t) := by rw [← mul_assoc,ht',one_mul]
    _ = _ := by
      rw [← hint, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s _
      change flowSymbol c t ξ * (e s * (sourceFactor c * g s)) = _
      rw [← mul_assoc,hex]

private def compactSlice {K : Set ℝ³} (hK : IsCompact K) {W : P → ℂ} (hW : ContDiff ℝ ∞ W)
    (hWs : ∀ x ∉ K, ∀ t, W (x,t) = 0) (t : ℝ) : 𝓢(ℝ³, ℂ) :=
  (HasCompactSupport.of_support_subset_isCompact hK (fun x hx ↦
    Classical.not_not.mp (fun hn ↦ hx (hWs x hn t)))).toSchwartzMap
    (hW.comp (contDiff_id.prodMk contDiff_const))

private theorem compactSlice_apply {K : Set ℝ³} (hK : IsCompact K) {W : P → ℂ} (hW : ContDiff ℝ ∞ W)
    (hWs : ∀ x ∉ K, ∀ t, W (x,t) = 0) (t : ℝ) (x : ℝ³) :
    compactSlice hK hW hWs t x = W (x,t) := rfl

private theorem continuousOn_compactSliceLp {K : Set ℝ³} (hK : IsCompact K) {T : ℝ}
    {W : P → ℂ} (hW : ContDiff ℝ ∞ W) (hWs : ∀ x ∉ K, ∀ t, W (x,t) = 0) :
    ContinuousOn (fun s ↦ (compactSlice hK hW hWs s).toLp 2 (volume : Measure ℝ³)) (Icc 0 T) := by
  obtain ⟨M,hM⟩ := (hK.prod (isCompact_Icc (a := 0) (b := T))).exists_bound_of_continuousOn hW.continuous.continuousOn
  intro t ht
  let v (s : ℝ) := compactSlice hK hW hWs s
  have hp (s : ℝ) := (v s).memLp 2 (by simp) (volume : Measure ℝ³)
  have hEq (s : ℝ) : (v s).toLp 2 (volume : Measure ℝ³) = (hp s).toLp (v s) := by
    simp only [SchwartzMap.toLp,dite_eq_right (by simp : (2 : ENNReal) ≠ 0)]
  have hi : Integrable (K.indicator fun _ : ℝ³ ↦ (2 * max 0 M)^2) :=
    (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet
  have hz : Tendsto (fun s ↦ (hp s).toLp (v s)) (𝓝[Icc 0 T] t) (𝓝 ((hp t).toLp (v t))) := by
    apply tendsto_toLp_of_dominated hp (hp t) hi
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact ae_of_all _ fun x ↦ by
        change ‖W (x,s) - W (x,t)‖^2 ≤ _
        by_cases hx : x ∈ K
        · rw [indicator_of_mem hx]
          apply pow_le_pow_left₀ (norm_nonneg _) _ 2
          exact (norm_sub_le _ _).trans (by linarith [hM (x,s) ⟨hx,hs⟩,hM (x,t) ⟨hx,ht⟩,le_max_right 0 M])
        · simp [hx,hWs x hx]
    · refine ae_of_all _ fun x ↦ ?_
      exact (hW.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt.continuousWithinAt
  change Tendsto (fun s ↦ (v s).toLp 2 (volume : Measure ℝ³)) _ (𝓝 ((v t).toLp 2 (volume : Measure ℝ³)))
  simpa only [hEq] using hz

private theorem compact_fourier_free_ode {K : Set ℝ³} (hK : IsCompact K) {T c : ℝ} (hc : 0 < c)
    {W G : P → ℂ} (hW : ContDiff ℝ ∞ W) (hG : ContDiff ℝ ∞ G)
    (hWs : ∀ x ∉ K, ∀ s, W (x,s) = 0) (hGs : ∀ x ∉ K, ∀ s, G (x,s) = 0)
    (he : ∀ x s, s ∈ Icc 0 T → Complex.I * c * timeDerivative W (x,s) +
      (Δ fun y ↦ W (y,s)) x = G (x,s)) (ξ : ℝ³) (s : ℝ) (hs : s ∈ Icc 0 T) :
    HasDerivAt (fun r ↦ spatialFourier W (ξ,r))
      (rate c ξ * spatialFourier W (ξ,s) + sourceFactor c * spatialFourier G (ξ,s)) s := by
  let f := compactSlice hK hW hWs s
  let g := compactSlice hK hG hGs s
  let d := compactSlice hK (timeDerivative_smooth hW) (timeDerivative_support hWs) s
  have hde : (Complex.I * (c : ℂ)) • d + Δ f = g := by
    ext x
    rw [add_apply,smul_apply, SchwartzMap.laplacian_apply]
    change Complex.I * c * timeDerivative W (x,s) + (Δ fun y ↦ W (y,s)) x = _
    exact he x s hs
  have hF := congrArg (fun q : 𝓢(ℝ³, ℂ) ↦ 𝓕 q ξ) hde
  have hr : (fun x : ℝ³ ↦ ‖x‖^2).HasTemperateGrowth := by fun_prop
  rw [FourierAdd.fourier_add, fourier_smul, SchwartzMap.laplacian_eq_fourierMultiplierCLM, fourier_smul,
    SchwartzMap.fourierMultiplierCLM_apply, fourier_fourierInv_eq] at hF
  simp only [add_apply,smul_apply,SchwartzMap.smulLeftCLM_apply_apply hr] at hF
  change Complex.I * c * spatialFourier (timeDerivative W) (ξ,s) +
    (-(2 * π)^2) • (‖ξ‖^2 • spatialFourier W (ξ,s)) = spatialFourier G (ξ,s) at hF
  have hh : ContDiff ℝ ∞ (fun r ↦ spatialFourier W (ξ,r)) :=
    (spatialFourier_smooth hK hW hWs).comp (contDiff_const.prodMk contDiff_id)
  have hd := (hh.differentiable (by simp) s).hasDerivAt
  change HasDerivAt _ (timeDerivative (spatialFourier W) (ξ,s)) _ at hd
  rw [timeDerivative_fourier hK hW hWs] at hd
  convert hd using 1
  unfold rate sourceFactor symbol
  have hcn : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  calc
    _ = (-Complex.I / (c : ℂ)) *
        (spatialFourier G (ξ,s) - (-(2 * π)^2) • (‖ξ‖^2 • spatialFourier W (ξ,s))) := by
      simp only [Complex.real_smul]
      push_cast
      ring
    _ = _ := by
      rw [← hF,add_sub_cancel_right]
      have hi : (-Complex.I / (c : ℂ)) * (Complex.I * (c : ℂ)) = 1 := by
        calc
          _ = -(Complex.I ^ 2) * ((c : ℂ)⁻¹ * c) := by rw [div_eq_mul_inv]; ring
          _ = 1 := by rw [Complex.I_sq, inv_mul_cancel₀ hcn]; norm_num
      rw [← mul_assoc,hi,one_mul]

private theorem compact_duhamel {K : Set ℝ³} (hK : IsCompact K) {T c : ℝ} (hc : 0 < c)
    {W G : P → ℂ} (hW : ContDiff ℝ ∞ W) (hG : ContDiff ℝ ∞ G)
    (hWs : ∀ x ∉ K, ∀ s, W (x,s) = 0) (hGs : ∀ x ∉ K, ∀ s, G (x,s) = 0)
    (h₀ : ∀ x, W (x,0) = 0)
    (he : ∀ x s, s ∈ Icc 0 T → Complex.I * c * timeDerivative W (x,s) +
      (Δ fun y ↦ W (y,s)) x = G (x,s))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (compactSlice hK hW hWs t).toLp 2 (volume : Measure ℝ³) =
      ∫ s in 0..t, schrodingerFlow c (t-s) (sourceFactor c •
        (compactSlice hK hG hGs s).toLp 2 (volume : Measure ℝ³)) := by
  let w := compactSlice hK hW hWs
  let g := compactSlice hK hG hGs
  let H (s : ℝ) : L² := sourceFactor c • (g s).toLp 2 (volume : Measure ℝ³)
  let U (s : ℝ) := schrodingerFlow c (t-s) (H s)
  have hg' : ContinuousOn (fun s ↦ (g s).toLp 2 (volume : Measure ℝ³)) (Icc 0 t) :=
    (continuousOn_compactSliceLp hK hG hGs (T := T)).mono (Icc_subset_Icc_right ht.2)
  have hH : ContinuousOn H (Icc 0 t) := by
    suffices ContinuousOn ((fun _ : ℝ ↦ sourceFactor c) • fun s ↦
        (g s).toLp 2 (volume : Measure ℝ³)) (Icc 0 t) by exact this
    exact continuousOn_const.smul hg'
  have hHI : Integrable H ((volume : Measure ℝ).restrict (Ioc 0 t)) :=
    (hH.intervalIntegrable_of_Icc ht.1 (μ := volume)).1
  have hU : IntegrableOn U (Ioc 0 t) volume := integrable_flow_comp hHI c t
  let L : L² →L[ℂ] 𝓢'(ℝ³, ℂ) :=
    Lp.toTemperedDistributionCLM ℂ volume 2 ∘L fourierCLM ℂ L²
  have hL : Injective L := by
    exact (LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot).comp
      (Lp.fourierTransformₗᵢ ℝ³ ℂ).injective
  change (w t).toLp 2 (volume : Measure ℝ³) = ∫ s in 0..t, U s
  apply hL
  ext u
  let ℓ : L² →L[ℂ] ℂ := PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ u ∘L L
  change ℓ ((w t).toLp 2 (volume : Measure ℝ³)) = ℓ (∫ s in 0..t, U s)
  rw [intervalIntegral.integral_of_le ht.1, ← ℓ.integral_comp_comm hU]
  let V (p : ℝ³ × ℝ) := u p.1 * (flowSymbol c (t-p.2) p.1 *
    (sourceFactor c * spatialFourier G p))
  have hleft : ℓ ((w t).toLp 2 (volume : Measure ℝ³)) =
      ∫ ξ, u ξ * spatialFourier W (ξ,t) := by
    simp only [ℓ,L,ContinuousLinearMap.comp_apply,PointwiseConvergenceCLM.evalCLM_apply,
      Lp.toTemperedDistributionCLM_apply, fourierCLM_apply]
    rw [SchwartzMap.toLp_fourier_eq, Lp.toTemperedDistribution_toLp_eq]
    exact SchwartzMap.toTemperedDistributionCLM_apply_apply volume _ _
  have hright (s : ℝ) : ℓ (U s) = ∫ ξ, V (ξ,s) := by
    change ((𝓕 (U s) : L²) : 𝓢'(ℝ³, ℂ)) u = _
    unfold U H schrodingerFlow fourierMul
    rw [fourier_fourierInv_eq, Lp.toTemperedDistribution_apply, fourier_smul,
      SchwartzMap.toLp_fourier_eq]
    apply integral_congr_ae
    have hmul := memLp_mul (flowSymbol_meas c (t-s))
      (ae_of_all _ fun ξ ↦ (flowSymbol_norm c (t-s) ξ).le)
      (sourceFactor c • (𝓕 (g s)).toLp 2 (volume : Measure ℝ³))
    filter_upwards [coe_mulL2 hmul, Lp.coeFn_smul (sourceFactor c) ((𝓕 (g s)).toLp 2 (volume : Measure ℝ³)),
      (𝓕 (g s)).coeFn_toLp (p := 2) (by simp) (volume : Measure ℝ³)] with ξ h₁ h₂ h₃
    change u ξ * (mulL2 (flowSymbol c (t-s))
      (sourceFactor c • (𝓕 (g s)).toLp 2 (volume : Measure ℝ³)) : ℝ³ → ℂ) ξ = _
    rw [h₁,h₂,Pi.smul_apply,h₃]
    rfl
  have hV : Continuous V := by
    have hWf := (spatialFourier_smooth hK hG hGs).continuous
    have hf : Continuous (fun p : P ↦ flowSymbol c (t-p.2) p.1) := by unfold flowSymbol; fun_prop
    exact (u.continuous.comp continuous_fst).mul (hf.mul (continuous_const.mul hWf))
  obtain ⟨B,hB,hBD⟩ := spatialFourier_pow_bound (T := T) hK hG hGs 0
  let μ := (volume : Measure ℝ).restrict (Ioc 0 t)
  have hVi : Integrable V ((volume : Measure ℝ³).prod μ) := by
    rw [integrable_prod_iff' hV.aestronglyMeasurable]
    have hb (s : ℝ) (hs : s ∈ Ioc 0 t) (ξ : ℝ³) :
        ‖V (ξ,s)‖ ≤ (‖sourceFactor c‖ * B) * ‖u ξ‖ := by
      dsimp only [V]
      simp only [norm_mul, flowSymbol_norm, one_mul]
      have h := hBD ξ s ⟨hs.1.le,hs.2.trans ht.2⟩
      simp only [pow_zero,one_mul] at h
      rw [mul_comm _ ‖u ξ‖]
      gcongr
    have hi : Integrable (fun ξ ↦ (‖sourceFactor c‖ * B) * ‖u ξ‖) (volume : Measure ℝ³) :=
      (u.integrable (μ := volume)).norm.const_mul (‖sourceFactor c‖ * B)
    constructor
    · exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
        hi.mono' (hV.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
          (ae_of_all _ (hb s hs))
    · have hcont : AEStronglyMeasurable (fun s ↦ ∫ ξ, ‖V (ξ,s)‖) μ :=
        hV.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
      refine (integrable_const (∫ ξ, (‖sourceFactor c‖ * B) * ‖u ξ‖)).mono' hcont ?_
      refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_
      rw [Real.norm_of_nonneg (integral_nonneg (fun _ ↦ norm_nonneg _))]
      have hs' : Integrable (fun ξ ↦ V (ξ,s)) (volume : Measure ℝ³) :=
        hi.mono' (hV.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
          (ae_of_all _ (hb s hs))
      exact integral_mono hs'.norm hi (hb s hs)
  rw [hleft]
  change _ = ∫ s, ℓ (U s) ∂μ
  simp_rw [hright]
  rw [← integral_prod_symm V hVi, integral_prod V hVi]
  apply integral_congr_ae
  refine ae_of_all _ fun ξ ↦ ?_
  have hW₀ : spatialFourier W (ξ,0) = 0 := by
    rw [spatialFourier,Real.fourier_eq']
    simp [h₀]
  have hscalar := spectral_duhamel c ξ
    ((spatialFourier_smooth hK hG hGs).continuous.comp (continuous_const.prodMk continuous_id)) hW₀
    (fun s hs ↦ (compact_fourier_free_ode hK hc hW hG hWs hGs he ξ s hs).hasDerivWithinAt) ht
  change u ξ * spatialFourier W (ξ,t) = ∫ s, V (ξ,s) ∂μ
  rw [hscalar, intervalIntegral.integral_of_le ht.1]
  rw [← integral_const_mul]
  rfl

end GPFilament.Rough

end
