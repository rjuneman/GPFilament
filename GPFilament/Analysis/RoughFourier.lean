/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace

/-! # Fourier multipliers for the mild Schrödinger equation -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Function FourierTransform TemperedDistribution
open scoped ContDiff Topology ComplexConjugate Laplacian BesselPotentialSpace SchwartzMap Real

namespace GPFilament

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²" => Lp ℂ 2 (volume : Measure ℝ³)

/-- Multiplication by a function on `L²(ℝ³)`, with value zero outside its natural domain. -/
def mulL2 (g : ℝ³ → ℂ) (φ : L²) : L² :=
  open Classical in if h : MemLp (fun x ↦ g x * φ x) 2 volume then h.toLp else 0

/-- The Fourier multiplier with symbol `g` on `L²(ℝ³)`. -/
def fourierMul (g : ℝ³ → ℂ) (φ : L²) : L² :=
  𝓕⁻ (mulL2 g (𝓕 φ))

/-- The inclusion of `H¹(ℝ³)` in `L²(ℝ³)`. -/
def sobolevToL2 (f : H^{1}(ℝ³)) : L² :=
  fourierMul (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)) f.toLp

/-- The group `e^{itΔ/c}` on `L²(ℝ³)`. -/
def schrodingerFlow (c t : ℝ) (φ : L²) : L² :=
  fourierMul (fun ξ ↦ Complex.exp (-(4 * π ^ 2 * ‖ξ‖ ^ 2 * t / c : ℝ) * Complex.I)) φ

namespace Rough

theorem memLp_mul {g : ℝ³ → ℂ} (hg : AEStronglyMeasurable g volume)
    {C : ℝ} (hC : ∀ᵐ x ∂volume, ‖g x‖ ≤ C) (φ : L²) :
    MemLp (fun x ↦ g x * φ x) 2 volume := by
  apply (((Lp.memLp φ).norm).const_smul C).mono' (hg.mul (Lp.memLp φ).aestronglyMeasurable)
  filter_upwards [hC] with x hx
  simpa only [norm_mul, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] using
    mul_le_mul_of_nonneg_right hx (norm_nonneg (φ x))

theorem coe_mulL2 {g : ℝ³ → ℂ} {φ : L²} (h : MemLp (fun x ↦ g x * φ x) 2 volume) :
    (mulL2 g φ : ℝ³ → ℂ) =ᵐ[volume] fun x ↦ g x * φ x := by
  rw [mulL2, dite_eq_left h]
  exact h.coeFn_toLp

theorem norm_mulL2_le {g : ℝ³ → ℂ} (hg : AEStronglyMeasurable g volume)
    {C : ℝ} (hC₀ : 0 ≤ C) (hC : ∀ᵐ x ∂volume, ‖g x‖ ≤ C) (φ : L²) :
    ‖mulL2 g φ‖ ≤ C * ‖φ‖ := by
  rw [← Real.norm_of_nonneg hC₀, ← norm_smul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [coe_mulL2 (memLp_mul hg hC φ), Lp.coeFn_smul C φ, hC] with x hx hy hz
  rw [hx,hy,Pi.smul_apply,norm_mul,norm_smul,Real.norm_of_nonneg hC₀]
  exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)

def mulL2CLM {g : ℝ³ → ℂ} (hg : AEStronglyMeasurable g volume)
    {C : ℝ} (hC₀ : 0 ≤ C) (hC : ∀ᵐ x ∂volume, ‖g x‖ ≤ C) : L² →L[ℂ] L² :=
  LinearMap.mkContinuous
    { toFun := mulL2 g
      map_add' := fun φ ψ ↦ by
        apply Lp.ext
        filter_upwards [coe_mulL2 (memLp_mul hg hC (φ + ψ)), coe_mulL2 (memLp_mul hg hC φ),
          coe_mulL2 (memLp_mul hg hC ψ), Lp.coeFn_add φ ψ,
          Lp.coeFn_add (mulL2 g φ) (mulL2 g ψ)] with x h₁ h₂ h₃ h₄ h₅
        simp only [h₁,h₂,h₃,h₄,h₅,Pi.add_apply,mul_add]
      map_smul' := fun z φ ↦ by
        apply Lp.ext
        filter_upwards [coe_mulL2 (memLp_mul hg hC (z • φ)), coe_mulL2 (memLp_mul hg hC φ),
          Lp.coeFn_smul z φ, Lp.coeFn_smul z (mulL2 g φ)] with x h₁ h₂ h₃ h₄
        simp only [RingHom.id_apply,h₁,h₂,h₃,h₄,Pi.smul_apply,smul_eq_mul]
        ring }
    C (norm_mulL2_le hg hC₀ hC)

theorem mulL2_toDistr {g : ℝ³ → ℂ} (hg : g.HasTemperateGrowth) {φ : L²}
    (h : MemLp (fun x ↦ g x * φ x) 2 volume) :
    (mulL2 g φ : 𝓢'(ℝ³, ℂ)) = smulLeftCLM ℂ g (φ : 𝓢'(ℝ³, ℂ)) := by
  ext u
  simp only [Lp.toTemperedDistribution_apply, smulLeftCLM_apply_apply, SchwartzMap.smulLeftCLM_apply_apply hg]
  apply integral_congr_ae
  filter_upwards [coe_mulL2 h] with x hx
  rw [hx]
  simp only [smul_eq_mul]
  ring

def inclusionSymbol (ξ : ℝ³) : ℂ := ((1 + ‖ξ‖ ^ 2) ^ (-(1 / 2) : ℝ) : ℝ)

theorem inclusionSymbol_growth : inclusionSymbol.HasTemperateGrowth :=
  Complex.ofRealCLM.hasTemperateGrowth.comp
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ³ (-(1 / 2)))

theorem inclusionSymbol_bound (x : ℝ³) : ‖inclusionSymbol x‖ ≤ 1 := by
  rw [inclusionSymbol, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖x‖]) (by norm_num)

def sobolevIncl : H^{1}(ℝ³) →L[ℂ] L² :=
  fourierInvCLM ℂ L² ∘L
    mulL2CLM inclusionSymbol_growth.1.continuous.aestronglyMeasurable zero_le_one
      (ae_of_all _ inclusionSymbol_bound) ∘L
    fourierCLM ℂ L² ∘L (BesselPotentialSpace.toLpₗᵢ ℝ³ ℂ 1 2).toLinearIsometry.toContinuousLinearMap

theorem sobolevIncl_apply (f : H^{1}(ℝ³)) : sobolevIncl f = sobolevToL2 f := by
  simp only [sobolevIncl, ContinuousLinearMap.comp_apply, fourierInvCLM_apply, fourierCLM_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    BesselPotentialSpace.toLpₗᵢ_apply, sobolevToL2, fourierMul]
  congr 1

end Rough

/-- The inclusion does not change the distribution. -/
theorem sobolevToL2_toDistr (f : H^{1}(ℝ³)) : (sobolevToL2 f : 𝓢'(ℝ³, ℂ)) = f.toDistr := by
  apply (fourierEquiv ℂ 𝓢'(ℝ³, ℂ)).injective
  change 𝓕 (sobolevToL2 f : 𝓢'(ℝ³, ℂ)) = 𝓕 f.toDistr
  rw [Lp.fourier_toTemperedDistribution_eq]
  change ((𝓕 (𝓕⁻ (mulL2 Rough.inclusionSymbol (𝓕 f.toLp))) : L²) : 𝓢'(ℝ³, ℂ)) = _
  rw [fourier_fourierInv_eq, Rough.mulL2_toDistr Rough.inclusionSymbol_growth
    (Rough.memLp_mul Rough.inclusionSymbol_growth.1.continuous.aestronglyMeasurable
      (ae_of_all _ Rough.inclusionSymbol_bound) _)]
  rw [← Lp.fourier_toTemperedDistribution_eq]
  have he : besselPotential ℝ³ ℂ (-1) f.toLp = f.toDistr :=
    BesselPotentialSpace.besselPotential_neg_toLp_eq
  rw [← he, fourier_besselPotential_eq_smulLeftCLM_fourier_apply]
  congr 2
  ext x
  unfold Rough.inclusionSymbol
  norm_num [neg_div]

namespace Rough

theorem sobolevToL2_injective : Injective sobolevToL2 := by
  intro f g h
  apply BesselPotentialSpace.ext
  rw [← sobolevToL2_toDistr, ← sobolevToL2_toDistr, h]

theorem norm_toLp_eq_sqrt {f : ℝ³ → ℂ} (hf : MemLp f 2 volume) :
    ‖hf.toLp f‖ = √(∫ x, ‖f x‖ ^ 2) := by
  rw [Lp.norm_toLp, hf.eLpNorm_eq_integral_rpow_norm (by simp) (by simp), Real.sqrt_eq_rpow]
  norm_num [ENNReal.toReal_ofReal]
  positivity

theorem tendsto_toLp_of_dominated {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {f : ι → ℝ³ → ℂ} {g : ℝ³ → ℂ} (hf : ∀ i, MemLp (f i) 2 volume) (hg : MemLp g 2 volume)
    {B : ℝ³ → ℝ} (hB : Integrable B)
    (hdom : ∀ᶠ i in l, ∀ᵐ x ∂volume, ‖f i x - g x‖ ^ 2 ≤ B x)
    (hlim : ∀ᵐ x ∂volume, Tendsto (fun i ↦ f i x) l (𝓝 (g x))) :
    Tendsto (fun i ↦ (hf i).toLp (f i)) l (𝓝 (hg.toLp g)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hi := tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure ℝ³))
    (F := fun i x ↦ ‖f i x - g x‖ ^ 2) (f := fun _ ↦ 0) B
    (.of_forall fun i ↦ ((hf i).sub hg).aestronglyMeasurable.norm.pow _)
    (hdom.mono fun i hi ↦ hi.mono fun x hx ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)])
    hB (hlim.mono fun x hx ↦ by simpa using ((hx.sub (tendsto_const_nhds (x := g x))).norm.pow 2))
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hi
  change Tendsto (fun i ↦ √(∫ x, ‖f i x - g x‖ ^ 2)) l (𝓝 (√(∫ _ : ℝ³, (0 : ℝ)))) at hs
  simpa only [integral_zero, Real.sqrt_zero, dist_eq_norm,
    ← MemLp.toLp_sub, norm_toLp_eq_sqrt, Pi.sub_apply] using hs

theorem tendsto_mulL2 {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {g : ι → ℝ³ → ℂ} {g₀ : ℝ³ → ℂ} {C : ℝ} (_hC : 0 ≤ C)
    (hg : ∀ i, AEStronglyMeasurable (g i) volume) (hg₀ : AEStronglyMeasurable g₀ volume)
    (hb : ∀ i, ∀ x, ‖g i x‖ ≤ C) (hb₀ : ∀ x, ‖g₀ x‖ ≤ C)
    (hlim : ∀ x, Tendsto (fun i ↦ g i x) l (𝓝 (g₀ x))) (φ : L²) :
    Tendsto (fun i ↦ mulL2 (g i) φ) l (𝓝 (mulL2 g₀ φ)) := by
  have hp i := memLp_mul (hg i) (ae_of_all _ (hb i)) φ
  have hp₀ := memLp_mul hg₀ (ae_of_all _ hb₀) φ
  have hd : Integrable (fun x ↦ (2 * C)^2 * ‖φ x‖^2) :=
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp φ).aestronglyMeasurable).mp (Lp.memLp φ)).const_mul _
  have hs := tendsto_toLp_of_dominated hp hp₀ hd
    (.of_forall fun i ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ (hlim x).mul_const (φ x))
  · simpa only [mulL2, dite_eq_left (hp _), dite_eq_left hp₀] using hs
  · rw [← mul_pow, ← sub_mul, norm_mul]
    apply pow_le_pow_left₀ (by positivity) _ 2
    exact mul_le_mul_of_nonneg_right
      ((norm_sub_le _ _).trans (by linarith [hb i x, hb₀ x])) (norm_nonneg _)

def flowSymbol (c t : ℝ) (ξ : ℝ³) : ℂ :=
  Complex.exp (-(4 * π ^ 2 * ‖ξ‖ ^ 2 * t / c : ℝ) * Complex.I)

theorem flowSymbol_norm (c t : ℝ) (ξ : ℝ³) : ‖flowSymbol c t ξ‖ = 1 := by
  rw [flowSymbol, Complex.norm_exp, Complex.mul_re]
  simp only [Complex.I_re, Complex.I_im, Complex.neg_im, Complex.ofReal_im, mul_zero, neg_zero,
    zero_mul, sub_zero, Real.exp_zero]

theorem flowSymbol_meas (c t : ℝ) : AEStronglyMeasurable (flowSymbol c t) volume := by
  apply Continuous.aestronglyMeasurable
  unfold flowSymbol
  fun_prop

theorem continuous_flow (c : ℝ) (φ : L²) : Continuous (fun t ↦ schrodingerFlow c t φ) := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  apply continuous_fourierInv.continuousAt.tendsto.comp
  apply tendsto_mulL2 zero_le_one (flowSymbol_meas c) (flowSymbol_meas c t)
    (fun s ξ ↦ (flowSymbol_norm c s ξ).le) (fun ξ ↦ (flowSymbol_norm c t ξ).le)
  intro ξ
  have hg : Continuous (fun s ↦ flowSymbol c s ξ) := by unfold flowSymbol; fun_prop
  exact hg.continuousAt

theorem norm_flow (c t : ℝ) (φ : L²) : ‖schrodingerFlow c t φ‖ = ‖φ‖ := by
  have hb : ∀ᵐ x ∂volume, ‖flowSymbol c t x‖ ≤ 1 :=
    ae_of_all _ fun x ↦ (flowSymbol_norm c t x).le
  have hm := memLp_mul (flowSymbol_meas c t) hb (𝓕 φ)
  change ‖(Lp.fourierTransformₗᵢ ℝ³ ℂ).symm (mulL2 (flowSymbol c t) (𝓕 φ))‖ = ‖φ‖
  rw [LinearIsometryEquiv.norm_map, ← Lp.norm_fourier_eq φ]
  apply le_antisymm <;> apply Lp.norm_le_norm_of_ae_le <;>
    filter_upwards [coe_mulL2 hm] with x hx <;>
    simp [hx, flowSymbol_norm]

def flowCLM (c t : ℝ) : L² →L[ℂ] L² :=
  fourierInvCLM ℂ L² ∘L mulL2CLM (flowSymbol_meas c t) zero_le_one
    (ae_of_all _ fun ξ ↦ (flowSymbol_norm c t ξ).le) ∘L fourierCLM ℂ L²

theorem flowCLM_apply (c t : ℝ) (φ : L²) : flowCLM c t φ = schrodingerFlow c t φ := by
  simp only [flowCLM, ContinuousLinearMap.comp_apply, fourierInvCLM_apply, fourierCLM_apply,
    schrodingerFlow, fourierMul]
  congr 1

theorem flow_add_time (c t s : ℝ) (φ : L²) :
    schrodingerFlow c (t + s) φ = schrodingerFlow c t (schrodingerFlow c s φ) := by
  unfold schrodingerFlow fourierMul
  rw [fourier_fourierInv_eq]
  congr 1
  apply Lp.ext
  have h (r : ℝ) (u : L²) := coe_mulL2
    (memLp_mul (flowSymbol_meas c r) (ae_of_all _ fun ξ ↦ (flowSymbol_norm c r ξ).le) u)
  filter_upwards [h (t+s) (𝓕 φ), h s (𝓕 φ), h t (mulL2 (flowSymbol c s) (𝓕 φ))] with ξ h₀ h₁ h₂
  change (mulL2 (flowSymbol c (t+s)) (𝓕 φ) : ℝ³ → ℂ) ξ =
    (mulL2 (flowSymbol c t) (mulL2 (flowSymbol c s) (𝓕 φ)) : ℝ³ → ℂ) ξ
  rw [h₀,h₂,h₁, ← mul_assoc]
  unfold flowSymbol
  rw [← Complex.exp_add]
  congr 3
  push_cast
  ring

theorem continuous_family_apply {ι : Type*} [TopologicalSpace ι] {L : ι → L² →L[ℂ] L²}
    {C : ℝ} (hC : ∀ i u, ‖L i u‖ ≤ C * ‖u‖)
    (hL : ∀ u, Continuous (fun i ↦ L i u)) :
    Continuous (fun p : ι × L² ↦ L p.1 p.2) := by
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h₁ := tendsto_iff_norm_sub_tendsto_zero.mp (continuous_snd.continuousAt (x := p))
  have h₂ := tendsto_iff_norm_sub_tendsto_zero.mp
    (((hL p.2).comp continuous_fst).continuousAt (x := p))
  have hsum : Tendsto (fun q : ι × L² ↦ C * ‖q.2 - p.2‖ + ‖L q.1 p.2 - L p.1 p.2‖) (𝓝 p) (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero,add_zero] using (h₁.const_mul C).add h₂
  apply squeeze_zero (fun q ↦ norm_nonneg _) _ hsum
  intro q
  calc
    ‖L q.1 q.2 - L p.1 p.2‖ ≤ ‖L q.1 q.2 - L q.1 p.2‖ + ‖L q.1 p.2 - L p.1 p.2‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add_left (by rw [← map_sub]; exact hC _ _) _

theorem continuous_flow_apply (c : ℝ) : Continuous (fun p : ℝ × L² ↦ schrodingerFlow c p.1 p.2) := by
  simp_rw [← flowCLM_apply]
  apply continuous_family_apply (C := 1)
  · intro t u
    rw [flowCLM_apply, norm_flow, one_mul]
  · intro u
    simpa only [flowCLM_apply] using continuous_flow c u

theorem star_sub_L2 (u v : L²) : star (u - v) = star u - star v := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (u-v), Lp.coeFn_star u, Lp.coeFn_star v,
    Lp.coeFn_sub u v, Lp.coeFn_sub (star u) (star v)] with x h₀ h₁ h₂ h₃ h₄
  simp only [h₀,h₁,h₂,h₃,h₄, Pi.star_apply, Pi.sub_apply, star_sub]

theorem norm_star_L2 (u : L²) : ‖star u‖ = ‖u‖ := by
  apply le_antisymm <;> apply Lp.norm_le_norm_of_ae_le <;>
    filter_upwards [Lp.coeFn_star u] with x hx <;>
    simp [hx]

theorem continuous_star_L2 : Continuous (star : L² → L²) := by
  apply Isometry.continuous
  apply Isometry.of_dist_eq
  intro u v
  rw [dist_eq_norm, dist_eq_norm, ← star_sub_L2, norm_star_L2]

theorem sobolevToL2_norm_le (f : H^{1}(ℝ³)) : ‖sobolevToL2 f‖ ≤ ‖f‖ := by
  change ‖(Lp.fourierTransformₗᵢ ℝ³ ℂ).symm (mulL2 inclusionSymbol (𝓕 f.toLp))‖ ≤ ‖f‖
  rw [LinearIsometryEquiv.norm_map, ← BesselPotentialSpace.norm_fourier_toLp_eq]
  simpa only [one_mul] using norm_mulL2_le inclusionSymbol_growth.1.continuous.aestronglyMeasurable
    zero_le_one (ae_of_all _ inclusionSymbol_bound) (𝓕 f.toLp)

end Rough

end GPFilament

end
