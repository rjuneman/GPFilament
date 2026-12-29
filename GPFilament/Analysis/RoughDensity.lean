/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.RoughSlab
import all GPFilament.Analysis.RoughSlab
import all GPFilament.Analysis.RoughSobolev
import all GPFilament.Analysis.Calculus
import all GPFilament.Analysis.SchrodingerPicard
import all GPFilament.Analysis.Sobolev
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-! # Density of smooth forcing in the time L¹ space -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Function FourierTransform TemperedDistribution InnerProductSpace
open scoped ContDiff Topology ComplexConjugate Laplacian BesselPotentialSpace SchwartzMap Real

namespace GPFilament.Rough

open Schrodinger Sobolev

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => ℝ³ × ℝ
local notation "H¹" => H^{1}(ℝ³)
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Set.Icc (0 : ℝ) T)

def slabMeasure (T : ℝ) : Measure ℝ := (volume : Measure ℝ).restrict (Ioc 0 T)
local notation "L¹" T => Lp H¹ 1 (slabMeasure T)

private theorem schwartz_sobolevSmooth (f : 𝓢(ℝ³, ℂ)) : IsSobolevSmooth f := by
  refine ⟨f.smooth ⊤, fun k ↦ ?_⟩
  have hi : Integrable (fun x ↦ ‖iteratedFDeriv ℝ k f x‖) (volume : Measure ℝ³) := by
    simpa only [pow_zero,one_mul] using f.integrable_pow_mul_iteratedFDeriv volume 0 k
  refine (hi.const_mul (SchwartzMap.seminorm ℝ 0 k f)).mono'
    (((f.smooth ⊤).continuous_iteratedFDeriv (m := k) (by simp)).norm.pow 2).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _),pow_two]
  exact mul_le_mul_of_nonneg_right (f.norm_iteratedFDeriv_le_seminorm ℝ k x) (norm_nonneg _)

private theorem dense_schwartzSobolev : DenseRange schwartzSobolev := by
  let E := BesselPotentialSpace.toLpₗᵢ ℝ³ ℂ 1 2
  have hd := (SchwartzMap.denseRange_toLpCLM (E := ℝ³) (F := ℂ) (p := 2) (μ := (volume : Measure ℝ³)) ENNReal.ofNat_ne_top)
  refine Dense.mono ?_ ((E.symm.surjective.denseRange).comp hd E.symm.continuous)
  rintro _ ⟨f,rfl⟩
  let g := SchwartzMap.fourierMultiplierCLM ℂ inclusionSymbol f
  use g
  apply BesselPotentialSpace.ext
  have hD : (schwartzSobolev g).toDistr = (g : 𝓢'(ℝ³, ℂ)) :=
    (g.memSobolev (s := 1) (p := 2)).toBesselPotentialSpace_toDistr
  rw [hD]
  dsimp only [E,Function.comp_apply]
  rw [← TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq inclusionSymbol_growth,
    BesselPotentialSpace.toLpₗᵢ_symm_apply, SchwartzMap.toLpCLM_apply, Lp.toTemperedDistribution_toLp_eq]
  unfold besselPotential
  congr 2
  ext x
  unfold inclusionSymbol
  norm_num [neg_div]

private theorem bounded_time_coeff {T : ℝ} (hT : 0 < T) {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) :
    IsSlabBounded T (fun _ s ↦ g s) := by
  let L : P →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ³ ℝ
  have hs : ContDiff ℝ ∞ (g ∘ L) := hg.comp L.contDiff
  refine ⟨hs.contDiffOn, fun k ↦ ?_⟩
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn
    (hg.continuous_iteratedFDeriv (m := k) (by simp)).continuousOn
  refine ⟨max 0 B * ‖L‖^k,fun x s hst ↦ ?_⟩
  change ‖iteratedFDerivWithin ℝ k (g ∘ L) (slab T) (x,s)‖ ≤ _
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (slab_uniqueDiff hT) (hs.of_le (by simp)).contDiffAt
    ⟨mem_univ _,hst⟩, L.iteratedFDeriv_comp_right hg (x,s) (by simp)]
  have he := (iteratedFDeriv ℝ k g s).norm_compContinuousLinearMap_le (fun _ ↦ L)
  simp only [Finset.prod_const, Finset.card_univ,Fintype.card_fin] at he
  exact he.trans (mul_le_mul_of_nonneg_right ((hB s hst).trans (le_max_right _ _)) (by positivity))

private theorem product_slab {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (f : 𝓢(ℝ³, ℂ)) : IsSlabSobolev T (fun x s ↦ (g s : ℂ) * f x) :=
  slab_multiplier hT (bounded_time_coeff hT (Complex.ofRealCLM.contDiff.comp hg))
    (constant_slab hT (schwartz_sobolevSmooth f))

private theorem product_slab_eq {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (f : 𝓢(ℝ³, ℂ)) {s : ℝ} (hs : s ∈ Icc 0 T) :
    slabSobolev hT (product_slab hT hg f) s = g s • schwartzSobolev f := by
  apply sobolevToL2_injective
  rw [slabSobolev_apply hT _ hs,smoothSobolev_incl]
  have hsmul : (g s : ℝ) • schwartzSobolev f = (↑(g s) : ℂ) • schwartzSobolev f := rfl
  rw [hsmul,← sobolevIncl_apply,map_smul,sobolevIncl_apply,schwartzSobolev_incl]
  apply Lp.ext
  filter_upwards [(memLp_smooth (smooth_slab_slice hT (product_slab hT hg f) hs)).coeFn_toLp,
    Lp.coeFn_smul ((g s : ℝ) : ℂ) (f.toLp 2 (volume : Measure ℝ³)),
    f.coeFn_toLp (p := 2) (by simp) (volume : Measure ℝ³)] with x h₁ h₂ h₃
  simp only [smoothToL2,h₁,h₂,h₃,Pi.smul_apply,smul_eq_mul]

theorem integrable_slabSobolev {T : ℝ} (hT : 0 < T) {F : ℝ³ → ℝ → ℂ}
    (hF : IsSlabSobolev T F) : Integrable (slabSobolev hT hF) (slabMeasure T) :=
  ((continuousOn_slabSobolev hT hF).intervalIntegrable_of_Icc hT.le (μ := volume)).1

def smoothPaths {T : ℝ} (hT : 0 < T) : Set (L¹ T) :=
  {u | ∃ (F : ℝ³ → ℝ → ℂ) (hF : IsSlabSobolev T F), u =ᵐ[slabMeasure T] slabSobolev hT hF}

private theorem slabSobolev_add {T : ℝ} (hT : 0 < T) {F G : ℝ³ → ℝ → ℂ}
    (hF : IsSlabSobolev T F) (hG : IsSlabSobolev T G) (s : ℝ) (hs : s ∈ Icc 0 T) :
    slabSobolev hT (slab_add hT hF hG) s = slabSobolev hT hF s + slabSobolev hT hG s := by
  apply sobolevToL2_injective
  rw [← sobolevIncl_apply (slabSobolev hT hF s + slabSobolev hT hG s),map_add]
  simp only [sobolevIncl_apply,slabSobolev_apply hT _ hs,smoothSobolev_incl,smoothToL2]
  exact ((memLp_smooth (smooth_slab_slice hT hF hs)).toLp_add
    (memLp_smooth (smooth_slab_slice hT hG hs))).symm

theorem dense_smoothPaths {T : ℝ} (hT : 0 < T) : Dense (smoothPaths hT) := by
  let μ := slabMeasure T
  have hfinite : IsFiniteMeasure μ := ⟨by simp [μ,slabMeasure, Real.volume_Ioc]⟩
  have hclosure : IsClosed (closure (smoothPaths hT)) := isClosed_closure
  apply Lp.induction (by simp : (1 : ENNReal) ≠ ⊤)
    (fun u : L¹ T ↦ u ∈ closure (smoothPaths hT)) _ _ hclosure
  · intro c s hs hμs
    let i := indicatorConstLp (μ := μ) 1 hs hμs.ne (1 : ℝ)
    let L (v : H¹) := ContinuousLinearMap.toSpanSingleton ℝ v
    let I : H¹ →L[ℝ] L¹ T := ((ContinuousLinearMap.lsmul ℝ ℝ (E := H¹)).flip.compLpL₂ 1 μ).flip i
    have hI (v : H¹) : I v = indicatorConstLp (μ := μ) 1 hs hμs.ne v := by
      apply Lp.ext
      filter_upwards [(L v).coeFn_compLp i,indicatorConstLp_coeFn (μ := μ) (p := 1) (hs := hs) (hμs := hμs.ne) (c := (1 : ℝ)),
        indicatorConstLp_coeFn (μ := μ) (p := 1) (hs := hs) (hμs := hμs.ne) (c := v)] with r hr hi hv
      change ((L v).compLp i : ℝ → H¹) r = _
      rw [hr,hv,show i r = s.indicator (fun _ ↦ (1:ℝ)) r from hi]
      by_cases h : r ∈ s <;> simp [h,L]
    change indicatorConstLp (μ := μ) 1 hs hμs.ne c ∈ _
    rw [← hI]
    apply dense_schwartzSobolev.induction_on (p := fun v ↦ I v ∈ closure (smoothPaths hT)) c
      (hclosure.preimage I.continuous)
    intro f
    let J := (L (schwartzSobolev f)).compLpL (p := 1) (μ := μ)
    have hJ : J i = I (schwartzSobolev f) := rfl
    rw [← hJ]
    refine map_mem_closure (t := smoothPaths hT) J.continuous
      (Lp.dense_hasCompactSupport_contDiff (μ := μ) (p := 1) (by simp) i) ?_
    intro u hu
    obtain ⟨g,hg,_,hg'⟩ := hu
    refine ⟨fun x s ↦ (g s : ℂ) * f x, product_slab hT hg' f, ?_⟩
    filter_upwards [(L (schwartzSobolev f)).coeFn_compLp u,hg,ae_restrict_mem (μ := volume)
      (measurableSet_Ioc (a := (0:ℝ)) (b := T))] with r hr hg₀ hr₀
    change ((L (schwartzSobolev f)).compLp u : ℝ → H¹) r = _
    rw [hr,hg₀,product_slab_eq hT hg' f ⟨hr₀.1.le,hr₀.2⟩]
    rfl
  · intro f g hf hg _ hf' hg'
    refine map_mem_closure₂ continuous_add hf' hg' ?_
    rintro u ⟨U,hU,hu⟩ v ⟨V,hV,hv⟩
    refine ⟨U+V,slab_add hT hU hV, ?_⟩
    filter_upwards [Lp.coeFn_add u v,hu,hv,ae_restrict_mem (μ := volume)
      (measurableSet_Ioc (a := (0:ℝ)) (b := T))] with r hr hu' hv' hr'
    rw [hr,Pi.add_apply,hu',hv',slabSobolev_add hT hU hV r ⟨hr'.1.le,hr'.2⟩]

theorem approximate_slabSobolev {T : ℝ} (hT : 0 < T) {F : ℝ → H¹}
    (hF : IntervalIntegrable F volume 0 T) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (G : ℝ³ → ℝ → ℂ) (hG : IsSlabSobolev T G),
      (∫ s in 0..T, ‖slabSobolev hT hG s - F s‖) < δ := by
  have hf : Integrable F (slabMeasure T) := hF.1
  obtain ⟨u,hu,hd⟩ := Metric.mem_closure_iff.mp (dense_smoothPaths hT (hf.toL1 F)) δ hδ
  obtain ⟨G,hG,hg⟩ := hu
  refine ⟨G,hG, ?_⟩
  rw [intervalIntegral.integral_of_le hT.le]
  have hEq : dist (hf.toL1 F) u =
      ∫ s, ‖slabSobolev hT hG s - F s‖ ∂slabMeasure T := by
    rw [dist_comm, L1.dist_eq_integral_dist]
    apply integral_congr_ae
    filter_upwards [hg,hf.coeFn_toL1] with s h₁ h₂
    exact congrArg₂ dist h₁ h₂ |>.trans (dist_eq_norm _ _)
  exact hEq ▸ hd

end GPFilament.Rough

end
