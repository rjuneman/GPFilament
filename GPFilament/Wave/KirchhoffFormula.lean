/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module
public import GPFilament.Wave.Kirchhoff
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import GPFilament.Analysis.TimeExtension
import GPFilament.Analysis.TimeExtensionWeights

/-! # The Kirchhoff integral for the three-dimensional wave equation -/

@[expose] public section
open MeasureTheory Set Metric Function Filter InnerProductSpace
open scoped ContDiff Laplacian Topology InnerProductSpace
set_option autoImplicit false
noncomputable section

namespace GPFilament
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "𝕊²" => Metric.sphere (0 : ℝ³) 1
local notation "σ" => Measure.toSphere (volume : Measure ℝ³)

/-- Kirchhoff's formula for the solution of `-ψ_tt + Δψ = F` with zero initial data. -/
def kirchhoff (F : ℝ³ → ℝ → ℝ) (x : ℝ³) (t : ℝ) : ℝ :=
  -(4 * Real.pi)⁻¹ * ∫ r in (0 : ℝ)..t, r * ∫ z : Metric.sphere (0 : ℝ³) 1,
    F (x + r • (z : ℝ³)) (t - r) ∂(volume : Measure ℝ³).toSphere
private theorem exists_smooth_extension {T : ℝ} (hT : 0 < T) {F : ℝ³ → ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ Icc 0 T)) :
    ∃ G : ℝ³ → ℝ → ℝ, ContDiff ℝ ∞ (uncurry G) ∧ ∀ x t, t ∈ Icc 0 T → G x t = F x t := by
  obtain ⟨a, ha⟩ := Prelim.exists_isExtensionWeight
  let η := T / 2
  have hη : 0 < η := half_pos hT
  let χ (x : ℝ) := 1 - Real.smoothTransition ((x - η / 2) / (η / 2))
  have hχ : Prelim.IsEndCutoff η χ := by
    refine ⟨contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _)), ?_, ?_⟩
    · intro x hx
      exact sub_eq_self.2 (Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (half_pos hη).le))
    · intro x hx
      exact sub_eq_zero.2 (Real.smoothTransition.one_of_one_le
        ((one_le_div (half_pos hη)).2 (by linarith))).symm
  have hf : ContDiffOn ℝ ∞ (uncurry fun t x ↦ F x t) (Icc 0 T ×ˢ univ) :=
    hF.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun _ hp ↦ ⟨mem_univ _, hp.1⟩
  let G (x : ℝ³) (t : ℝ) := Prelim.timeExtend a χ 0 T (F x) t
  refine ⟨G, (ha.contDiff_timeExtend hη (by dsimp [η]; linarith) hχ hf).comp (contDiff_snd.prodMk contDiff_fst), ?_⟩
  exact fun x t ht ↦ (Prelim.timeExtend_eq hη hχ (F x)).1 t ht
private theorem kirchhoff_congr {F G : ℝ³ → ℝ → ℝ} {T : ℝ}
    (h : ∀ x t, t ∈ Icc 0 T → F x t = G x t) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    kirchhoff F x t = kirchhoff G x t := by
  rw [kirchhoff, kirchhoff]; congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le ht.1] at hr
  dsimp only; congr 1
  exact integral_congr_ae (.of_forall fun z ↦ h _ _ ⟨sub_nonneg.mpr hr.2, by linarith [hr.1, ht.2]⟩)
private abbrev sphereMeasure : Measure ℝ³ := Measure.map (Subtype.val : 𝕊² → ℝ³) σ
private theorem sphere_restrict_eq :
    sphereMeasure.restrict (sphere (0 : ℝ³) 1) = sphereMeasure := by
  apply Measure.restrict_eq_self_of_ae_mem
  exact (ae_map_iff (p := fun z : ℝ³ ↦ z ∈ sphere (0 : ℝ³) 1)
    measurable_subtypeVal.aemeasurable isClosed_sphere.measurableSet).2
    (Filter.Eventually.of_forall fun z ↦ z.2)
private theorem integral_sphere_to_set (G : ℝ³ → ℝ) : (∫ z : 𝕊², G z ∂σ) = ∫ z in sphere (0 : ℝ³) 1, G z ∂sphereMeasure := by
  rw [sphere_restrict_eq]
  exact ((MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet).integral_map G).symm
private theorem integral_sphere_param {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {G : P → ℝ³ → ℝ} (hG : ContDiff ℝ ∞ (uncurry G)) :
    ContDiff ℝ ∞ (fun x ↦ ∫ z : 𝕊², G x (z : ℝ³) ∂σ) := by
  simp_rw [integral_sphere_to_set]
  exact hG.parametric_integral (isCompact_sphere _ _) Subset.rfl (measure_ne_top sphereMeasure _)
private theorem interval_smooth {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {H : P → ℝ → ℝ} (hH : ContDiff ℝ ∞ (uncurry H)) :
    ContDiff ℝ ∞ (fun p : P × ℝ ↦ ∫ s in (0 : ℝ)..p.2, H p.1 s) := by
  let J (p : P × ℝ) := ∫ s in (0 : ℝ)..p.2, H p.1 s
  have e (p : P × ℝ) : J p = p.2 * ∫ s in (0 : ℝ)..1, H p.1 (p.2 * s) := by
    simpa only [J, smul_eq_mul, mul_zero, mul_one] using
      (intervalIntegral.smul_integral_comp_mul_left (f := H p.1) (a := 0) (b := 1) p.2).symm
  change ContDiff ℝ ∞ (fun p ↦ J p)
  simp_rw [e, intervalIntegral.integral_of_le zero_le_one]
  exact contDiff_snd.mul (ContDiff.parametric_integral isCompact_Icc Ioc_subset_Icc_self
    ((measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne
    (hH.comp (f := fun p : (P × ℝ) × ℝ ↦ (p.1.1, p.1.2 * p.2)) (by fun_prop)))
private def waveKernel (F : ℝ³ → ℝ → ℝ) (x : ℝ³) (r s : ℝ) : ℝ :=
  r * ∫ z : 𝕊², F (x + r • (z : ℝ³)) s ∂σ
private theorem waveKernel_smooth {F : ℝ³ → ℝ → ℝ} (hF : ContDiff ℝ ∞ (uncurry F)) :
    ContDiff ℝ ∞ (fun p : ℝ³ × ℝ × ℝ ↦ waveKernel F p.1 p.2.1 p.2.2) :=
  contDiff_fst.comp contDiff_snd |>.mul (integral_sphere_param
    (G := fun p : ℝ³ × ℝ × ℝ ↦ fun z ↦ F (p.1 + p.2.1 • z) p.2.2) (hF.comp (f := fun p : (ℝ³ × ℝ × ℝ) × ℝ³ ↦ (p.1.1 + p.1.2.1 • p.2, p.1.2.2)) (by fun_prop)))
private theorem kirchhoff_duhamel (F : ℝ³ → ℝ → ℝ) (x : ℝ³) (t : ℝ) :
    kirchhoff F x t = -(4 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..t, waveKernel F x (t - s) s := by
  rw [kirchhoff]
  congr 1
  simpa only [sub_self, sub_zero, sub_sub_cancel, waveKernel] using
    (intervalIntegral.integral_comp_sub_left (fun r ↦ waveKernel F x r (t - r)) t
      (a := 0) (b := t)).symm
private theorem kirchhoff_contDiff {F : ℝ³ → ℝ → ℝ} (hF : ContDiff ℝ ∞ (uncurry F)) :
    ContDiff ℝ ∞ (uncurry (kirchhoff F)) := by
  simp_rw [uncurry_def, kirchhoff_duhamel]
  have h := interval_smooth (H := fun p : ℝ³ × ℝ ↦ fun s ↦ waveKernel F p.1 (p.2 - s) s)
    ((waveKernel_smooth hF).comp (f := fun p : (ℝ³ × ℝ) × ℝ ↦ (p.1.1, p.1.2 - p.2, p.2))
      (by fun_prop))
  exact contDiff_const.mul (h.comp (contDiff_id.prodMk contDiff_snd))
theorem kirchhoff_contDiffOn {T : ℝ} (hT : 0 < T) {F : ℝ³ → ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (univ ×ˢ Icc 0 T)) :
    ContDiffOn ℝ ∞ (Function.uncurry (kirchhoff F)) (univ ×ˢ Icc 0 T) := by
  obtain ⟨G, hG, he⟩ := exists_smooth_extension hT hF
  exact (kirchhoff_contDiff hG).contDiffOn.congr fun p hp ↦ (kirchhoff_congr he p.1 hp.2).symm
private theorem partial_smooth {P A : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup A] [NormedSpace ℝ A] {G : P → A → ℝ}
    (hG : ContDiff ℝ ∞ (uncurry G)) :
    ContDiff ℝ ∞ (fun p : P × A ↦ fderiv ℝ (fun x ↦ G x p.2) p.1) := by
  rw [← contDiffOn_univ, ← univ_prod_univ]
  exact ContDiffOn.fderiv_left isOpen_univ ((hG.of_le (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))).contDiffOn)
private theorem param_fderiv {P A : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [MeasurableSpace A] [BorelSpace A]
    {μ : Measure A} [IsLocallyFiniteMeasure μ] {k s : Set A} (hk : IsCompact k) (hs : s ⊆ k)
    {G : P → A → ℝ} (hG : ContDiff ℝ ∞ (uncurry G)) (x v : P) :
    fderiv ℝ (fun x ↦ ∫ z in s, G x z ∂μ) x v =
      ∫ z in s, fderiv ℝ (fun x ↦ G x z) x v ∂μ := by
  rw [(hasFDerivAt_integral_of_contDiffOn univ_mem hk
    ((measure_mono hs).trans_lt hk.measure_lt_top).ne hs
    ((hG.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn)).fderiv, ContinuousLinearMap.integral_apply]
  exact ((partial_smooth hG).continuous.comp
    (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hk |>.mono_set hs
private theorem sphere_fderiv {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {G : P → ℝ³ → ℝ} (hG : ContDiff ℝ ∞ (uncurry G)) (x v : P) :
    fderiv ℝ (fun x ↦ ∫ z : 𝕊², G x (z : ℝ³) ∂σ) x v =
      ∫ z : 𝕊², fderiv ℝ (fun x ↦ G x (z : ℝ³)) x v ∂σ := by
  simp_rw [integral_sphere_to_set]
  rw [param_fderiv (μ := sphereMeasure) (isCompact_sphere (0 : ℝ³) 1) Subset.rfl hG x v]
  exact (integral_sphere_to_set (fun z ↦ fderiv ℝ (G · z) x v)).symm
private def sphericalMean (g : ℝ³ → ℝ) (r : ℝ) : ℝ :=
  ∫ z : 𝕊², g (r • (z : ℝ³)) ∂σ
private theorem sphericalMean_smooth {g : ℝ³ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (sphericalMean g) :=
  integral_sphere_param (G := fun r (z : ℝ³) ↦ g (r • z)) (hg.comp (by fun_prop))
private theorem sphericalMean_deriv {g : ℝ³ → ℝ} (hg : ContDiff ℝ ∞ g) (r : ℝ) :
    deriv (sphericalMean g) r = ∫ z : 𝕊², fderiv ℝ g (r • (z : ℝ³)) (z : ℝ³) ∂σ := by
  unfold sphericalMean
  rw [deriv, sphere_fderiv (G := fun r (z : ℝ³) ↦ g (r • z)) (hg.comp (by fun_prop))]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun z ↦ ?_
  have h := ((hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_id r).smul_const (z : ℝ³))).hasFDerivAt.fderiv
  change fderiv ℝ (g ∘ fun (y : ℝ) ↦ id y • (z : ℝ³)) r 1 = _
  rw [h]
  simp [ContinuousLinearMap.toSpanSingleton_apply]
private theorem integral_polar {g : ℝ³ → ℝ} (hg : Integrable g) :
    ∫ y, g y = ∫ r in Ioi (0 : ℝ), r ^ 2 * sphericalMean g r := by
  let e := homeomorphUnitSphereProd ℝ³
  have hp := (volume : Measure ℝ³).measurePreserving_homeomorphUnitSphereProd
  rw [show Module.finrank ℝ ℝ³ - 1 = 2 by simp] at hp
  let f (z : 𝕊² × Ioi (0 : ℝ)) := g ((z.2 : ℝ) • (z.1 : ℝ³))
  have hg' := (integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0 : ℝ³)).compl).1
    (hg.integrableOn (s := ({0}ᶜ : Set ℝ³)))
  have he := MeasurePreserving.symm e.toMeasurableEquiv hp
  have hi : Integrable f (Measure.prod σ (Measure.volumeIoiPow 2)) := by
    simpa [f, e, Function.comp_def, homeomorphUnitSphereProd_symm_apply_coe] using
      (he.integrable_comp_emb e.symm.measurableEmbedding).2 hg'
  calc
    _ = ∫ y : ({0}ᶜ : Set ℝ³), g y ∂(volume : Measure ℝ³).comap Subtype.val := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
    _ = ∫ z, f z ∂(Measure.prod σ (Measure.volumeIoiPow 2)) := by
      simpa [f, e, Function.comp_def, homeomorphUnitSphereProd_symm_apply_coe] using
        (he.integral_comp e.symm.measurableEmbedding (fun y : ({0}ᶜ : Set ℝ³) ↦ g y)).symm
    _ = ∫ r in Ioi (0 : ℝ), r ^ 2 * sphericalMean g r := by
      rw [integral_prod_symm f hi]
      simp only [Measure.volumeIoiPow, ENNReal.ofReal]
      rw [integral_withDensity_eq_integral_smul]
      · change (∫ x : Ioi (0 : ℝ), Real.toNNReal ((x : ℝ) ^ 2) •
            sphericalMean g (x : ℝ) ∂(volume : Measure ℝ).comap Subtype.val) = _
        rw [integral_subtype_comap measurableSet_Ioi (fun r : ℝ ↦
          Real.toNNReal (r ^ 2) • sphericalMean g r)]
        exact setIntegral_congr_fun measurableSet_Ioi (fun r _ ↦ by
          rw [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg r), smul_eq_mul])
      · exact (measurable_subtypeVal.pow_const _).real_toNNReal
private theorem laplacian_as_divergence {g : ℝ³ → ℝ} (hg : ContDiff ℝ ∞ g) (y : ℝ³) :
    (Δ g) y = ∑ i : Fin (Module.finrank ℝ ℝ³),
      fderiv ℝ (fun x ↦ fderiv ℝ g x ((stdOrthonormalBasis ℝ ℝ³) i)) y
        ((stdOrthonormalBasis ℝ ℝ³) i) := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  apply Finset.sum_congr rfl
  intro i _
  rw [DifferentiableAt.iteratedFDeriv_succ_apply_left'
    (hg.differentiable_iteratedFDeriv (m := 1) (by simp) y)]
  simp [iteratedFDeriv_one_apply]

private theorem radial_test {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ioi 0) :
    ContDiff ℝ ∞ (fun y : ℝ³ ↦ φ ‖y‖) ∧ HasCompactSupport (fun y : ℝ³ ↦ φ ‖y‖) := by
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y = 0
    · subst y
      have hzero : φ =ᶠ[𝓝 0] 0 := notMem_tsupport_iff_eventuallyEq.1
        (fun h ↦ not_lt_of_ge le_rfl (hs h))
      have ht : Tendsto (fun z : ℝ³ ↦ ‖z‖) (𝓝 0) (𝓝 0) := by
        simpa only [norm_zero] using (continuous_norm.continuousAt (x := (0 : ℝ³))).tendsto
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (hzero.comp_tendsto ht)
    · have hnorm : ContDiffAt ℝ ∞ (fun y : ℝ³ ↦ ‖y‖) y := by
        simpa only [Real.sqrt_sq_eq_abs, abs_norm] using
          ((contDiff_norm_sq ℝ : ContDiff ℝ ∞ (fun z : ℝ³ ↦ ‖z‖ ^ 2)).contDiffAt (x := y)).sqrt (pow_ne_zero _ (norm_ne_zero_iff.2 hy))
      exact hφ.contDiffAt.comp y hnorm
  · obtain ⟨R, hR⟩ := hc.isBounded.exists_norm_le
    exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ³) R)
      (fun y hy ↦ mem_closedBall_zero_iff.mpr (by simpa using hR ‖y‖ (subset_tsupport _ hy)))
private theorem radial_test_fderiv (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (r : ℝ) (hr : 0 < r)
    (z : 𝕊²) (v : ℝ³) :
    fderiv ℝ (fun y : ℝ³ ↦ φ ‖y‖) (r • (z : ℝ³)) v = deriv φ r * ⟪(z : ℝ³), v⟫_ℝ := by
  let y := r • (z : ℝ³)
  have hy : ‖y‖ = r := by
    simp [y, norm_smul, mem_sphere_zero_iff_norm.mp z.2, abs_of_pos hr]
  have hn := (Real.hasDerivAt_sqrt (x := ‖y‖ ^ 2) (pow_ne_zero 2 (by rw [hy]; exact hr.ne'))).comp_hasFDerivAt y
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  simp only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm] at hn
  have hd := (hφ.differentiable (by simp) ‖y‖).hasDerivAt.comp_hasFDerivAt y hn
  change fderiv ℝ (φ ∘ norm) y v = _
  rw [hd.fderiv]
  simp [hy, y]
  left; field_simp [hr.ne']
private theorem smooth_direction {g : ℝ³ → ℝ} (hg : ContDiff ℝ ∞ g) (v : ℝ³) :
    ContDiff ℝ ∞ (fun y ↦ fderiv ℝ g y v) :=
  (hg.contDiff_fderiv_apply (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))).comp (contDiff_id.prodMk contDiff_const)

-- Integrate spatial divergence against a compactly supported radial test.
private theorem sphericalMean_weak {g : ℝ³ → ℝ} (hg : ContDiff ℝ ∞ g) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi 0) :
    (∫ r in Ioi (0 : ℝ), (r ^ 2 * sphericalMean (Δ g) r) * φ r) =
      -(∫ r in Ioi (0 : ℝ), (r ^ 2 * deriv (sphericalMean g) r) * deriv φ r) := by
  let ψ (y : ℝ³) := φ ‖y‖
  let b := stdOrthonormalBasis ℝ ℝ³
  let A (i : Fin (Module.finrank ℝ ℝ³)) (y : ℝ³) := fderiv ℝ g y (b i)
  obtain ⟨hψ, hψc⟩ := radial_test hφ hc hs
  have hA i : ContDiff ℝ ∞ (A i) := smooth_direction hg (b i)
  have hAd i := (smooth_direction (hA i) (b i)).continuous
  have hψd i := (smooth_direction hψ (b i)).continuous
  have hi i : Integrable (fun y ↦ fderiv ℝ (A i) y (b i) * ψ y) :=
    ((hAd i).mul hψ.continuous).integrable_of_hasCompactSupport hψc.mul_left
  have hj i : Integrable (fun y ↦ A i y * fderiv ℝ ψ y (b i)) :=
    ((hA i).continuous.mul (hψd i)).integrable_of_hasCompactSupport
      (hψc.fderiv_apply (𝕜 := ℝ) (b i)).mul_left
  have hs₁ : Integrable (fun y ↦ ∑ i, fderiv ℝ (A i) y (b i) * ψ y) :=
    integrable_finsetSum _ (fun i _ ↦ hi i)
  have hs₂ : Integrable (fun y ↦ ∑ i, A i y * fderiv ℝ ψ y (b i)) :=
    integrable_finsetSum _ (fun i _ ↦ hj i)
  have hsum : (∫ y, ∑ i, fderiv ℝ (A i) y (b i) * ψ y) =
      -(∫ y, ∑ i, A i y * fderiv ℝ ψ y (b i)) := by
    rw [integral_finsetSum _ (fun i _ ↦ hi i), integral_finsetSum _ (fun i _ ↦ hj i), ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (hi i) (hj i) (((hA i).continuous.mul hψ.continuous).integrable_of_hasCompactSupport hψc.mul_left)
      (fun y _ ↦ (hA i).differentiable (by simp) y) (fun y _ ↦ hψ.differentiable (by simp) y)
    linarith
  rw [integral_polar hs₁, integral_polar hs₂] at hsum
  refine Eq.trans ?_ (hsum.trans (congrArg Neg.neg ?_))
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    change r ^ 2 * sphericalMean (Δ g) r * φ r = r ^ 2 * sphericalMean _ r
    unfold sphericalMean; rw [mul_assoc, ← integral_mul_const]; congr 1
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [← Finset.sum_mul, ← laplacian_as_divergence hg, ψ, norm_smul,
      mem_sphere_zero_iff_norm.mp z.2, Real.norm_of_nonneg hr.le, mul_one, A, b]
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    change r ^ 2 * sphericalMean _ r = r ^ 2 * deriv (sphericalMean g) r * deriv φ r
    rw [mul_assoc, sphericalMean_deriv hg, ← integral_mul_const]
    unfold sphericalMean
    congr 1
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [ψ, radial_test_fderiv φ hφ r hr, A]
    simp_rw [mul_left_comm _ (deriv φ r), ← Finset.mul_sum]
    rw [mul_comm (deriv φ r)]; congr 1
    calc
      ∑ i, fderiv ℝ g (r • (z : ℝ³)) (b i) * ⟪(z : ℝ³), b i⟫_ℝ =
          ∑ i, fderiv ℝ g (r • (z : ℝ³)) (⟪b i, (z : ℝ³)⟫_ℝ • b i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul, real_inner_comm, mul_comm]
      _ = _ := by rw [← map_sum, b.sum_repr']

private theorem sphericalMean_radial {g : ℝ³ → ℝ} (hg : ContDiff ℝ ∞ g) {r : ℝ} (hr : 0 < r) :
    deriv (deriv (fun s ↦ s * sphericalMean g s)) r = r * sphericalMean (Δ g) r := by
  let m := sphericalMean g
  let a (s : ℝ) := s ^ 2 * deriv m s
  let b (s : ℝ) := s ^ 2 * sphericalMean (Δ g) s
  have hm := sphericalMean_smooth hg
  have ha : ContDiff ℝ ∞ a := (contDiff_id.pow 2).mul hm.deriv'
  have hb : Continuous b := by
    have hg' : ContDiff ℝ ∞ (Δ g) := by
      have he : Δ g = fun x ↦ ∑ i : Fin (Module.finrank ℝ ℝ³),
          fderiv ℝ (fun y ↦ fderiv ℝ g y ((stdOrthonormalBasis ℝ ℝ³) i)) x
            ((stdOrthonormalBasis ℝ ℝ³) i) := funext (laplacian_as_divergence hg)
      rw [he]
      apply ContDiff.sum
      intro i _
      exact smooth_direction (smooth_direction hg _) _
    exact (continuous_id.pow 2).mul (sphericalMean_smooth hg').continuous
  have had := (ha.deriv' (n := ∞)).continuous
  have he : EqOn (fun s ↦ b s - deriv a s) 0 (Ioi 0) := by
    apply Measure.eqOn_open_of_ae_eq (μ := volume) _ isOpen_Ioi (hb.sub had).continuousOn continuousOn_const
    change ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), b s - deriv a s = 0
    rw [ae_restrict_iff' measurableSet_Ioi]
    apply isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hb.sub had).locallyIntegrable.locallyIntegrableOn _)
    intro φ hφ hc hs
    have hweak := sphericalMean_weak hg hφ hc hs
    have vanish {f : ℝ → ℝ} (hf : tsupport f ⊆ Ioi 0) {s : ℝ} (hn : s ∉ Ioi 0) : f s = 0 :=
      notMem_support.1 (fun h ↦ hn (hf (subset_tsupport _ h)))
    change (∫ s in Ioi (0 : ℝ), b s * φ s) = -(∫ s in Ioi (0 : ℝ), a s * deriv φ s) at hweak
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun s h ↦ by rw [vanish hs h, mul_zero]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun s h ↦ by rw [vanish (tsupport_deriv_subset.trans hs) h, mul_zero])] at hweak
    have hparts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := (1 : ℝ))
      (f := a) (g := φ)
      ((had.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left)
      ((ha.continuous.mul (hφ.deriv' (n := ∞)).continuous).integrable_of_hasCompactSupport
        hc.deriv.mul_left)
      ((ha.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left)
      (fun s _ ↦ ha.differentiable (by simp) s) (fun s _ ↦ hφ.differentiable (by simp) s)
    change (∫ s, a s * deriv φ s) = -(∫ s, deriv a s * φ s) at hparts
    change (∫ s, φ s * (b s - deriv a s)) = 0
    simp only [mul_comm (φ _), sub_mul]
    change (∫ s, (b * φ) s - (deriv a * φ) s) = 0
    rw [integral_sub ((hb.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left)
      ((had.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left)]
    change (∫ s, b s * φ s) - (∫ s, deriv a s * φ s) = 0
    rw [hweak, hparts, neg_neg, sub_self]
  have h := he hr
  change b r - deriv a r = 0 at h
  have hmd : Differentiable ℝ (deriv m) := (hm.deriv' (n := ∞)).differentiable (by simp)
  have hm' : Differentiable ℝ m := hm.differentiable (by simp)
  have hda : deriv a r = (2 * r) * deriv m r + r ^ 2 * deriv (deriv m) r := by
    change deriv (id ^ 2 * deriv m) r = _
    simpa using (((hasDerivAt_id r).pow 2).mul (hmd r).hasDerivAt).deriv
  have he' : deriv (fun s ↦ s * m s) = fun s ↦ m s + s * deriv m s := by
    funext s
    change deriv (id * m) s = _
    simpa using ((hasDerivAt_id s).mul (hm' s).hasDerivAt).deriv
  change deriv (deriv (fun s ↦ s * m s)) r = r * sphericalMean (Δ g) r
  rw [he']; change deriv (m + id * deriv m) r = _
  rw [(((hm' r).hasDerivAt).add ((hasDerivAt_id r).mul (hmd r).hasDerivAt)).deriv]
  rw [hda] at h; dsimp only [b] at h
  apply mul_left_cancel₀ hr.ne'
  simp only [id_eq]; linear_combination -h
private theorem param_laplacian {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [MeasurableSpace A] [BorelSpace A] {μ : Measure A} [IsLocallyFiniteMeasure μ] {k s : Set A}
    (hk : IsCompact k) (hs : s ⊆ k) {G : ℝ³ → A → ℝ} (hG : ContDiff ℝ ∞ (uncurry G)) (x : ℝ³) :
    (Δ fun x ↦ ∫ z in s, G x z ∂μ) x = ∫ z in s, (Δ (G · z)) x ∂μ := by
  let b := stdOrthonormalBasis ℝ ℝ³
  have hp (i : Fin (Module.finrank ℝ ℝ³)) :
      ContDiff ℝ ∞ (fun p : ℝ³ × A ↦ fderiv ℝ (G · p.2) p.1 (b i)) :=
    (partial_smooth hG).clm_apply contDiff_const
  rw [laplacian_as_divergence (hG.parametric_integral hk hs ((measure_mono hs).trans_lt hk.measure_lt_top).ne)]
  simp_rw [param_fderiv hk hs hG]
  conv_lhs =>
    enter [2, i]
    rw [param_fderiv hk hs (G := fun y z ↦ fderiv ℝ (G · z) y (b i)) (hp i)]
  rw [← integral_finsetSum]
  · apply integral_congr_ae
    exact .of_forall fun z ↦ (laplacian_as_divergence (hG.comp (contDiff_id.prodMk contDiff_const)) x).symm
  · intro i _
    exact (((partial_smooth (G := fun y z ↦ fderiv ℝ (G · z) y (b i)) (hp i)).clm_apply contDiff_const).continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hk |>.mono_set hs
private theorem interval_deriv_left {G : ℝ → ℝ → ℝ} (hG : ContDiff ℝ ∞ (uncurry G)) (t a b : ℝ) :
    deriv (fun v ↦ ∫ s in a..b, G v s) t = ∫ s in a..b, deriv (G · s) t := by
  have h := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (x₀ := t) (a := a) (b := b)
    (μ := volume) univ_mem ((hG.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn)
  have hi : Continuous (fun s ↦ fderiv ℝ (G · s) t) :=
    (partial_smooth hG).continuous.comp (continuous_const.prodMk continuous_id)
  rw [h.hasDerivAt.deriv, ContinuousLinearMap.intervalIntegral_apply (hi.intervalIntegrable _ _)]
  rfl

private theorem duhamel_deriv {G : ℝ → ℝ → ℝ} (hG : ContDiff ℝ ∞ (uncurry G)) (t : ℝ) :
    deriv (fun v ↦ ∫ s in (0 : ℝ)..v, G (v - s) s) t =
      G 0 t + ∫ s in (0 : ℝ)..t, deriv (G · s) (t - s) := by
  let H (v s : ℝ) := G (v - s) s
  have hH : ContDiff ℝ ∞ (uncurry H) := hG.comp (f := fun p : ℝ × ℝ ↦ (p.1 - p.2, p.2)) (by fun_prop)
  let J (p : ℝ × ℝ) := ∫ s in (0 : ℝ)..p.2, H p.1 s
  have hJ : ContDiff ℝ ∞ J := interval_smooth hH
  have h := (hJ.differentiable (by simp) (t, t)).hasFDerivAt
  have e₁ : HasDerivAt (fun v : ℝ ↦ (v,t)) (1,0) t :=
    HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t t)
  have e₂ : HasDerivAt (fun v : ℝ ↦ (t,v)) (0,1) t :=
    HasDerivAt.prodMk (hasDerivAt_const t t) (hasDerivAt_id t)
  have e₃ : HasDerivAt (fun v : ℝ ↦ (v,v)) (1,1) t :=
    HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_id t)
  have ht₁ := (h.comp_hasDerivAt_of_eq t e₁ rfl).deriv.symm.trans (interval_deriv_left hH t 0 t)
  have hc : Continuous (H t) := hH.continuous.comp (continuous_const.prodMk continuous_id)
  have hf := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter volume _) hc.continuousAt
  have ht₂ := (h.comp_hasDerivAt_of_eq t e₂ rfl).deriv.symm.trans hf.deriv
  change deriv (J ∘ fun v ↦ (v, v)) t = _
  rw [(h.comp_hasDerivAt_of_eq t e₃ rfl).deriv,
    show ((1 : ℝ), (1 : ℝ)) = (1, 0) + (0, 1) by ext <;> simp, map_add, ht₁, ht₂]
  simp only [H, sub_self, add_comm]
  congr 1
  exact intervalIntegral.integral_congr (fun s _ ↦ deriv_comp_sub_const (G · s) s t)

private theorem waveKernel_laplacian {F : ℝ³ → ℝ → ℝ} (hF : ContDiff ℝ ∞ (uncurry F))
    (x : ℝ³) {r : ℝ} (hr : 0 < r) (s : ℝ) :
    (Δ fun y ↦ waveKernel F y r s) x = deriv (deriv (waveKernel F x · s)) r := by
  let G (y z : ℝ³) := F (y + r • z) s
  have hG : ContDiff ℝ ∞ (uncurry G) :=
    hF.comp (f := fun p : ℝ³ × ℝ³ ↦ (p.1 + r • p.2, s)) (by fun_prop)
  have he : ContDiff ℝ ∞ (fun y ↦ ∫ z : 𝕊², G y z ∂σ) := integral_sphere_param hG
  change (Δ (r • (fun y ↦ ∫ z : 𝕊², G y z ∂σ))) x = _
  rw [laplacian_smul r ((he.of_le (by simp)).contDiffAt)]
  simp_rw [integral_sphere_to_set]
  rw [param_laplacian (μ := sphereMeasure) (isCompact_sphere (0 : ℝ³) 1) Subset.rfl hG x,
    ← integral_sphere_to_set]
  let g (y : ℝ³) := F (x + y) s
  have hg : ContDiff ℝ ∞ g := hF.comp (f := fun y : ℝ³ ↦ (x + y, s)) (by fun_prop)
  have hrad := sphericalMean_radial hg hr
  change _ = deriv (deriv (fun s' ↦ s' * sphericalMean g s')) r
  rw [hrad, sphericalMean]; congr 1
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  change (Δ (fun y ↦ (F · s) (y + r • (z : ℝ³)))) x =
    (Δ (fun y ↦ (F · s) (x + y))) (r • (z : ℝ³))
  simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  have h₁ := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := (F · s)) 2 (r • (z : ℝ³)) x
  have h₂ := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := (F · s)) 2 x (r • (z : ℝ³))
  erw [h₁, h₂]
private theorem sphere_area : Measure.real σ univ = 4 * Real.pi := by
  rw [Measure.toSphere_real_apply_univ, Measure.real, EuclideanSpace.volume_ball_fin_three,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one,
    ENNReal.toReal_ofReal (by positivity)]
  simp
  ring

private theorem kirchhoff_global_solves {F : ℝ³ → ℝ → ℝ} (hF : ContDiff ℝ ∞ (uncurry F))
    (x : ℝ³) : kirchhoff F x 0 = 0 ∧ deriv (kirchhoff F x) 0 = 0 ∧ ∀ t ≥ 0,
    -deriv (deriv (kirchhoff F x)) t + (Δ (kirchhoff F · t)) x = F x t := by
  let c := -(4 * Real.pi)⁻¹
  let K := waveKernel F
  have hK := waveKernel_smooth hF
  have hKs : ContDiff ℝ ∞ (uncurry (K x)) := hK.comp (contDiff_const.prodMk contDiff_id)
  have hKr : ContDiff ℝ ∞ (uncurry fun r s ↦ deriv (K x · s) r) :=
    (partial_smooth hKs).clm_apply contDiff_const
  have hd : deriv (kirchhoff F x) = fun t ↦ c * ∫ s in (0 : ℝ)..t, deriv (K x · s) (t - s) := by
    funext t
    rw [show kirchhoff F x = (fun t ↦ c * ∫ s in (0 : ℝ)..t, K x (t - s) s)
      from funext (kirchhoff_duhamel F x)]
    rw [deriv_const_mul_field, duhamel_deriv hKs]
    simp [K, waveKernel]
  refine ⟨by simp [kirchhoff], by simp [hd], fun t ht ↦ ?_⟩
  rw [hd, deriv_const_mul_field, duhamel_deriv hKr]
  have hzero : deriv (K x · t) 0 = (4 * Real.pi) * F x t := by
    let g (y : ℝ³) := F (x + y) t
    have hg : ContDiff ℝ ∞ g := hF.comp (f := fun y : ℝ³ ↦ (x + y, t)) (by fun_prop)
    have h := (hasDerivAt_id 0).mul ((sphericalMean_smooth hg).differentiable (by simp) 0).hasDerivAt
    change deriv (id * sphericalMean g) 0 = _
    rw [h.deriv]
    simp only [id_eq, one_mul, zero_mul, add_zero, sphericalMean, zero_smul, integral_const, smul_eq_mul,
      g, sphere_area]
  rw [hzero]; simp_rw [kirchhoff_duhamel (t := t), intervalIntegral.integral_of_le ht]
  let A (y : ℝ³) (s : ℝ) := K y (t - s) s
  have hA : ContDiff ℝ ∞ (uncurry A) :=
    hK.comp (f := fun p : ℝ³ × ℝ ↦ (p.1, t - p.2, p.2)) (by fun_prop)
  change _ + (Δ (c • (fun y ↦ ∫ s in Ioc 0 t, A y s))) x = _
  rw [laplacian_smul c ((hA.parametric_integral isCompact_Icc Ioc_subset_Icc_self
    ((measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne).of_le (by simp)).contDiffAt,
    param_laplacian isCompact_Icc Ioc_subset_Icc_self hA]
  have he : (∫ s in Ioc 0 t, (Δ (A · s)) x) =
      ∫ s in Ioc 0 t, deriv (deriv (K x · s)) (t - s) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioo (fun s hs ↦ waveKernel_laplacian hF x
      (sub_pos.mpr hs.2) s)
  rw [he]
  change -(c * ((4 * Real.pi) * F x t + _)) + c * _ = _
  dsimp [c]; field_simp [Real.pi_ne_zero]; ring
theorem kirchhoff_solves {T : ℝ} (hT : 0 < T) {F : ℝ³ → ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (univ ×ˢ Icc 0 T)) (x : ℝ³) :
    kirchhoff F x 0 = 0 ∧ derivWithin (kirchhoff F x) (Icc 0 T) 0 = 0 ∧ ∀ t ∈ Icc 0 T,
      -derivWithin (derivWithin (kirchhoff F x) (Icc 0 T)) (Icc 0 T) t +
        (Δ (kirchhoff F · t)) x = F x t := by
  obtain ⟨G, hG, he⟩ := exists_smooth_extension hT hF
  have hG' : ContDiff ℝ ∞ (kirchhoff G x) :=
    (kirchhoff_contDiff hG).comp (f := fun t ↦ (x, t)) (by fun_prop)
  have ht0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have h1 : EqOn (derivWithin (kirchhoff F x) (Icc 0 T)) (deriv (kirchhoff G x)) (Icc 0 T) := by
    intro t ht
    rw [derivWithin_congr (f₁ := kirchhoff F x) (f := kirchhoff G x)
      (fun _ hs ↦ (kirchhoff_congr he x hs).symm) (kirchhoff_congr he x ht).symm]
    exact (hG'.differentiable (by simp) t).derivWithin (uniqueDiffOn_Icc hT t ht)
  obtain ⟨h0, hd0, hw⟩ := kirchhoff_global_solves hG x
  refine ⟨(kirchhoff_congr (fun y s hs ↦ (he y s hs).symm) x ht0).trans h0, (h1 ht0).trans hd0, fun t ht ↦ ?_⟩
  rw [derivWithin_congr h1 (h1 ht), ((hG'.deriv' (n := ∞)).differentiable (by simp) t).derivWithin
    (uniqueDiffOn_Icc hT t ht), show (kirchhoff F · t) = (kirchhoff G · t) from funext fun y ↦ (kirchhoff_congr he y ht).symm]
  exact (hw t ht.1).trans (he x t ht)
end GPFilament
end
