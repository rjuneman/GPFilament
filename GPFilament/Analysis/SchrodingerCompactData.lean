/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.SchrodingerFourierDecay
import all GPFilament.Analysis.SchrodingerFourierDecay
import all GPFilament.Analysis.SchrodingerFourier
import all GPFilament.Analysis.SchrodingerJets
import all GPFilament.Analysis.SobolevCutoff

/-! # Free evolution for compactly supported smooth spatial data -/

@[expose] public section

open MeasureTheory Set Metric Function Filter InnerProductSpace
open scoped FourierTransform ContDiff InnerProductSpace Topology

noncomputable section

namespace GPFilament.Schrodinger

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => ℝ³ × ℝ
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Set.Icc (0 : ℝ) T)

private def spatialFourier (F : P → ℂ) (p : P) := 𝓕 (fun x ↦ F (x,p.2)) p.1

private theorem spatialFourier_integral {K : Set ℝ³} {F : P → ℂ}
    (hs : ∀ x ∉ K, ∀ t, F (x,t) = 0) (p : P) :
    spatialFourier F p = ∫ y in K, phase (-p.1) y * F (y,p.2) := by
  rw [spatialFourier, Real.fourier_eq']
  have hh (y : ℝ³) : Complex.exp ((↑(-2 * Real.pi * ⟪y,p.1⟫_ℝ)) * Complex.I) • F (y,p.2) =
      phase (-p.1) y * F (y,p.2) := by
    unfold phase
    simp [inner_neg_right, neg_mul, mul_neg]
  simp_rw [hh]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy ↦ by simp [hs y hy])).symm

private theorem spatialFourier_smooth {K : Set ℝ³} (hK : IsCompact K) {F : P → ℂ}
    (hF : ContDiff ℝ ∞ F) (hs : ∀ x ∉ K, ∀ t, F (x,t) = 0) :
    ContDiff ℝ ∞ (spatialFourier F) := by
  rw [funext (spatialFourier_integral hs)]
  apply ContDiff.parametric_integral (μ := volume) hK Subset.rfl hK.measure_lt_top.ne
  exact (phase_smooth.comp (show ContDiff ℝ ∞ (fun p : P × ℝ³ ↦ (-p.1.1,p.2)) by fun_prop)).mul
    (hF.comp (show ContDiff ℝ ∞ (fun p : P × ℝ³ ↦ (p.2,p.1.2)) by fun_prop))

private theorem timeDerivative_support {K : Set ℝ³} {F : P → ℂ}
    (hs : ∀ x ∉ K, ∀ t, F (x,t) = 0) : ∀ x ∉ K, ∀ t, timeDerivative F (x,t) = 0 := by
  intro x hx t
  have he : (fun s ↦ F (x,s)) = fun _ ↦ 0 := funext (hs x hx)
  simp [timeDerivative,he]

private theorem timeDerivative_fourier {K : Set ℝ³} (hK : IsCompact K) {F : P → ℂ}
    (hF : ContDiff ℝ ∞ F) (hs : ∀ x ∉ K, ∀ t, F (x,t) = 0) :
    timeDerivative (spatialFourier F) = spatialFourier (timeDerivative F) := by
  funext p
  let f (s : ℝ) (y : ℝ³) := phase (-p.1) y * F (y,s)
  have hc : ContDiff ℝ ∞ (fun q : ℝ × ℝ³ ↦ phase (-p.1) q.2) :=
    phase_smooth.comp (contDiff_const.prodMk contDiff_snd)
  have hf : ContDiff ℝ ∞ (uncurry f) :=
    hc.mul (hF.comp (contDiff_snd.prodMk contDiff_fst))
  have he : (fun s : ℝ ↦ spatialFourier F (p.1,s)) = fun s ↦ ∫ y in K, f s y :=
    funext fun s ↦ spatialFourier_integral hs (p.1,s)
  have H := hasFDerivAt_integral_of_contDiffOn (f := f)
    (x₀ := p.2) (μ := volume) univ_mem hK hK.measure_lt_top.ne Subset.rfl
    ((hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn)
  let A (y : ℝ³) := fderiv ℝ (f · y) p.2
  have ha : IntegrableOn A K := by
    have hh : ContDiff ℝ ∞ (fun q : ℝ × ℝ³ ↦ fderiv ℝ (f · q.2) q.1) := by
      rw [← contDiffOn_univ, ← univ_prod_univ]
      exact ContDiffOn.fderiv_left isOpen_univ ((hf.of_le (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))).contDiffOn)
    exact (hh.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hK
  change deriv (fun s ↦ spatialFourier F (p.1,s)) p.2 = _
  rw [he, H.hasDerivAt.deriv]
  change ((∫ y in K, A y) : ℝ →L[ℝ] ℂ) 1 = _
  rw [ContinuousLinearMap.integral_apply ha, spatialFourier_integral (timeDerivative_support hs)]
  apply integral_congr_ae
  refine .of_forall fun y ↦ ?_
  have hslice : ContDiff ℝ ∞ (fun s : ℝ ↦ F (y,s)) := hF.comp (contDiff_const.prodMk contDiff_id)
  change deriv (fun s ↦ phase (-p.1) y * F (y,s)) p.2 = _
  exact deriv_const_mul (phase (-p.1) y) (hslice.differentiable (by simp) p.2)

private theorem spatialJet_smooth {F : P → ℂ} (hF : ContDiff ℝ ∞ F) (n : ℕ) :
    ContDiff ℝ ∞ (fun p : P ↦ iteratedFDeriv ℝ n (fun x ↦ F (x,p.2)) p.1) := by
  induction n with
  | zero =>
    simp_rw [iteratedFDeriv_zero_eq_comp, comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ ℝ³ ℂ).symm.contDiff.comp hF
  | succ n ih =>
    rw [← contDiffOn_univ, ← univ_prod_univ]
    let H (x : ℝ³) (z : ℝ) := iteratedFDeriv ℝ n (fun y ↦ F (y,z)) x
    have h0 : ContDiffOn ℝ (∞ + 1) (uncurry H) (univ ×ˢ univ) := (ih.of_le (by simp)).contDiffOn
    have h := ContDiffOn.fderiv_left isOpen_univ h0
    exact ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) ↦ ℝ³) ℂ).symm.contDiff.comp_contDiffOn h).congr
      (fun p _ ↦ by rw [iteratedFDeriv_succ_eq_comp_left]; rfl)

private theorem spatialFourier_pow_bound {K : Set ℝ³} (hK : IsCompact K) {T : ℝ} {F : P → ℂ}
    (hF : ContDiff ℝ ∞ F) (hs : ∀ x ∉ K, ∀ t, F (x,t) = 0) (n : ℕ) :
    ∃ B ≥ 0, ∀ ξ t, t ∈ Icc 0 T → ‖ξ‖^n * ‖spatialFourier F (ξ,t)‖ ≤ B := by
  have hB (j : ℕ) : ∃ B ≥ 0, ∀ p : P, p ∈ K ×ˢ Icc 0 T →
      ‖iteratedFDeriv ℝ j (fun x ↦ F (x,p.2)) p.1‖ ≤ B := by
    obtain ⟨B,h⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn
      (spatialJet_smooth hF j).continuous.continuousOn
    exact ⟨max 0 B,le_max_left _ _,fun p hp ↦ (h p hp).trans (le_max_right _ _)⟩
  choose B hB h using hB
  let C := (2:ℝ)^n * ∑ j ∈ Finset.range (n+1), B j * volume.real K
  refine ⟨C, mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hB j) (by positivity)), fun ξ t ht ↦ ?_⟩
  have hf : ContDiff ℝ ∞ (fun x ↦ F (x,t)) := hF.comp (contDiff_id.prodMk contDiff_const)
  have hsc : HasCompactSupport (fun x ↦ F (x,t)) :=
    HasCompactSupport.of_support_subset_isCompact hK (fun x hx ↦ Classical.not_not.mp (fun hn ↦ hx (hs x hn t)))
  have hscomp (j : ℕ) : HasCompactSupport (iteratedFDeriv ℝ j (fun x ↦ F (x,t))) := hsc.iteratedFDeriv _
  have hf' (k j : ℕ) : Integrable (fun x ↦ ‖x‖^k * ‖iteratedFDeriv ℝ j (fun y ↦ F (y,t)) x‖) :=
    ((continuous_norm.pow k).mul (hf.continuous_iteratedFDeriv (by simp)).norm).integrable_of_hasCompactSupport
      ((hscomp j).norm.mul_left)
  have hbound := Real.pow_mul_norm_iteratedFDeriv_fourier_le hf (fun k j _ _ ↦ hf' k j)
    (k := 0) (n := n) (K := ⊤) (N := ⊤) (by simp) (by simp) ξ
  have hpoint (j : ℕ) (x : ℝ³) (hx : x ∉ K) : iteratedFDeriv ℝ j (fun y ↦ F (y,t)) x = 0 := by
    have hn : ∀ᶠ y in 𝓝 x, y ∈ Kᶜ := hK.isClosed.isOpen_compl.mem_nhds hx
    have he : (fun y ↦ F (y,t)) =ᶠ[𝓝 x] (0 : ℝ³ → ℂ) := hn.mono fun y hy ↦ hs y hy t
    rw [← iteratedFDerivWithin_univ]
    rw [← nhdsWithin_univ] at he
    rw [he.iteratedFDerivWithin_eq (he.eq_of_nhdsWithin (mem_univ _)), iteratedFDerivWithin_univ]
    simp
  have hI (j : ℕ) : (∫ x, ‖iteratedFDeriv ℝ j (fun y ↦ F (y,t)) x‖) ≤ B j * volume.real K := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx ↦ show ‖iteratedFDeriv ℝ j (fun y ↦ F (y,t)) x‖ = 0 by rw [hpoint j x hx, norm_zero])]
    have : IsFiniteMeasure ((volume : Measure ℝ³).restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    refine (setIntegral_mono_on ((hf.continuous_iteratedFDeriv (m := j) (by simp)).norm.continuousOn.integrableOn_compact hK) (integrable_const _) hK.measurableSet
      (fun x hx ↦ h j (x,t) ⟨hx,ht⟩)).trans_eq ?_
    simp [mul_comm]
  change ‖ξ‖^n * ‖𝓕 (fun x ↦ F (x,t)) ξ‖ ≤ C
  have hh : ‖ξ‖^n * ‖𝓕 (fun x ↦ F (x,t)) ξ‖ ≤ (2:ℝ)^n *
      ∑ j ∈ Finset.range (n+1), ∫ x, ‖iteratedFDeriv ℝ j (fun y ↦ F (y,t)) x‖ := by
    simp only [Finset.range_one, Finset.singleton_product, Finset.sum_map, norm_iteratedFDeriv_zero,
      pow_zero, zero_add, Nat.cast_zero, one_mul] at hbound
    refine hbound.trans_eq ?_
    rw [mul_zero, zero_add]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    change (∫ x, ‖x‖^0 * ‖iteratedFDeriv ℝ j (fun y ↦ F (y,t)) x‖) = _
    simp only [pow_zero, one_mul]
  exact hh.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hI j) (by positivity))

private theorem spatialFourier_decays {K : Set ℝ³} (hK : IsCompact K) {T : ℝ} {F : P → ℂ}
    (hF : ContDiff ℝ ∞ F) (hs : ∀ x ∉ K, ∀ t, F (x,t) = 0) :
    Decays T (spatialFourier F) := by
  intro n
  obtain ⟨A,hA,h⟩ := spatialFourier_pow_bound hK hF hs n (T := T)
  obtain ⟨B,hB,h'⟩ := spatialFourier_pow_bound hK hF hs 0 (T := T)
  refine ⟨2^n*(A+B), by positivity, fun ξ t ht ↦ ?_⟩
  by_cases hn : ‖ξ‖ ≤ 1
  · have hh : ‖spatialFourier F (ξ,t)‖ ≤ B := by simpa using h' ξ t ht
    calc
      _ ≤ (2:ℝ)^n*B := mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _) hh (norm_nonneg _) (by positivity)
      _ ≤ _ := by gcongr; linarith
  · calc
      _ ≤ (2*‖ξ‖)^n * ‖spatialFourier F (ξ,t)‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith [lt_of_not_ge hn]) _) (norm_nonneg _)
      _ = (2:ℝ)^n * (‖ξ‖^n * ‖spatialFourier F (ξ,t)‖) := by rw [mul_pow,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left ((h ξ t ht).trans (by linarith)) (by positivity)

private theorem spatialFourier_rapid {K : Set ℝ³} (hK : IsCompact K) {T : ℝ} {F : P → ℂ}
    (hF : ContDiff ℝ ∞ F) (hs : ∀ x ∉ K, ∀ t, F (x,t) = 0) :
    Rapid T (spatialFourier F) := by
  intro r
  induction r generalizing F with
  | zero => exact spatialFourier_decays hK hF hs
  | succ r ih =>
    have he (ξ : ℝ³) : (deriv fun s ↦ spatialFourier F (ξ,s)) =
        fun s ↦ spatialFourier (timeDerivative F) (ξ,s) :=
      funext fun s ↦ congrFun (timeDerivative_fourier hK hF hs) (ξ,s)
    simp_rw [iteratedDeriv_succ', he]
    exact ih (timeDerivative_smooth hF) (timeDerivative_support hs)

/-- Free Schrödinger evolution for spatially compact smooth data and forcing extended in time. -/
theorem free_compact_schrodinger {c T : ℝ} (hc : 0 < c) (hT : 0 < T)
    {K : Set ℝ³} (hK : IsCompact K) {F : P → ℂ} (hF : ContDiff ℝ ∞ F)
    (hs : ∀ x ∉ K, ∀ t, F (x,t) = 0) {f : ℝ³ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hfs : HasCompactSupport f) :
    ∃ W, IsSlabSobolev T W ∧ (∀ x, W x 0 = f x) ∧ IsSchrodingerSolution c T 0 0 (curry F) W := by
  let a := 𝓕 f
  let g := spatialFourier F
  have ha : ContDiff ℝ ∞ a := (𝓕 (hfs.toSchwartzMap hf)).smooth ⊤
  have hg := spatialFourier_smooth hK hF hs
  have hdec : Decays T (a ∘ Prod.fst) :=
    spatialFourier_decays hfs (hf.comp contDiff_fst) (fun x hx _ ↦ image_eq_zero_of_notMem_tsupport (f := f) hx)
  obtain ⟨W,hW,hinit,hsol⟩ := free_of_rapid hc hT ha hg hdec (spatialFourier_rapid hK hF hs)
  have hInv {u : ℝ³ → ℂ} (hu : ContDiff ℝ ∞ u) (hsu : HasCompactSupport u) :
      𝓕⁻ (𝓕 u) = u :=
    hu.continuous.fourierInv_fourier_eq (hu.continuous.integrable_of_hasCompactSupport hsu)
      (𝓕 (hsu.toSchwartzMap hu)).integrable
  refine ⟨W,hW, fun x ↦ (hinit x).trans (congrFun (hInv hf hfs) x), fun x t ht ↦ ?_⟩
  have hu : ContDiff ℝ ∞ (fun y ↦ F (y,t)) := hF.comp (contDiff_id.prodMk contDiff_const)
  have hsu : HasCompactSupport (fun y ↦ F (y,t)) :=
    HasCompactSupport.of_support_subset_isCompact hK (fun y hy ↦ Classical.not_not.mp (fun hn ↦ hy (hs y hn t)))
  exact (hsol x t ht).trans (congrFun (hInv hu hsu) x)

end GPFilament.Schrodinger

end
