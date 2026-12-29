/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Wave.Commute
import all GPFilament.Wave.KirchhoffFormula
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Data.Nat.Choose.Sum

/-! # The pointwise wave estimate W4 (Lemma 7.3) -/

@[expose] public section

open MeasureTheory Set Metric Function Filter
open scoped ContDiff Laplacian Topology InnerProductSpace

noncomputable section

namespace GPFilament

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "𝕊²" => Metric.sphere (0 : ℝ³) 1
local notation "σ" => Measure.toSphere (volume : Measure ℝ³)
local notation "P" => ℝ³ × ℝ
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Set.Icc (0 : ℝ) T)

open Wave

/-- All derivatives in `(x, t)` of order `k ≤ m` are at most `A ⟨x⟩⁻³` on `ℝ³ × [0, T]`: the norm of `Y_m` is at most `A`. -/
def HasCubicDecay (T : ℝ) (m : ℕ) (A : ℝ) (F : ℝ³ → ℝ → ℝ) : Prop :=
  ∀ k ≤ m, ∀ x, ∀ t ∈ Icc 0 T,
    ‖iteratedFDerivWithin ℝ k (uncurry F) (univ ×ˢ Icc 0 T) (x, t)‖ ≤ A * (√(1 + ‖x‖ ^ 2) ^ 3)⁻¹

private theorem decay_size_nonneg {T A : ℝ} {m : ℕ} {F : ℝ³ → ℝ → ℝ} (hT : 0 ≤ T)
    (h : HasCubicDecay T m A F) : 0 ≤ A := by
  have hh := (norm_nonneg _).trans (h 0 (Nat.zero_le m) 0 0 ⟨le_rfl, hT⟩)
  simpa using hh

private abbrev averagingMeasure : Measure (ℝ × ℝ³) :=
  (volume : Measure ℝ).prod (Measure.map (Subtype.val : 𝕊² → ℝ³) σ)

private abbrev averagingSet : Set (ℝ × ℝ³) := Ioc 0 1 ×ˢ sphere (0 : ℝ³) 1

private theorem averaging_compact :
    IsCompact (Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℝ³) 1) := isCompact_Icc.prod (isCompact_sphere _ _)

private theorem averaging_subset : averagingSet ⊆ Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℝ³) 1 :=
  prod_mono_left Ioc_subset_Icc_self

private theorem averaging_integral {g : ℝ × ℝ³ → ℝ} (hg : Continuous g) :
    (∫ a in averagingSet, g a ∂averagingMeasure) =
      ∫ s in (0 : ℝ)..1, ∫ z : 𝕊², g (s,z) ∂σ := by
  have hi := (hg.continuousOn.integrableOn_compact (μ := averagingMeasure) averaging_compact).mono_set averaging_subset
  change Integrable g (((volume : Measure ℝ).prod sphereMeasure).restrict (Ioc 0 1 ×ˢ sphere (0 : ℝ³) 1)) at hi
  change (∫ a, g a ∂(((volume : Measure ℝ).prod sphereMeasure).restrict (Ioc 0 1 ×ˢ sphere (0 : ℝ³) 1))) = _
  rw [← Measure.prod_restrict] at hi ⊢
  rw [integral_prod g hi, intervalIntegral.integral_of_le zero_le_one]
  exact integral_congr_ae (.of_forall fun s ↦ (GPFilament.integral_sphere_to_set (fun z ↦ g (s,z))).symm)

-- With radius r = t * s, the source arguments are linear in the observation point.
private def rayMap (a : ℝ × ℝ³) : P →L[ℝ] P :=
  (ContinuousLinearMap.fst ℝ ℝ³ ℝ + (ContinuousLinearMap.snd ℝ ℝ³ ℝ).smulRight (a.1 • a.2)).prod
    ((1 - a.1) • ContinuousLinearMap.snd ℝ ℝ³ ℝ)

private theorem rayMap_apply (a : ℝ × ℝ³) (p : P) :
    rayMap a p = (p.1 + (p.2 * a.1) • a.2, p.2 * (1 - a.1)) := by
  simp [rayMap, smul_smul, mul_comm]

private theorem rayMap_norm {a : ℝ × ℝ³} (ha : a ∈ averagingSet) : ‖rayMap a‖ ≤ 2 := by
  have hs : a.1 ∈ Ioc (0 : ℝ) 1 := ha.1
  have hz : ‖a.2‖ = 1 := mem_sphere_zero_iff_norm.mp ha.2
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro p
  rw [rayMap_apply, Prod.norm_def, max_le_iff]
  change ‖p.1 + (p.2 * a.1) • a.2‖ ≤ 2 * ‖p‖ ∧ ‖p.2 * (1 - a.1)‖ ≤ 2 * ‖p‖
  have hp₁ : ‖p.1‖ ≤ ‖p‖ := le_max_left _ _
  have hp₂ : ‖p.2‖ ≤ ‖p‖ := le_max_right _ _
  constructor
  · apply (norm_add_le _ _).trans
    rw [norm_smul, hz, mul_one, norm_mul, Real.norm_of_nonneg hs.1.le]
    linarith [mul_le_of_le_one_right (norm_nonneg p.2) hs.2]
  · rw [norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr hs.2)]
    exact (mul_le_of_le_one_right (norm_nonneg p.2) (show 1 - a.1 ≤ 1 by linarith [hs.1])).trans (by linarith [norm_nonneg p])

private def average (G : P → ℝ) (p : P) : ℝ :=
  ∫ a in averagingSet, a.1 * G (rayMap a p) ∂averagingMeasure

private def decayAverage (p : P) : ℝ :=
  ∫ a in averagingSet, a.1 * weight (rayMap a p).1 ∂averagingMeasure

private theorem average_integrand_smooth {G : P → ℝ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (fun q : P × (ℝ × ℝ³) ↦ q.2.1 * G (rayMap q.2 q.1)) := by
  simp_rw [rayMap_apply]
  fun_prop

private theorem average_smooth {G : P → ℝ} (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (average G) :=
  (average_integrand_smooth hG).parametric_integral averaging_compact averaging_subset
    ((measure_mono averaging_subset).trans_lt averaging_compact.measure_lt_top).ne

private theorem decayAverage_nonneg (p : P) : 0 ≤ decayAverage p :=
  setIntegral_nonneg (measurableSet_Ioc.prod isClosed_sphere.measurableSet)
    (fun _ ha ↦ mul_nonneg ha.1.1.le (weight_nonneg _))

private theorem average_jet_bound {T A : ℝ} {F G : ℝ³ → ℝ → ℝ}
    (hT : 0 < T) (hG : ContDiff ℝ ∞ (uncurry G)) (he : EqOn (uncurry F) (uncurry G) (slab T))
    {m k : ℕ} (hF : HasCubicDecay T m A F) (hk : k ≤ m) (p : P) (hp : p ∈ slab T) :
    ‖iteratedFDeriv ℝ k (average (uncurry G)) p‖ ≤ 2 ^ k * A * decayAverage p := by
  have hA := decay_size_nonneg hT.le hF
  have hnon := decayAverage_nonneg p
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  rw [show (iteratedFDeriv ℝ k (average (uncurry G)) p) v = _ from
    jet_integral_apply averaging_compact averaging_subset (average_integrand_smooth hG) k p v]
  have hbound : (∫ a in averagingSet, (2 ^ k * A) * (a.1 * weight (rayMap a p).1) * ∏ j, ‖v j‖ ∂averagingMeasure) =
      (2 ^ k * A * decayAverage p) * ∏ j, ‖v j‖ := by
    rw [integral_mul_const, integral_const_mul]
    rfl
  rw [← hbound]
  apply norm_integral_le_of_norm_le
  · have hs : Continuous (fun a : ℝ × ℝ³ ↦ a.1 * weight (rayMap a p).1) := by
      simp_rw [rayMap_apply]
      fun_prop
    have hi := hs.continuousOn.integrableOn_compact (μ := averagingMeasure) averaging_compact
    exact ((hi.mono_set averaging_subset).const_mul _).mul_const _
  · filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod isClosed_sphere.measurableSet)]
      with a ha
    have hs : a.1 ∈ Ioc (0 : ℝ) 1 := ha.1
    have hp' : rayMap a p ∈ slab T := by
      rw [rayMap_apply]
      exact ⟨mem_univ _, mul_nonneg hp.2.1 (sub_nonneg.mpr hs.2),
        (mul_le_of_le_one_right hp.2.1 (by linarith [hs.1])).trans hp.2.2⟩
    have hb : ‖iteratedFDeriv ℝ k (uncurry G) (rayMap a p)‖ ≤ A * weight (rayMap a p).1 := by
      rw [← slab_jet_eq hT hG he k hp']
      exact hF k hk _ _ hp'.2
    rw [show (fun x ↦ a.1 * uncurry G (rayMap a x)) = a.1 • (uncurry G ∘ rayMap a) from rfl,
      iteratedFDeriv_const_smul_apply ((hG.comp (rayMap a).contDiff).of_le (show (k : ℕ∞ω) ≤ ∞ by simp)).contDiffAt,
      (rayMap a).iteratedFDeriv_comp_right hG p (by simp), smul_apply,
      norm_smul, Real.norm_of_nonneg hs.1.le]
    calc
      _ ≤ a.1 * (‖(iteratedFDeriv ℝ k (uncurry G) (rayMap a p)).compContinuousLinearMap
          (fun _ ↦ rayMap a)‖ * ∏ j, ‖v j‖) := by
        exact mul_le_mul_of_nonneg_left (ContinuousMultilinearMap.le_opNorm _ v) hs.1.le
      _ ≤ _ := by
        have hnorm := (iteratedFDeriv ℝ k (uncurry G) (rayMap a p)).norm_compContinuousLinearMap_le
          (fun _ ↦ rayMap a)
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hnorm
        calc
          _ ≤ a.1 * ((A * weight (rayMap a p).1 * 2 ^ k) * ∏ j, ‖v j‖) := by
            have hr := rayMap_norm ha
            have hw := weight_nonneg (rayMap a p).1
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (hnorm.trans (mul_le_mul hb (pow_le_pow_left₀ (norm_nonneg _) hr _)
                (by positivity) (mul_nonneg hA hw))) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)) hs.1.le
          _ = _ := by ring

private theorem snd_jet_bound (n : ℕ) (p : P) :
    ‖iteratedFDeriv ℝ n (Prod.snd : P → ℝ) p‖ ≤ √(1 + p.2 ^ 2) := by
  have h₀ : 0 ≤ √(1 + p.2 ^ 2) := Real.sqrt_nonneg _
  have h₁ : 1 ≤ √(1 + p.2 ^ 2) :=
    (sq_le_sq₀ zero_le_one h₀).1 (by rw [Real.sq_sqrt (by positivity)]; nlinarith [sq_nonneg p.2])
  cases n with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact (sq_le_sq₀ (norm_nonneg _) h₀).1
      (by rw [Real.sq_sqrt (by positivity), Real.norm_eq_abs, sq_abs]; linarith)
  | succ n =>
    cases n with
    | zero =>
      rw [norm_iteratedFDeriv_one]
      change ‖fderiv ℝ (ContinuousLinearMap.snd ℝ ℝ³ ℝ) p‖ ≤ _
      rw [(ContinuousLinearMap.snd ℝ ℝ³ ℝ).fderiv]
      exact (ContinuousLinearMap.norm_snd_le _ _ _).trans h₁
    | succ n =>
      have he : iteratedFDeriv ℝ (n + 2) (Prod.snd : P → ℝ) = 0 := by
        funext x
        ext u
        rw [iteratedFDeriv_succ_apply_right]
        change (iteratedFDeriv ℝ (n+1)
          (fun y ↦ fderiv ℝ (ContinuousLinearMap.snd ℝ ℝ³ ℝ) y) x (Fin.init u)) (u (Fin.last (n+1))) = _
        simp_rw [(ContinuousLinearMap.snd ℝ ℝ³ ℝ).fderiv]
        rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]
        rfl
      simp [he]

private theorem square_jet_bound (n : ℕ) (p : P) :
    ‖iteratedFDeriv ℝ n (fun p : P ↦ p.2 ^ 2) p‖ ≤ 2 ^ n * (1 + p.2 ^ 2) := by
  have hs : ContDiff ℝ ∞ (Prod.snd : P → ℝ) := contDiff_snd
  rw [show (fun p : P ↦ p.2 ^ 2) = fun p ↦ p.2 * p.2 from funext (fun p ↦ sq p.2)]
  apply (norm_iteratedFDeriv_mul_le hs hs p (n := n) (by simp)).trans
  calc
    _ ≤ ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * (1 + p.2 ^ 2) := by
      apply Finset.sum_le_sum
      intro j _
      calc
        _ ≤ (n.choose j : ℝ) * √(1 + p.2 ^ 2) * √(1 + p.2 ^ 2) := by
          gcongr <;> apply snd_jet_bound
        _ = _ := by rw [mul_assoc, ← sq, Real.sq_sqrt (by positivity)]
    _ = _ := by rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast; rfl

private theorem kirchhoff_fixed {G : ℝ³ → ℝ → ℝ} (hG : ContDiff ℝ ∞ (uncurry G)) :
    uncurry (kirchhoff G) = fun p : P ↦ -(4 * Real.pi)⁻¹ * (p.2 ^ 2 * average (uncurry G) p) := by
  funext p
  change kirchhoff G p.1 p.2 = _
  have ha : Continuous (fun a : ℝ × ℝ³ ↦ a.1 * uncurry G (rayMap a p)) :=
    (average_integrand_smooth hG).continuous.comp (continuous_const.prodMk continuous_id)
  rw [kirchhoff, average, averaging_integral ha]
  congr 1
  have h := (intervalIntegral.smul_integral_comp_mul_left
    (f := fun r ↦ r * ∫ z : 𝕊², G (p.1 + r • (z : ℝ³)) (p.2 - r) ∂σ)
    (a := 0) (b := 1) p.2).symm
  simp only [smul_eq_mul, mul_zero, mul_one] at h
  rw [h, pow_two, mul_assoc]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  simp_rw [rayMap_apply]
  simp only [uncurry_def]
  rw [integral_const_mul]
  rw [show p.2 * (1 - s) = p.2 - p.2 * s by ring]
  ring

private theorem kirchhoff_core_bound {T A : ℝ} {F G : ℝ³ → ℝ → ℝ}
    (hT : 0 < T) (hG : ContDiff ℝ ∞ (uncurry G)) (he : EqOn (uncurry F) (uncurry G) (slab T))
    {m k : ℕ} (hF : HasCubicDecay T m A F) (hk : k ≤ m) (p : P) (hp : p ∈ slab T) :
    ‖iteratedFDeriv ℝ k (uncurry (kirchhoff G)) p‖ ≤
      ‖(4 * Real.pi)⁻¹‖ * 4 ^ k * A * ((1 + p.2 ^ 2) * decayAverage p) := by
  have hA := decay_size_nonneg hT.le hF
  rw [kirchhoff_fixed hG]
  change ‖iteratedFDeriv ℝ k (-(4 * Real.pi)⁻¹ • (fun p ↦ p.2 ^ 2 * average (uncurry G) p)) p‖ ≤ _
  have hs : ContDiff ℝ ∞ (fun p : P ↦ p.2 ^ 2) := by fun_prop
  rw [iteratedFDeriv_const_smul_apply (((hs.mul (average_smooth hG)).of_le (by simp : (k : ℕ∞ω) ≤ ∞)).contDiffAt),
    norm_smul, norm_neg]
  simp only [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_iteratedFDeriv_mul_le hs (average_smooth hG) p (n := k) (by simp)).trans
  calc
    _ ≤ ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * (2 ^ k * A * ((1 + p.2 ^ 2) * decayAverage p)) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [show (2 : ℝ) ^ k = 2 ^ j * 2 ^ (k-j) by rw [← pow_add, Nat.add_sub_of_le hj']]
      calc
        _ ≤ (k.choose j : ℝ) * (2 ^ j * (1 + p.2 ^ 2)) *
            (2 ^ (k-j) * A * decayAverage p) := by
          gcongr
          · exact square_jet_bound j p
          · exact average_jet_bound hT hG he hF (by omega) p hp
        _ = _ := by ring
    _ = _ := by rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; ring

private theorem decayAverage_formula (p : P) :
    decayAverage p = ∫ s in (0 : ℝ)..1, s * ∫ z : 𝕊², weight (p.1 + (p.2 * s) • (z : ℝ³)) ∂σ := by
  rw [decayAverage, averaging_integral (by simp_rw [rayMap_apply]; fun_prop)]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  simp_rw [rayMap_apply]
  rw [integral_const_mul]

private theorem decayAverage_shift {R : ℝ} (p : P) (ht : 0 ≤ p.2) (htR : p.2 ≤ R) :
    decayAverage p ≤ (Measure.real σ univ) * (2 + R) ^ 3 * weight p.1 := by
  let c := (2 + R) ^ 3 * weight p.1
  have hR := ht.trans htR
  have hc : 0 ≤ c := by dsimp [c]; positivity [weight_nonneg p.1]
  have hi : (∫ a in averagingSet, c ∂averagingMeasure) = Measure.real σ univ * c := by
    rw [averaging_integral continuous_const]
    simp
  rw [decayAverage, mul_assoc]
  change _ ≤ Measure.real σ univ * c
  rw [← hi]
  apply setIntegral_mono_on
  · exact ((show Continuous (fun a : ℝ × ℝ³ ↦ a.1 * weight (rayMap a p).1) by
      simp_rw [rayMap_apply]; fun_prop).continuousOn.integrableOn_compact
        (μ := averagingMeasure) averaging_compact).mono_set averaging_subset
  · exact (continuous_const.continuousOn.integrableOn_compact
      (μ := averagingMeasure) averaging_compact).mono_set averaging_subset
  · exact measurableSet_Ioc.prod isClosed_sphere.measurableSet
  · intro a ha
    have hs : a.1 ∈ Ioc (0 : ℝ) 1 := ha.1
    have hz : ‖a.2‖ = 1 := mem_sphere_zero_iff_norm.mp ha.2
    rw [rayMap_apply]
    apply (mul_le_mul_of_nonneg_left (weight_shift p.1 _ (R := R) (by
      rw [norm_smul, hz, mul_one, Real.norm_of_nonneg (mul_nonneg ht hs.1.le)]
      exact (mul_le_of_le_one_right ht hs.2).trans htR)) hs.1.le).trans
    exact mul_le_of_le_one_left hc hs.2

private theorem decayAverage_scale (p : P) :
    p.2 ^ 2 * decayAverage p = ∫ r in (0 : ℝ)..p.2, r * ∫ z : 𝕊², weight (p.1 + r • (z : ℝ³)) ∂σ := by
  rw [decayAverage_formula]
  have h := (intervalIntegral.smul_integral_comp_mul_left
    (f := fun r ↦ r * ∫ z : 𝕊², weight (p.1 + r • (z : ℝ³)) ∂σ)
    (a := 0) (b := 1) p.2)
  simp only [smul_eq_mul, mul_zero, mul_one] at h
  rw [← h, pow_two, mul_assoc, ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  ring

private theorem decayAverage_log :
    ∃ B > (0 : ℝ), ∀ (T : ℝ) (p : P), p ∈ (slab T) →
      (1 + p.2 ^ 2) * decayAverage p ≤ B * Real.log (2 + T) * (bracket p.1)⁻¹ := by
  obtain ⟨C, hC⟩ := spherical_means
  let B := 4 * |C| + 54 * Measure.real σ univ / Real.log 2 + 1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨B, by dsimp [B]; positivity, fun T p hp ↦ ?_⟩
  have hT : 0 ≤ T := hp.2.1.trans hp.2.2
  have hl : Real.log 2 ≤ Real.log (2 + T) := Real.log_le_log (by norm_num) (by linarith)
  have hlo : 0 < Real.log (2 + T) := hlog2.trans_le hl
  have hbn := bracket_pos p.1
  by_cases ht : 1 ≤ p.2
  · have hM : Real.log (2 + max 2 T) ≤ 2 * Real.log (2 + T) := by
      rcases le_total 2 T with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h, show (2 + 2 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        push_cast
        linarith
    have hm := hC (max 2 T) (le_max_left _ _) p.1
    have hi : (∫ r in (0 : ℝ)..p.2, r * ∫ z : 𝕊², weight (p.1 + r • (z : ℝ³)) ∂σ) ≤
        ∫ r in (0 : ℝ)..max 2 T, r * ∫ z : 𝕊², weight (p.1 + r • (z : ℝ³)) ∂σ := by
      apply intervalIntegral.integral_mono_interval le_rfl hp.2.1 (hp.2.2.trans (le_max_right _ _))
      · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with r hr
        exact mul_nonneg hr.1.le (integral_nonneg (fun _ ↦ weight_nonneg _))
      · exact spherical_means_outer_integrable p.1 _
    have hb : (∫ r in (0 : ℝ)..p.2, r * ∫ z : 𝕊², weight (p.1 + r • (z : ℝ³)) ∂σ) ≤
        |C| * (2 * Real.log (2 + T)) * (bracket p.1)⁻¹ := by
      have hh := (mul_le_mul_of_nonneg_left hi hbn.le).trans hm
      change bracket p.1 * _ ≤ _ at hh
      rw [← div_eq_mul_inv]
      apply (le_div_iff₀ hbn).mpr
      rw [mul_comm _ (bracket p.1)]
      exact hh.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (hlo.le.trans
          (Real.log_le_log (by linarith) (by linarith [le_max_right 2 T])))).trans
        (mul_le_mul_of_nonneg_left hM (abs_nonneg _)))
    calc
      _ ≤ (2 * p.2 ^ 2) * decayAverage p := mul_le_mul_of_nonneg_right
        (by nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ p.2 + 1 by linarith)]) (decayAverage_nonneg p)
      _ ≤ _ := by
        rw [mul_assoc, decayAverage_scale]
        refine (mul_le_mul_of_nonneg_left hb (by norm_num)).trans ?_
        have hB : 4 * |C| ≤ B := by dsimp [B]; linarith [show 0 ≤ 54 * Measure.real σ univ / Real.log 2 by positivity]
        calc
          _ = (4 * |C|) * Real.log (2 + T) * (bracket p.1)⁻¹ := by ring
          _ ≤ _ := by gcongr
  · have hb := decayAverage_shift p hp.2.1 (le_of_not_ge ht)
    have hB : 54 * Measure.real σ univ ≤ B * Real.log (2 + T) := by
      have h := mul_le_mul_of_nonneg_left hl (show 0 ≤ 54 * Measure.real σ univ / Real.log 2 by positivity)
      rw [div_mul_cancel₀ _ hlog2.ne'] at h
      have h' : 54 * Measure.real σ univ / Real.log 2 ≤ B := by dsimp [B]; linarith [abs_nonneg C]
      exact h.trans (mul_le_mul_of_nonneg_right h' hlo.le)
    calc
      _ ≤ 2 * decayAverage p := mul_le_mul_of_nonneg_right
        (by nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge ht)) (show 0 ≤ p.2 + 1 by linarith [hp.2.1])])
        (decayAverage_nonneg p)
      _ ≤ 54 * Measure.real σ univ * weight p.1 := by
        have h := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 2)
        norm_num at h
        linarith
      _ ≤ _ := (mul_le_mul_of_nonneg_left (weight_le_reciprocal _) (by positivity)).trans
        (mul_le_mul_of_nonneg_right hB (by positivity))

/-- The pointwise estimate, for a globally smooth extension of the source. -/
theorem Wave.pointwise_global (k : ℕ) : ∃ C > (0 : ℝ), ∀ {T A : ℝ} {F G : ℝ³ → ℝ → ℝ},
    0 < T → ContDiff ℝ ∞ (uncurry G) → EqOn (uncurry F) (uncurry G) (slab T) →
      HasCubicDecay T k A F → ∀ j ≤ k, ∀ p : P, p ∈ (slab T) →
        ‖iteratedFDeriv ℝ j (uncurry (kirchhoff G)) p‖ ≤ C * Real.log (2 + T) * A * (bracket p.1)⁻¹ := by
  obtain ⟨B, hB, h⟩ := decayAverage_log
  refine ⟨‖(4 * Real.pi)⁻¹‖ * 4 ^ k * B, by
    have hp := Real.pi_ne_zero
    have hn : 0 < ‖(4 * Real.pi)⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero (mul_ne_zero (by norm_num) hp))
    positivity, ?_⟩
  intro T A F G hT hG he hF j hj p hp
  have ha := decay_size_nonneg hT.le hF
  apply (kirchhoff_core_bound hT hG he hF hj p hp).trans
  calc
    _ ≤ ‖(4 * Real.pi)⁻¹‖ * 4 ^ k * A * (B * Real.log (2 + T) * (bracket p.1)⁻¹) := by
      have hn := decayAverage_nonneg p
      have hb := h T p hp
      gcongr; norm_num
    _ = _ := by ring

/-- On a bounded time slab the solution jets retain cubic decay, with a bound at small times
that is independent of the length of the slab. -/
theorem Wave.cubic_global {T A R : ℝ} (m : ℕ) {F G : ℝ³ → ℝ → ℝ}
    (hT : 0 < T) (hG : ContDiff ℝ ∞ (uncurry G)) (he : EqOn (uncurry F) (uncurry G) (slab T))
    (hF : HasCubicDecay T m A F) {k : ℕ} (hk : k ≤ m) (p : P) (hp : p ∈ slab T) (hpR : p.2 ≤ R) :
    ‖iteratedFDeriv ℝ k (uncurry (kirchhoff G)) p‖ ≤
      (‖(4 * Real.pi)⁻¹‖ * 4 ^ m * ((1 + R ^ 2) * Measure.real σ univ * (2 + R) ^ 3)) * A * weight p.1 := by
  have hR : 0 ≤ R := hp.2.1.trans hpR
  apply (kirchhoff_core_bound hT hG he hF hk p hp).trans
  have hA := decay_size_nonneg hT.le hF
  calc
    _ ≤ ‖(4 * Real.pi)⁻¹‖ * 4 ^ m * A * ((1 + R ^ 2) * (Measure.real σ univ * (2 + R) ^ 3 * weight p.1)) := by
      have hn := decayAverage_nonneg p
      have hb := decayAverage_shift p hp.2.1 hpR
      have ht := hp.2.1
      gcongr; norm_num
    _ = _ := by ring

/-- W4: Lemma 7.3 for Kirchhoff's solution. -/
theorem pointwise_wave (m : ℕ) : ∃ C : ℝ, ∀ {T A : ℝ} {F : ℝ³ → ℝ → ℝ}, 0 < T →
    ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ Icc 0 T) → HasCubicDecay T (m + 2) A F → ∀ k ≤ m, ∀ x, ∀ t ∈ Icc 0 T,
      ‖iteratedFDerivWithin ℝ k (uncurry (kirchhoff F)) (univ ×ˢ Icc 0 T) (x, t)‖ ≤
        C * Real.log (2 + T) * A * (√(1 + ‖x‖ ^ 2))⁻¹ := by
  obtain ⟨C, _, hC⟩ := Wave.pointwise_global (m+2)
  refine ⟨C, fun {T A F} hT hF hdec k hk x t ht ↦ ?_⟩
  obtain ⟨G, hG, he, hkG⟩ := smooth_extension hT hF
  rw [slab_jet_eq hT (smooth_kirchhoff hG) hkG k ⟨mem_univ _, ht⟩]
  exact hC hT hG he hdec k (by omega) (x,t) ⟨mem_univ _, ht⟩

end GPFilament

end
