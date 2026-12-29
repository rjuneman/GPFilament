/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Wave.Pointwise
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-! # The wave energy estimate W5 (Lemma 7.4) -/

@[expose] public section

open MeasureTheory Set Metric Function Filter
open scoped ContDiff Laplacian Topology InnerProductSpace

noncomputable section

namespace GPFilament

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => ℝ³ × ℝ
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Set.Icc (0 : ℝ) T)

open Wave

private theorem integrable_weight_sq : Integrable (fun x : ℝ³ ↦ weight x ^ 2) := by
  convert integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure ℝ³)) (r := 6) (by norm_num) using 1
  funext x
  unfold weight
  rw [inv_pow, ← pow_mul, show (3 : ℕ) * 2 = 2 * 3 by norm_num, pow_mul, bracket_sq,
    show -(6 : ℝ) / 2 = -(3 : ℕ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast]

private theorem integrable_work_weight : Integrable (fun x : ℝ³ ↦ weight x * (bracket x)⁻¹) := by
  convert integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure ℝ³)) (r := 4) (by norm_num) using 1
  funext x
  unfold weight
  rw [← mul_inv, ← pow_succ, show (3 : ℕ) + 1 = 2 * 2 by norm_num, pow_mul, bracket_sq,
    show -(4 : ℝ) / 2 = -(2 : ℕ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast]

private theorem integrable_decay_mul {a b : ℝ³ → ℝ} {M N : ℝ} (ha : Continuous a) (hb : Continuous b)
    (h₁ : ∀ x, ‖a x‖ ≤ M * weight x) (h₂ : ∀ x, ‖b x‖ ≤ N * weight x)
    (hM : 0 ≤ M) : Integrable (fun x ↦ a x * b x) := by
  apply (integrable_weight_sq.const_mul (M * N)).mono' (ha.mul hb).aestronglyMeasurable
  refine .of_forall fun x ↦ ?_
  change ‖a x * b x‖ ≤ _
  rw [norm_mul, show M * N * weight x ^ 2 = (M * weight x) * (N * weight x) by ring]
  exact mul_le_mul (h₁ _) (h₂ _) (norm_nonneg _) (mul_nonneg hM (weight_nonneg _))

private def energyDensity (w : P → ℝ) (p : P) : ℝ :=
  dir temporal w p ^ 2 + ∑ j : Fin 3, dir (spatial j) w p ^ 2

private def energyRate (w : P → ℝ) (p : P) : ℝ :=
  2 * (dir temporal w p * dir temporal (dir temporal w) p +
    ∑ j : Fin 3, dir (spatial j) w p * dir (spatial j) (dir temporal w) p)

private theorem energy_rate (w : P → ℝ) (hw : ContDiff ℝ ∞ w) (x : ℝ³) (t : ℝ) :
    HasDerivAt (fun r ↦ energyDensity w (x,r)) (energyRate w (x,t)) t := by
  have ht := (dir_time (dir_smooth hw temporal) x t).fun_pow 2
  have hs (j : Fin 3) := (dir_time (dir_smooth hw (spatial j)) x t).fun_pow 2
  have he := ht.add (HasDerivAt.fun_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) ↦ hs j))
  convert he using 1
  · rfl
  unfold energyRate
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_add]
  simp_rw [dir_comm hw (spatial _) temporal]
  congr 1
  · ring
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

private theorem spatial_work {w : P → ℝ} (hw : ContDiff ℝ ∞ w) (t : ℝ)
    {B : ℝ} (hB : 0 ≤ B)
    (h₁ : ∀ x v, ‖v‖ ≤ 1 → ‖dir v w (x,t)‖ ≤ B * weight x)
    (h₂ : ∀ x u v, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖dir u (dir v w) (x,t)‖ ≤ B * weight x)
    (j : Fin 3) :
    (∫ x, dir (spatial j) w (x,t) * dir (spatial j) (dir temporal w) (x,t)) =
      -(∫ x, dir (spatial j) (dir (spatial j) w) (x,t) * dir temporal w (x,t)) := by
  let f (x : ℝ³) := dir (spatial j) w (x,t)
  let g (x : ℝ³) := dir temporal w (x,t)
  have hc : ContDiff ℝ ∞ (fun x : ℝ³ ↦ (x,t)) := by fun_prop
  have hf : ContDiff ℝ ∞ f := (dir_smooth hw _).comp hc
  have hg : ContDiff ℝ ∞ g := (dir_smooth hw _).comp hc
  have hf' : Continuous (fun x : ℝ³ ↦ dir (spatial j) (dir (spatial j) w) (x,t)) :=
    ((dir_smooth (dir_smooth hw _) _).comp hc).continuous
  have hg' : Continuous (fun x : ℝ³ ↦ dir (spatial j) (dir temporal w) (x,t)) :=
    ((dir_smooth (dir_smooth hw _) _).comp hc).continuous
  have hfE (x : ℝ³) : fderiv ℝ f x (EuclideanSpace.single j 1) =
      dir (spatial j) (dir (spatial j) w) (x,t) := dir_space (dir_smooth hw _) x t j
  have hgE (x : ℝ³) : fderiv ℝ g x (EuclideanSpace.single j 1) =
      dir (spatial j) (dir temporal w) (x,t) := dir_space (dir_smooth hw _) x t j
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := EuclideanSpace.single j 1)
    (f := f) (g := g)
    (by simp_rw [hfE]
        exact integrable_decay_mul hf' hg.continuous (fun x ↦ h₂ x _ _ (by simp [norm_spatial]) (by simp [norm_spatial]))
          (fun x ↦ h₁ x _ (by simp [norm_temporal])) hB)
    (by simp_rw [hgE]
        exact integrable_decay_mul hf.continuous hg' (fun x ↦ h₁ x _ (by simp [norm_spatial]))
          (fun x ↦ h₂ x _ _ (by simp [norm_spatial]) (by simp [norm_temporal])) hB)
    (integrable_decay_mul hf.continuous hg.continuous (fun x ↦ h₁ x _ (by simp [norm_spatial]))
      (fun x ↦ h₁ x _ (by simp [norm_temporal])) hB)
    (fun x _ ↦ hf.differentiable (by simp) x) (fun x _ ↦ hg.differentiable (by simp) x)
  simpa only [hfE, hgE] using h

private theorem energy_estimate {w g : P → ℝ} (hw : ContDiff ℝ ∞ w) (hg : Continuous g)
    {T B I D A : ℝ} (hB : 0 ≤ B) (hI : 0 ≤ I) (hA : 0 ≤ A)
    (h₁ : ∀ p ∈ (slab T), ∀ v, ‖v‖ ≤ 1 → ‖dir v w p‖ ≤ B * weight p.1)
    (h₂ : ∀ p ∈ (slab T), ∀ u v, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖dir u (dir v w) p‖ ≤ B * weight p.1)
    (h₀ : ∀ x v, ‖v‖ ≤ 1 → ‖dir v w (x,0)‖ ≤ I * weight x)
    (hpw : ∀ p ∈ (slab T), ‖dir temporal w p‖ ≤ D * (bracket p.1)⁻¹)
    (hgB : ∀ p ∈ (slab T), ‖g p‖ ≤ A * weight p.1)
    (heq : ∀ p : P, 0 < p.2 → waveOp w p = g p) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Integrable (fun x ↦ energyDensity w (x,t)) ∧
      ∫ x, energyDensity w (x,t) ≤
        4 * I ^ 2 * (∫ x, weight x ^ 2) +
          t * (2 * A * D * ∫ x, weight x * (bracket x)⁻¹) := by
  let E (r : ℝ) := ∫ x, energyDensity w (x,r)
  have hc : ∀ v, Continuous (dir v w) := fun v ↦ (dir_smooth hw v).continuous
  have hc₂ : ∀ u v, Continuous (dir u (dir v w)) := fun u v ↦ (dir_smooth (dir_smooth hw v) u).continuous
  have hpoint {p : P} {M : ℝ} (hM : 0 ≤ M) (hdir : ∀ v, ‖v‖ ≤ 1 → ‖dir v w p‖ ≤ M * weight p.1) :
      ‖energyDensity w p‖ ≤ 4 * M ^ 2 * weight p.1 ^ 2 := by
    have hs (v : P) (hv : ‖v‖ ≤ 1) : dir v w p ^ 2 ≤ M ^ 2 * weight p.1 ^ 2 := by
      rw [← sq_abs, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hdir v hv) _
    rw [Real.norm_of_nonneg (by unfold energyDensity; positivity)]
    calc
      _ ≤ M ^ 2 * weight p.1 ^ 2 + ∑ _ : Fin 3, M ^ 2 * weight p.1 ^ 2 :=
        add_le_add (hs _ (by simp [norm_temporal])) (Finset.sum_le_sum fun j _ ↦ hs _ (by simp [norm_spatial]))
      _ = _ := by simp; ring
  have hEc : Continuous (energyDensity w) := by
    unfold energyDensity
    exact ((hc _).pow 2).add (continuous_finsetSum _ fun i _ ↦ (hc _).pow 2)
  have hEi (r : ℝ) (hr : r ∈ Icc 0 T) : Integrable (fun x ↦ energyDensity w (x,r)) :=
    (integrable_weight_sq.const_mul (4 * B ^ 2)).mono' (hEc.comp (by fun_prop)).aestronglyMeasurable
      (.of_forall fun x ↦ hpoint hB (h₁ (x,r) ⟨mem_univ _, hr⟩))
  have hE0 : E 0 ≤ 4 * I ^ 2 * ∫ x, weight x ^ 2 := by
    rw [← integral_const_mul]
    exact integral_mono (hEi 0 ⟨le_rfl, ht.1.trans ht.2⟩) (integrable_weight_sq.const_mul _)
      (fun x ↦ (le_abs_self _).trans (hpoint hI (h₀ x)))
  have hRc : Continuous (energyRate w) := by
    unfold energyRate
    exact continuous_const.mul (((hc _).mul (hc₂ _ _)).add
      (continuous_finsetSum _ fun i _ ↦ (hc _).mul (hc₂ _ _)))
  have hRprod : Integrable (energyRate w)
      ((volume : Measure ℝ³).prod ((volume : Measure ℝ).restrict (Ioc 0 t))) := by
    have hmajor := (integrable_weight_sq.const_mul (8 * B ^ 2)).comp_fst
      (ν := (volume : Measure ℝ).restrict (Ioc 0 t))
    refine hmajor.mono' hRc.aestronglyMeasurable ?_
    have hevent : ∀ᵐ p : P ∂(volume : Measure ℝ³).prod (volume.restrict (Ioc 0 t)), p.2 ∈ Ioc 0 t :=
      (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioc)).mpr
        (.of_forall fun _ ↦ ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hevent] with p hp
    have hp' : p ∈ slab T := ⟨mem_univ _, hp.1.le, hp.2.trans ht.2⟩
    have hn (v u : P) (hv : ‖v‖ ≤ 1) (hu : ‖u‖ ≤ 1) :
        ‖dir v w p * dir v (dir u w) p‖ ≤ B ^ 2 * weight p.1 ^ 2 := by
      rw [norm_mul, ← mul_pow, sq]
      exact mul_le_mul (h₁ p hp' v hv) (h₂ p hp' v u hv hu) (norm_nonneg _)
        (mul_nonneg hB (weight_nonneg _))
    unfold energyRate
    rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hk : ‖dir temporal w p * dir temporal (dir temporal w) p +
          ∑ j : Fin 3, dir (spatial j) w p * dir (spatial j) (dir temporal w) p‖ ≤
        B ^ 2 * weight p.1 ^ 2 + ∑ _ : Fin 3, B ^ 2 * weight p.1 ^ 2 :=
      (norm_add_le _ _).trans (add_le_add (hn _ _ (by simp [norm_temporal]) (by simp [norm_temporal]))
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hn _ _ (by simp [norm_spatial]) (by simp [norm_temporal]))))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hk
    linarith
  have hFTC (x : ℝ³) : (∫ r in (0 : ℝ)..t, energyRate w (x,r)) =
      energyDensity w (x,t) - energyDensity w (x,0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ energy_rate w hw x r)
      ((hRc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
  -- Integrate the pointwise time identity and use the slab decay to apply Fubini.
  have hbalance : E t - E 0 = ∫ r in (0 : ℝ)..t, ∫ x, energyRate w (x,r) := by
    unfold E
    rw [← integral_sub (hEi t ht) (hEi 0 ⟨le_rfl, ht.1.trans ht.2⟩)]
    simp_rw [← hFTC, intervalIntegral.integral_of_le ht.1]
    exact integral_integral_swap hRprod
  have hwork (r : ℝ) (hr : r ∈ Ioc 0 t) :
      (∫ x, energyRate w (x,r)) = -2 * ∫ x, g (x,r) * dir temporal w (x,r) := by
    have hrT : r ∈ Icc 0 T := ⟨hr.1.le, hr.2.trans ht.2⟩
    have hi (v u : P) (hv : ‖v‖ ≤ 1) (hu : ‖u‖ ≤ 1) :
        Integrable (fun x ↦ dir v w (x,r) * dir v (dir u w) (x,r)) :=
      integrable_decay_mul ((hc _).comp (by fun_prop)) ((hc₂ _ _).comp (by fun_prop))
        (fun x ↦ h₁ (x,r) ⟨mem_univ _, hrT⟩ _ hv) (fun x ↦ h₂ (x,r) ⟨mem_univ _, hrT⟩ _ _ hv hu) hB
    have hi' (i : Fin 3) : Integrable (fun x ↦ dir (spatial i) (dir (spatial i) w) (x,r) * dir temporal w (x,r)) :=
      integrable_decay_mul ((hc₂ _ _).comp (by fun_prop)) ((hc _).comp (by fun_prop))
        (fun x ↦ h₂ (x,r) ⟨mem_univ _, hrT⟩ _ _ (by simp [norm_spatial]) (by simp [norm_spatial]))
        (fun x ↦ h₁ (x,r) ⟨mem_univ _, hrT⟩ _ (by simp [norm_temporal])) hB
    unfold energyRate
    rw [integral_const_mul, integral_add (hi _ _ (by simp [norm_temporal]) (by simp [norm_temporal]))
      (integrable_finsetSum _ fun i _ ↦ hi _ _ (by simp [norm_spatial]) (by simp [norm_temporal])),
      integral_finsetSum _ (fun i _ ↦ hi _ _ (by simp [norm_spatial]) (by simp [norm_temporal]))]
    simp_rw [spatial_work hw r hB (fun x ↦ h₁ (x,r) ⟨mem_univ _, hrT⟩)
      (fun x ↦ h₂ (x,r) ⟨mem_univ _, hrT⟩), Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ ↦ hi' i)]
    have hG : (∫ x, g (x,r) * dir temporal w (x,r)) =
        (∫ x, ∑ i, dir (spatial i) (dir (spatial i) w) (x,r) * dir temporal w (x,r)) -
        ∫ x, dir temporal w (x,r) * dir temporal (dir temporal w) (x,r) := by
      rw [← integral_sub (integrable_finsetSum _ fun i _ ↦ hi' i)
        (hi _ _ (by simp [norm_temporal]) (by simp [norm_temporal]))]
      apply integral_congr_ae
      exact .of_forall fun x ↦ by
        dsimp only
        rw [← heq (x,r) hr.1, waveOp, sub_mul, Finset.sum_mul, mul_comm (dir temporal (dir temporal w) (x,r))]
    rw [hG]
    ring
  have hrate : (∫ r in (0 : ℝ)..t, ∫ x, energyRate w (x,r)) ≤
      t * (2 * A * D * ∫ x, weight x * (bracket x)⁻¹) := by
    rw [intervalIntegral.integral_of_le ht.1]
    -- Compare the integrated work with a constant on the time interval.
    have hi := hRprod.integral_prod_right
    calc
      _ ≤ ∫ r in Ioc (0 : ℝ) t, (2 * A * D * ∫ x, weight x * (bracket x)⁻¹) := by
        apply setIntegral_mono_on hi (integrable_const _) measurableSet_Ioc
        intro r hr
        have hrT : r ∈ Icc 0 T := ⟨hr.1.le, hr.2.trans ht.2⟩
        rw [hwork r hr, ← integral_const_mul, ← integral_const_mul]
        apply integral_mono
        · exact (integrable_decay_mul (hg.comp (by fun_prop)) ((hc _).comp (by fun_prop))
            (fun x ↦ hgB (x,r) ⟨mem_univ _, hrT⟩)
            (fun x ↦ h₁ (x,r) ⟨mem_univ _, hrT⟩ _ (by simp [norm_temporal])) hA).const_mul _
        · exact integrable_work_weight.const_mul _
        · intro x
          have h := mul_le_mul (hgB (x,r) ⟨mem_univ _, hrT⟩) (hpw (x,r) ⟨mem_univ _, hrT⟩)
            (norm_nonneg _) (mul_nonneg hA (weight_nonneg _))
          rw [← norm_mul] at h
          rw [Real.norm_eq_abs] at h
          nlinarith [neg_abs_le (g (x,r) * dir temporal w (x,r))]
      _ = _ := by simp [Measure.real, Real.volume_Ioc, ht.1, smul_eq_mul]
  exact ⟨hEi t ht, by change E t ≤ _; linarith⟩

private def energyCoordinates : Fin 3 ⊕ Unit → P
  | .inl i => spatial i
  | .inr _ => temporal

private def coordinate (p : P) : Fin 3 ⊕ Unit → ℝ
  | .inl i => p.1 i
  | .inr _ => p.2

private theorem coordinate_bound (p : P) (i : Fin 3 ⊕ Unit) : ‖coordinate p i‖ ≤ ‖p‖ := by
  cases i with
  | inl i => exact (PiLp.norm_apply_le _ _).trans (le_max_left _ _)
  | inr _ => exact le_max_right _ _

private theorem coordinate_expansion (p : P) : ∑ i, coordinate p i • energyCoordinates i = p := by
  rw [Fintype.sum_sum_type]
  ext i
  · simp only [energyCoordinates, coordinate, temporal, spatial, Prod.smul_mk, smul_zero,
      Fintype.sum_unique, Prod.fst_add, Prod.fst_sum, add_zero]
    change (PiLp.projₗ (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 3 ↦ ℝ) i) (∑ j, p.1 j • EuclideanSpace.single j 1) = _
    rw [map_sum]
    simp [PiLp.projₗ, PiLp.single_apply, mul_ite]
  · simp [energyCoordinates, coordinate, temporal, spatial, Prod.snd_sum]

private theorem coordinate_norm (i : Fin 3 ⊕ Unit) : ‖energyCoordinates i‖ = 1 := by
  cases i with
  | inl i => exact norm_spatial _
  | inr _ => exact norm_temporal

private theorem norm_jet_sq_le_coordinates {k : ℕ} (L : P [×k]→L[ℝ] ℝ) :
    ‖L‖ ^ 2 ≤ (Fintype.card (Fin k → Fin 3 ⊕ Unit) : ℝ) ^ 2 *
      ∑ v : Fin k → Fin 3 ⊕ Unit, (L (energyCoordinates ∘ v)) ^ 2 := by
  let S := ∑ v : Fin k → Fin 3 ⊕ Unit, (L (energyCoordinates ∘ v)) ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let M := (Fintype.card (Fin k → Fin 3 ⊕ Unit) : ℝ) * √S
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have h : ‖L‖ ≤ M := by
    apply ContinuousMultilinearMap.opNorm_le_bound hM
    intro w
    have he : L w = ∑ v : Fin k → Fin 3 ⊕ Unit,
        L (fun j ↦ coordinate (w j) (v j) • energyCoordinates (v j)) := by
      conv_lhs => rw [show w = (fun j ↦ ∑ i, coordinate (w j) i • energyCoordinates i) from
        funext fun j ↦ (coordinate_expansion (w j)).symm]
      exact L.toMultilinearMap.map_sum _
    rw [he]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _v : Fin k → Fin 3 ⊕ Unit, (∏ j, ‖w j‖) * √S := by
        apply Finset.sum_le_sum
        intro v _
        rw [L.map_smul_univ, norm_smul, norm_prod]
        have hv : ‖L (energyCoordinates ∘ v)‖ ≤ √S := by
          apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
          rw [Real.sq_sqrt hS, Real.norm_eq_abs, sq_abs]
          exact Finset.single_le_sum (f := fun z ↦ (L (energyCoordinates ∘ z)) ^ 2)
            (fun z _ ↦ sq_nonneg _) (Finset.mem_univ v)
        exact mul_le_mul (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ coordinate_bound _ _))
          hv (norm_nonneg _) (by positivity)
      _ = _ := by simp [M]; ring
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by dsimp only [M]; rw [mul_pow, Real.sq_sqrt hS])

private theorem jet_dir_eq {f : P → ℝ} (hf : ContDiff ℝ ∞ f) {j : ℕ} (u : Fin j → P) (v : P) :
    dir v (fun p ↦ iteratedFDeriv ℝ j f p u) =
      fun p ↦ iteratedFDeriv ℝ (j+1) f p (Fin.cons v u) := by
  funext p
  simpa [dir] using (jet_step hf (Fin.cons v u) p).symm

private def cubicConstant (m : ℕ) (R : ℝ) : ℝ :=
  ‖(4 * Real.pi)⁻¹‖ * 4 ^ m *
    ((1 + R ^ 2) * Measure.real (Measure.toSphere (volume : Measure ℝ³)) univ * (2 + R) ^ 3)

private theorem cubicConstant_nonneg (m : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ cubicConstant m R := by unfold cubicConstant; positivity

private theorem jet_energy {m : ℕ} : ∃ K ≥ (0 : ℝ), ∀ {T A : ℝ} {F G : ℝ³ → ℝ → ℝ},
    0 < T → 0 ≤ A → ContDiff ℝ ∞ (uncurry G) → EqOn (uncurry F) (uncurry G) (slab T) →
    HasCubicDecay T (m+3) A F → ∀ {j : ℕ} (hj : j ≤ m) (u : Fin j → P), (∀ i, ‖u i‖ ≤ 1) →
    ∀ t ∈ Icc 0 T, let w := fun p ↦ iteratedFDeriv ℝ j (uncurry (kirchhoff G)) p u
      Integrable (fun x ↦ energyDensity w (x,t)) ∧
        ∫ x, energyDensity w (x,t) ≤ K * (1 + T) * Real.log (2 + T) * A ^ 2 := by
  obtain ⟨C, hC, hpoint⟩ := Wave.pointwise_global (m+3)
  let W := ∫ x, weight x ^ 2
  let Q := ∫ x, weight x * (bracket x)⁻¹
  have hW : 0 ≤ W := integral_nonneg (fun _ ↦ sq_nonneg _)
  have hQ : 0 ≤ Q := integral_nonneg (fun x ↦ mul_nonneg (weight_nonneg _) (inv_nonneg.mpr (bracket_pos x).le))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let J := cubicConstant (m+3) 1
  have hJ : 0 ≤ J := cubicConstant_nonneg _ zero_le_one
  refine ⟨4 * J ^ 2 * W / Real.log 2 + 2 * C * Q, by positivity, ?_⟩
  intro T A F G hT hA hG he hF j hj u hu t ht
  dsimp only
  let w := fun p ↦ iteratedFDeriv ℝ j (uncurry (kirchhoff G)) p u
  let ψ := uncurry (kirchhoff G)
  let g := fun p ↦ iteratedFDeriv ℝ j (uncurry G) p u
  have hψ := smooth_kirchhoff hG
  have hw : ContDiff ℝ ∞ w :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ P) ℝ u).contDiff.comp (hψ.iteratedFDeriv_right (by simp))
  have hg : Continuous g := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ P) ℝ u).contDiff.comp
    (hG.iteratedFDeriv_right (by simp : ∞ + (j : ℕ∞ω) ≤ ∞))).continuous
  have hle {n : ℕ} {f : P → ℝ} (p : P) (v : Fin n → P) (hv : ∀ i, ‖v i‖ ≤ 1) :
      ‖iteratedFDeriv ℝ n f p v‖ ≤ ‖iteratedFDeriv ℝ n f p‖ :=
    (iteratedFDeriv ℝ n f p).le_opNorm_mul_prod_of_le (b := fun _ ↦ 1) hv |>.trans_eq (by simp)
  have hb (R : ℝ) (p : P) (hp : p ∈ slab T) (hpR : p.2 ≤ R) (v : P) (hv : ‖v‖ ≤ 1) :
      ‖dir v w p‖ ≤ cubicConstant (m+3) R * A * weight p.1 := by
    rw [jet_dir_eq hψ u v]
    exact (hle p _ (Fin.cases hv hu)).trans (cubic_global _ hT hG he hF (by omega) p hp hpR)
  have hb₂ (p : P) (hp : p ∈ slab T) (v r : P) (hv : ‖v‖ ≤ 1) (hr : ‖r‖ ≤ 1) :
      ‖dir v (dir r w) p‖ ≤ cubicConstant (m+3) T * A * weight p.1 := by
    rw [jet_dir_eq hψ u r, jet_dir_eq hψ (Fin.cons r u) v]
    exact (hle p _ (Fin.cases hv (Fin.cases hr hu))).trans (cubic_global _ hT hG he hF (by omega) p hp hp.2.2)
  have hlog : Real.log 2 ≤ Real.log (2 + T) := Real.log_le_log (by norm_num) (by linarith)
  have hlog0 : 0 ≤ Real.log (2 + T) := hlog2.le.trans hlog
  obtain ⟨hi, hI⟩ := energy_estimate hw hg
    (mul_nonneg (cubicConstant_nonneg _ hT.le) hA) (I := J * A) (by positivity)
    (D := C * Real.log (2 + T) * A) hA
    (fun p hp v hv ↦ hb T p hp hp.2.2 v hv)
    hb₂ (fun x v hv ↦ hb 1 (x,0) ⟨mem_univ _, le_rfl, hT.le⟩ zero_le_one v hv)
    (fun p hp ↦ by
      rw [jet_dir_eq hψ u temporal]
      exact (hle p _ (Fin.cases (by simp [norm_temporal]) hu)).trans
        (hpoint hT hG he hF _ (by omega) p hp))
    (fun p hp ↦ (hle p u hu).trans (by rw [← slab_jet_eq hT hG he j hp]; exact hF j (by omega) p.1 p.2 hp.2))
    (fun p hp ↦ waveOp_jet hψ hG (fun y hy ↦ kirchhoff_waveOp hG y hy.le) u p hp) ht
  refine ⟨hi, hI.trans ?_⟩
  have hcoef : 4 * J ^ 2 * W ≤ (4 * J ^ 2 * W / Real.log 2) * Real.log (2 + T) := by
    calc
      _ = (4 * J ^ 2 * W / Real.log 2) * Real.log 2 := (div_mul_cancel₀ _ hlog2.ne').symm
      _ ≤ _ := by gcongr
  change 4 * (J * A) ^ 2 * W + t * (2 * A * (C * Real.log (2 + T) * A) * Q) ≤ _
  calc
    _ ≤ (4 * J ^ 2 * W / Real.log 2 + 2 * C * Q) * Real.log (2 + T) * A ^ 2 +
          t * (4 * J ^ 2 * W / Real.log 2 + 2 * C * Q) * Real.log (2 + T) * A ^ 2 := by
      have h := mul_le_mul_of_nonneg_right hcoef (sq_nonneg A)
      nlinarith only [h, mul_nonneg (by positivity : 0 ≤ 2 * C * Q) (mul_nonneg hlog0 (sq_nonneg A)),
        mul_nonneg (show 0 ≤ t * (4 * J ^ 2 * W / Real.log 2) by positivity [ht.1])
          (mul_nonneg hlog0 (sq_nonneg A))]
    _ ≤ _ := by
      rw [show (4 * J ^ 2 * W / Real.log 2 + 2 * C * Q) * (1 + T) * Real.log (2 + T) * A ^ 2 =
        (4 * J ^ 2 * W / Real.log 2 + 2 * C * Q) * Real.log (2 + T) * A ^ 2 +
          T * (4 * J ^ 2 * W / Real.log 2 + 2 * C * Q) * Real.log (2 + T) * A ^ 2 by ring]
      gcongr
      exact ht.2

/-- W5: Lemma 7.4 for Kirchhoff's solution. All derivatives of orders `1, …, m + 1` have square-root growth in energy. -/
theorem local_wave_energy (m : ℕ) : ∃ C : ℝ, ∀ {T A : ℝ} {F : ℝ³ → ℝ → ℝ}, 0 < T →
    ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ Icc 0 T) → HasCubicDecay T (m + 3) A F → ∀ k, 1 ≤ k → k ≤ m + 1 → ∀ t ∈ Icc 0 T,
      Integrable (fun x ↦ ‖iteratedFDerivWithin ℝ k (uncurry (kirchhoff F)) (univ ×ˢ Icc 0 T) (x, t)‖ ^ 2) ∧
      ∫ x, ‖iteratedFDerivWithin ℝ k (uncurry (kirchhoff F)) (univ ×ˢ Icc 0 T) (x, t)‖ ^ 2 ≤
        C * (1 + T) * Real.log (2 + T) * A ^ 2 := by
  obtain ⟨B, hB, h⟩ := jet_energy (m := m)
  refine ⟨(4 : ℝ) ^ (3 * (m + 1)) * B, ?_⟩
  intro T A F hT hF hd k hk hk' t ht
  obtain ⟨G, hG, he, heψ⟩ := smooth_extension hT hF
  have hA : 0 ≤ A := by simpa using (norm_nonneg _).trans (hd 0 (by omega) 0 0 ⟨le_rfl, hT.le⟩)
  let ψ := uncurry (kirchhoff G)
  have hψ := smooth_kirchhoff hG
  have hψeq (x : ℝ³) := slab_jet_eq hT hψ heψ k (p := (x,t)) ⟨mem_univ _, ht⟩
  simp_rw [hψeq]
  let J (x : ℝ³) := iteratedFDeriv ℝ k ψ (x,t)
  have hjc : Continuous J := (hψ.iteratedFDeriv_right (by simp : (0 : ℕ∞ω) + k ≤ ∞)).continuous.comp
    (continuous_id.prodMk continuous_const)
  have hJ (x : ℝ³) : ‖J x‖ ≤ cubicConstant (m+3) T * A * weight x :=
    cubic_global _ hT hG he hd (by omega) (x,t) ⟨mem_univ _, ht⟩ ht.2
  have hi : Integrable (fun x ↦ ‖J x‖ ^ 2) := by
    refine (integrable_weight_sq.const_mul ((cubicConstant (m+3) T * A) ^ 2)).mono'
      (hjc.norm.pow 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hJ x) _
  have hb (v : Fin k → Fin 3 ⊕ Unit) : Integrable (fun x ↦ J x (energyCoordinates ∘ v) ^ 2) ∧
      ∫ x, J x (energyCoordinates ∘ v) ^ 2 ≤ B * (1 + T) * Real.log (2 + T) * A ^ 2 := by
    cases k with
    | zero => omega
    | succ j =>
      let u := Fin.tail (energyCoordinates ∘ v)
      obtain ⟨hiE, hE⟩ := h hT hA hG he hd (j := j) (by omega) u (fun i ↦ (coordinate_norm _).le) t ht
      let w := fun p ↦ iteratedFDeriv ℝ j ψ p u
      have heq (x : ℝ³) : J x (energyCoordinates ∘ v) = dir (energyCoordinates (v 0)) w (x,t) :=
        jet_step hψ _ _
      have hdom (x : ℝ³) : J x (energyCoordinates ∘ v) ^ 2 ≤ energyDensity w (x,t) := by
        rw [heq]
        cases hv : v 0 with
        | inl i =>
          simp only [energyCoordinates, energyDensity]
          exact (Finset.single_le_sum (f := fun i ↦ dir (spatial i) w (x,t) ^ 2)
            (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left (sq_nonneg _))
        | inr _ =>
          simp only [energyCoordinates, energyDensity]
          exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))
      have hc : Continuous (fun x ↦ J x (energyCoordinates ∘ v) ^ 2) :=
        (((ContinuousMultilinearMap.apply ℝ _ _ (energyCoordinates ∘ v)).continuous.comp hjc).pow 2)
      have hi' := hiE.mono' hc.aestronglyMeasurable (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hdom x)
      exact ⟨hi', (integral_mono hi' hiE hdom).trans hE⟩
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ x, (Fintype.card (Fin k → Fin 3 ⊕ Unit) : ℝ) ^ 2 *
          ∑ v : Fin k → Fin 3 ⊕ Unit, J x (energyCoordinates ∘ v) ^ 2 :=
      integral_mono hi ((integrable_finsetSum _ fun v _ ↦ (hb v).1).const_mul _) (fun x ↦ norm_jet_sq_le_coordinates (J x))
    _ ≤ (Fintype.card (Fin k → Fin 3 ⊕ Unit) : ℝ) ^ 2 *
        ((Fintype.card (Fin k → Fin 3 ⊕ Unit) : ℝ) * (B * (1 + T) * Real.log (2 + T) * A ^ 2)) := by
      rw [integral_const_mul, integral_finsetSum _ (fun v _ ↦ (hb v).1)]
      gcongr
      exact (Finset.sum_le_sum fun v _ ↦ (hb v).2).trans_eq (by simp)
    _ ≤ _ := by
      simp only [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, Nat.reduceAdd, Nat.cast_pow, Nat.cast_ofNat]
      have hpow : (4 : ℝ) ^ k ≤ 4 ^ (m+1) := pow_le_pow_right₀ (by norm_num) hk'
      have hlog : 0 ≤ Real.log (2 + T) := (Real.log_pos (by linarith)).le
      calc
        _ ≤ ((4 : ℝ) ^ (m+1)) ^ 2 *
            ((4 : ℝ) ^ (m+1) * (B * (1 + T) * Real.log (2 + T) * A ^ 2)) := by gcongr
        _ = _ := by rw [Nat.mul_comm 3 (m+1), pow_mul, mul_comm (4 ^ (m+1))]; ring

end GPFilament

end
