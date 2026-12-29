/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Wave.NewtonDecay
import all GPFilament.Wave.NewtonDecay
import all GPFilament.Wave.Energy

/-! # Energy balance for fields with quadratic spatial decay -/

@[expose] public section

open MeasureTheory Set Metric Function Filter
open scoped ContDiff

noncomputable section

namespace GPFilament

open Wave

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => ℝ³ × ℝ
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Icc (0 : ℝ) T)
local notation "ω" => decayWeight 2

private theorem decayWeight_sq_integrable : Integrable (fun x : ℝ³ ↦ ω x ^ 2) := by
  convert integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure ℝ³)) (r := 4) (by norm_num) using 1
  funext x
  unfold decayWeight
  rw [bracket_sq,inv_pow,show -(4 : ℝ) / 2 = -(2 : ℕ) by norm_num,
    Real.rpow_neg (by positivity),Real.rpow_natCast]

private theorem integrable_quadratic_mul {a b : ℝ³ → ℝ} {M N : ℝ} (ha : Continuous a) (hb : Continuous b)
    (h₁ : ∀ x, ‖a x‖ ≤ M * ω x) (h₂ : ∀ x, ‖b x‖ ≤ N * ω x)
    (hM : 0 ≤ M) : Integrable (fun x ↦ a x * b x) := by
  apply (decayWeight_sq_integrable.const_mul (M * N)).mono' (ha.mul hb).aestronglyMeasurable
  refine .of_forall fun x ↦ ?_
  change ‖a x * b x‖ ≤ _
  rw [norm_mul, show M * N * ω x ^ 2 = (M * ω x) * (N * ω x) by ring]
  exact mul_le_mul (h₁ _) (h₂ _) (norm_nonneg _) (mul_nonneg hM ((decayWeight_pos 2 _).le))

private theorem quadratic_spatial_work {w : P → ℝ} (hw : ContDiff ℝ ∞ w) (t : ℝ)
    {B : ℝ} (hB : 0 ≤ B)
    (h₁ : ∀ x v, ‖v‖ ≤ 1 → ‖dir v w (x,t)‖ ≤ B * ω x)
    (h₂ : ∀ x u v, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖dir u (dir v w) (x,t)‖ ≤ B * ω x)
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
        exact integrable_quadratic_mul hf' hg.continuous (fun x ↦ h₂ x _ _ (by simp [norm_spatial]) (by simp [norm_spatial]))
          (fun x ↦ h₁ x _ (by simp [norm_temporal])) hB)
    (by simp_rw [hgE]
        exact integrable_quadratic_mul hf.continuous hg' (fun x ↦ h₁ x _ (by simp [norm_spatial]))
          (fun x ↦ h₂ x _ _ (by simp [norm_spatial]) (by simp [norm_temporal])) hB)
    (integrable_quadratic_mul hf.continuous hg.continuous (fun x ↦ h₁ x _ (by simp [norm_spatial]))
      (fun x ↦ h₁ x _ (by simp [norm_temporal])) hB)
    (fun x _ ↦ hf.differentiable (by simp) x) (fun x _ ↦ hg.differentiable (by simp) x)
  simpa only [hfE, hgE] using h

private theorem quadratic_energy_balance {w g : P → ℝ} (hw : ContDiff ℝ ∞ w)
    {T B : ℝ} (hB : 0 ≤ B)
    (h₁ : ∀ p ∈ (slab T), ∀ v, ‖v‖ ≤ 1 → ‖dir v w p‖ ≤ B * ω p.1)
    (h₂ : ∀ p ∈ (slab T), ∀ u v, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖dir u (dir v w) p‖ ≤ B * ω p.1)
    (heq : ∀ p : P, 0 < p.2 → waveOp w p = g p) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∀ r ∈ Icc 0 T, Integrable (fun x ↦ energyDensity w (x,r))) ∧
    (IntervalIntegrable (fun r ↦ ∫ x, g (x,r) * dir temporal w (x,r)) volume 0 t) ∧
    ((∫ x, energyDensity w (x,t)) - ∫ x, energyDensity w (x,0)) =
      -2 * ∫ r in (0 : ℝ)..t, ∫ x, g (x,r) * dir temporal w (x,r) := by
  let E (r : ℝ) := ∫ x, energyDensity w (x,r)
  have hc : ∀ v, Continuous (dir v w) := fun v ↦ (dir_smooth hw v).continuous
  have hc₂ : ∀ u v, Continuous (dir u (dir v w)) := fun u v ↦ (dir_smooth (dir_smooth hw v) u).continuous
  have hpoint {p : P} {M : ℝ} (hM : 0 ≤ M) (hdir : ∀ v, ‖v‖ ≤ 1 → ‖dir v w p‖ ≤ M * ω p.1) :
      ‖energyDensity w p‖ ≤ 4 * M ^ 2 * ω p.1 ^ 2 := by
    have hs (v : P) (hv : ‖v‖ ≤ 1) : dir v w p ^ 2 ≤ M ^ 2 * ω p.1 ^ 2 := by
      rw [← sq_abs, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hdir v hv) _
    rw [Real.norm_of_nonneg (by unfold energyDensity; positivity)]
    calc
      _ ≤ M ^ 2 * ω p.1 ^ 2 + ∑ _ : Fin 3, M ^ 2 * ω p.1 ^ 2 :=
        add_le_add (hs _ (by simp [norm_temporal])) (Finset.sum_le_sum fun j _ ↦ hs _ (by simp [norm_spatial]))
      _ = _ := by simp; ring
  have hEc : Continuous (energyDensity w) := by
    unfold energyDensity
    exact ((hc _).pow 2).add (continuous_finsetSum _ fun i _ ↦ (hc _).pow 2)
  have hEi (r : ℝ) (hr : r ∈ Icc 0 T) : Integrable (fun x ↦ energyDensity w (x,r)) :=
    (decayWeight_sq_integrable.const_mul (4 * B ^ 2)).mono' (hEc.comp (by fun_prop)).aestronglyMeasurable
      (.of_forall fun x ↦ hpoint hB (h₁ (x,r) ⟨mem_univ _, hr⟩))
  have hRc : Continuous (energyRate w) := by
    unfold energyRate
    exact continuous_const.mul (((hc _).mul (hc₂ _ _)).add
      (continuous_finsetSum _ fun i _ ↦ (hc _).mul (hc₂ _ _)))
  have hRprod : Integrable (energyRate w)
      ((volume : Measure ℝ³).prod ((volume : Measure ℝ).restrict (Ioc 0 t))) := by
    have hmajor := (decayWeight_sq_integrable.const_mul (8 * B ^ 2)).comp_fst
      (ν := (volume : Measure ℝ).restrict (Ioc 0 t))
    refine hmajor.mono' hRc.aestronglyMeasurable ?_
    have hevent : ∀ᵐ p : P ∂(volume : Measure ℝ³).prod (volume.restrict (Ioc 0 t)), p.2 ∈ Ioc 0 t :=
      (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioc)).mpr
        (.of_forall fun _ ↦ ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hevent] with p hp
    have hp' : p ∈ slab T := ⟨mem_univ _, hp.1.le, hp.2.trans ht.2⟩
    have hn (v u : P) (hv : ‖v‖ ≤ 1) (hu : ‖u‖ ≤ 1) :
        ‖dir v w p * dir v (dir u w) p‖ ≤ B ^ 2 * ω p.1 ^ 2 := by
      rw [norm_mul, ← mul_pow, sq]
      exact mul_le_mul (h₁ p hp' v hv) (h₂ p hp' v u hv hu) (norm_nonneg _)
        (mul_nonneg hB ((decayWeight_pos 2 _).le))
    unfold energyRate
    rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hk : ‖dir temporal w p * dir temporal (dir temporal w) p +
          ∑ j : Fin 3, dir (spatial j) w p * dir (spatial j) (dir temporal w) p‖ ≤
        B ^ 2 * ω p.1 ^ 2 + ∑ _ : Fin 3, B ^ 2 * ω p.1 ^ 2 :=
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
      integrable_quadratic_mul ((hc _).comp (by fun_prop)) ((hc₂ _ _).comp (by fun_prop))
        (fun x ↦ h₁ (x,r) ⟨mem_univ _, hrT⟩ _ hv) (fun x ↦ h₂ (x,r) ⟨mem_univ _, hrT⟩ _ _ hv hu) hB
    have hi' (i : Fin 3) : Integrable (fun x ↦ dir (spatial i) (dir (spatial i) w) (x,r) * dir temporal w (x,r)) :=
      integrable_quadratic_mul ((hc₂ _ _).comp (by fun_prop)) ((hc _).comp (by fun_prop))
        (fun x ↦ h₂ (x,r) ⟨mem_univ _, hrT⟩ _ _ (by simp [norm_spatial]) (by simp [norm_spatial]))
        (fun x ↦ h₁ (x,r) ⟨mem_univ _, hrT⟩ _ (by simp [norm_temporal])) hB
    unfold energyRate
    rw [integral_const_mul, integral_add (hi _ _ (by simp [norm_temporal]) (by simp [norm_temporal]))
      (integrable_finsetSum _ fun i _ ↦ hi _ _ (by simp [norm_spatial]) (by simp [norm_temporal])),
      integral_finsetSum _ (fun i _ ↦ hi _ _ (by simp [norm_spatial]) (by simp [norm_temporal]))]
    simp_rw [quadratic_spatial_work hw r hB (fun x ↦ h₁ (x,r) ⟨mem_univ _, hrT⟩)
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
  have hh (r : ℝ) (hr : r ∈ Ioc 0 t) :
      (∫ x, g (x,r) * dir temporal w (x,r)) = (-2:ℝ)⁻¹ * ∫ x, energyRate w (x,r) := by
    rw [hwork r hr]
    ring
  have hi : IntegrableOn (fun r ↦ ∫ x, energyRate w (x,r)) (Ioc 0 t) := hRprod.integral_prod_right
  have hi' : IntegrableOn (fun r ↦ ∫ x, g (x,r) * dir temporal w (x,r)) (Ioc 0 t) :=
    IntegrableOn.congr_fun (hi.const_mul ((-2:ℝ)⁻¹)) (fun r hr ↦ (hh r hr).symm) measurableSet_Ioc
  refine ⟨hEi, intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1 |>.mpr hi', ?_⟩
  rw [show (∫ x, energyDensity w (x,t)) - ∫ x, energyDensity w (x,0) = E t-E 0 from rfl, hbalance]
  rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
    setIntegral_congr_fun measurableSet_Ioc hh, integral_const_mul]
  ring

end GPFilament

end
