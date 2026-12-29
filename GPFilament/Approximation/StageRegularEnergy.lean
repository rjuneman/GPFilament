/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Wave.Global
import all GPFilament.Wave.Energy
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Uniqueness for a smooth wave with square-integrable derivatives -/

@[expose] public noncomputable section

open Set MeasureTheory Function Filter
open scoped ContDiff Interval Laplacian

namespace GPFilament.StageRegular

open Wave

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => ℝ³ × ℝ

def L2Slab (T : ℝ) (f : P → ℝ) : Prop :=
  ∃ B, ∀ t ∈ Icc 0 T, Integrable (fun x ↦ f (x,t)^2) ∧ ∫ x, f (x,t)^2 ≤ B

private def L1Slab (T : ℝ) (f : P → ℝ) : Prop :=
  ∃ B, ∀ t ∈ Icc 0 T, Integrable (fun x ↦ f (x,t)) ∧ ∫ x, ‖f (x,t)‖ ≤ B

private theorem product_L1 {T : ℝ} {a b : P → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hA : L2Slab T a) (hB : L2Slab T b) : L1Slab T (a*b) := by
  obtain ⟨A,hA⟩ := hA
  obtain ⟨B,hB⟩ := hB
  refine ⟨(A+B)/2,fun t ht ↦ ?_⟩
  obtain ⟨hi,hI⟩ := hA t ht
  obtain ⟨hj,hJ⟩ := hB t ht
  have hc : Continuous (fun x : ℝ³ ↦ a (x,t) * b (x,t)) :=
    (ha.mul hb).comp (continuous_id.prodMk continuous_const)
  have he (x : ℝ³) : ‖a (x,t)*b (x,t)‖ ≤ (a (x,t)^2+b (x,t)^2)/2 := by
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,← sq_abs (a (x,t)),← sq_abs (b (x,t))]
    nlinarith only [sq_nonneg (|a (x,t)|-|b (x,t)|)]
  have hK := (hi.add hj).div_const 2
  have hk := hK.mono' hc.aestronglyMeasurable (.of_forall he)
  refine ⟨hk, (integral_mono hk.norm hK he).trans ?_⟩
  rw [integral_div]
  simp only [Pi.add_apply]
  rw [integral_add hi hj]
  linarith

private theorem L1Slab.integrable_prod {T t : ℝ} (ht : t ∈ Icc 0 T)
    {f : P → ℝ} (hf : L1Slab T f) (hc : Continuous f) :
    Integrable f ((volume : Measure ℝ³).prod ((volume : Measure ℝ).restrict (Ioc 0 t))) := by
  obtain ⟨B,hB⟩ := hf
  let ν := (volume : Measure ℝ).restrict (Ioc 0 t)
  have : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hme : AEStronglyMeasurable f ((volume : Measure ℝ³).prod ν) := hc.aestronglyMeasurable
  have hsub : Ioc 0 t ⊆ Icc 0 T := fun _ h ↦ ⟨h.1.le,h.2.trans ht.2⟩
  refine (integrable_prod_iff' hme).mpr ⟨?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact (hB r (hsub hr)).1
  · refine (integrable_const B).mono' hc.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact (hB r (hsub hr)).2

inductive EnergyDirection : P → Prop
  | space (j : Fin 3) : EnergyDirection (spatial j)
  | time : EnergyDirection temporal

/-- Smooth zero-data uniqueness from uniform square integrability of the first two derivatives. -/
theorem wave_zero {T : ℝ} (hT : 0 < T) {w : P → ℝ} (hw : ContDiff ℝ ∞ w)
    (hfirst : ∀ v, EnergyDirection v → L2Slab T (dir v w))
    (hsecond : ∀ u v, EnergyDirection v → L2Slab T (dir u (dir v w)))
    (hwave : ∀ x, ∀ t ∈ Icc 0 T, waveOp w (x,t) = 0)
    (hzero : ∀ x, w (x,0) = 0 ∧ dir temporal w (x,0) = 0) :
    ∀ x, ∀ t ∈ Icc 0 T, w (x,t) = 0 := by
  have hc (v : P) : Continuous (dir v w) := (dir_smooth hw v).continuous
  have hc₂ (u v : P) : Continuous (dir u (dir v w)) := (dir_smooth (dir_smooth hw v) u).continuous
  have hp {u d : P} (hu : EnergyDirection u) (v : P) (hd : EnergyDirection d) :
      L1Slab T (dir u w * dir v (dir d w)) :=
    product_L1 (hc _) (hc₂ _ _) (hfirst _ hu) (hsecond _ _ hd)
  have hi {u d : P} (hu : EnergyDirection u) (v : P) (hd : EnergyDirection d) (r : ℝ) (hr : r ∈ Icc 0 T) :
      Integrable (fun x ↦ dir u w (x,r) * dir v (dir d w) (x,r)) := ((hp hu v hd).choose_spec r hr).1
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have hEi (r : ℝ) (hr : r ∈ Icc 0 T) : Integrable (fun x ↦ energyDensity w (x,r)) :=
    ((hfirst _ .time).choose_spec r hr).1.add (integrable_finsetSum _ fun i _ ↦ ((hfirst _ (.space i)).choose_spec r hr).1)
  have hRc : Continuous (energyRate w) := continuous_const.mul
    (((hc _).mul (hc₂ _ _)).add (continuous_finsetSum _ fun i _ ↦ (hc _).mul (hc₂ _ _)))
  have hRprod (t : ℝ) (ht : t ∈ Icc 0 T) :
      Integrable (energyRate w) ((volume : Measure ℝ³).prod ((volume : Measure ℝ).restrict (Ioc 0 t))) := by
    apply Integrable.const_mul
    apply Integrable.add ((hp .time temporal .time).integrable_prod ht ((hc _).mul (hc₂ _ _)))
    exact integrable_finsetSum _ fun j _ ↦ (hp (.space j) (spatial j) .time).integrable_prod ht
      ((hc _).mul (hc₂ _ _))
  have hparts (r : ℝ) (hr : r ∈ Icc 0 T) (j : Fin 3) :
      (∫ x, dir (spatial j) w (x,r) * dir (spatial j) (dir temporal w) (x,r)) =
        -(∫ x, dir (spatial j) (dir (spatial j) w) (x,r) * dir temporal w (x,r)) := by
    let f (x : ℝ³) := dir (spatial j) w (x,r)
    let g (x : ℝ³) := dir temporal w (x,r)
    have hslice : ContDiff ℝ ∞ (fun x : ℝ³ ↦ (x,r)) := by fun_prop
    have hf : ContDiff ℝ ∞ f := (dir_smooth hw _).comp hslice
    have hg : ContDiff ℝ ∞ g := (dir_smooth hw _).comp hslice
    let e := EuclideanSpace.single j (1 : ℝ)
    have hfE (x : ℝ³) : fderiv ℝ f x e = dir (spatial j) (dir (spatial j) w) (x,r) :=
      dir_space (dir_smooth hw _) x r j
    have hgE (x : ℝ³) : fderiv ℝ g x e = dir (spatial j) (dir temporal w) (x,r) :=
      dir_space (dir_smooth hw _) x r j
    have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := e)
      (f := f) (g := g) (by simp_rw [hfE,mul_comm _ (g _)]; exact hi .time (spatial j) (.space j) r hr)
      (by simpa only [hgE] using hi (.space j) (spatial j) .time r hr) (product_L1 (hc _) (hc _) (hfirst _ (.space j)) (hfirst _ .time) |>.choose_spec r hr |>.1)
      (fun x _ ↦ hf.differentiable (by simp) x) (fun x _ ↦ hg.differentiable (by simp) x)
    simpa only [hfE,hgE] using he
  have hwork (r : ℝ) (hr : r ∈ Icc 0 T) : (∫ x, energyRate w (x,r)) = 0 := by
    have hi' (j : Fin 3) :
        Integrable (fun x ↦ dir (spatial j) (dir (spatial j) w) (x,r) * dir temporal w (x,r)) := by
      simpa only [mul_comm] using hi .time (spatial j) (.space j) r hr
    unfold energyRate
    rw [integral_const_mul,integral_add (hi .time temporal .time r hr) (integrable_finsetSum _ fun j _ ↦ hi (.space j) (spatial j) .time r hr),
      integral_finsetSum _ (fun j _ ↦ hi (.space j) (spatial j) .time r hr)]
    simp_rw [hparts r hr,Finset.sum_neg_distrib,← integral_finsetSum _ (fun j _ ↦ hi' j)]
    have he (x : ℝ³) := congrArg (fun z : ℝ ↦ z * dir temporal w (x,r)) (hwave x r hr)
    simp only [waveOp,sub_mul,Finset.sum_mul,zero_mul] at he
    have heq : (∫ x, ∑ j : Fin 3, dir (spatial j) (dir (spatial j) w) (x,r) * dir temporal w (x,r)) =
        ∫ x, dir temporal w (x,r) * dir temporal (dir temporal w) (x,r) :=
      integral_congr_ae (.of_forall fun x ↦ (sub_eq_zero.mp (he x)).trans (mul_comm _ _))
    rw [heq,add_neg_cancel,mul_zero]
  have hEzero (x : ℝ³) : energyDensity w (x,0) = 0 := by
    have he : (fun y : ℝ³ ↦ w (y,0)) = 0 := funext fun y ↦ (hzero y).1
    have hsj (j : Fin 3) : dir (spatial j) w (x,0) = 0 := by rw [← dir_space hw,he,fderiv_zero]; rfl
    simp [energyDensity,(hzero x).2,hsj]
  have henergy (t : ℝ) (ht : t ∈ Icc 0 T) : (∫ x, energyDensity w (x,t)) = 0 := by
    have hFTC (x : ℝ³) : (∫ r in (0 : ℝ)..t, energyRate w (x,r)) =
        energyDensity w (x,t) - energyDensity w (x,0) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ energy_rate w hw x r)
        ((hRc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    have hb : (∫ x, energyDensity w (x,t)) - (∫ x, energyDensity w (x,0)) =
        ∫ r in Ioc (0 : ℝ) t, ∫ x, energyRate w (x,r) := by
      rw [← integral_sub (hEi t ht) (hEi 0 h0)]
      simp_rw [← hFTC,intervalIntegral.integral_of_le ht.1]
      exact integral_integral_swap (hRprod t ht)
    rw [setIntegral_congr_fun measurableSet_Ioc (fun r hr ↦ hwork r ⟨hr.1.le,hr.2.trans ht.2⟩)] at hb
    simpa [hEzero] using hb
  have hdt (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ³) : dir temporal w (x,t) = 0 := by
    have hEc : Continuous (fun x : ℝ³ ↦ energyDensity w (x,t)) :=
      (((hc _).pow 2).add (continuous_finsetSum _ fun j _ ↦ (hc (spatial j)).pow 2)).comp
        (continuous_id.prodMk continuous_const)
    have hEn (y : ℝ³) : 0 ≤ energyDensity w (y,t) :=
      add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    by_contra hn
    have hpos : 0 < energyDensity w (x,t) :=
      add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hn) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hsupport : 0 < (volume : Measure ℝ³) (support (fun x ↦ energyDensity w (x,t))) :=
      hEc.isOpen_support.measure_pos _ ⟨x,ne_of_gt hpos⟩
    exact (ne_of_gt ((integral_pos_iff_support_of_nonneg hEn (hEi t ht)).mpr hsupport)) (henergy t ht)
  intro x t ht
  have hc : ContDiff ℝ ∞ (fun r ↦ w (x,r)) := hw.comp (by fun_prop)
  refine eq_of_derivWithin_eq (hc.differentiable (by simp)).differentiableOn (differentiableOn_const (0:ℝ))
    (fun r hr ↦ ?_) (hzero x).1 t ht
  rw [(dir_time hw x r).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc hT _ (Ico_subset_Icc_self hr)),
    hdt r (Ico_subset_Icc_self hr) x]
  exact (congrFun (derivWithin_const (Icc 0 T) (0 : ℝ)) r).symm

end GPFilament.StageRegular
