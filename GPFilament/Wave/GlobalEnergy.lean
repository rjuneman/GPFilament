/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Wave.Energy
public import GPFilament.Analysis.SobolevEmbedding
import all GPFilament.Wave.Energy
import all GPFilament.Wave.Pointwise
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-! # The unweighted wave energy for spatially compact sources -/

@[expose] public section

open MeasureTheory Set Metric Function Filter
open scoped ContDiff Topology InnerProductSpace Interval

noncomputable section

namespace GPFilament

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => ℝ³ × ℝ
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Set.Icc (0 : ℝ) T)

/-- The squared integral of every jet through order `m` is bounded by `A²` on the slab. -/
def HasSobolevBound (T : ℝ) (m : ℕ) (A : ℝ) (F : ℝ³ → ℝ → ℝ) : Prop :=
  0 ≤ A ∧ ∀ k ≤ m, ∀ t ∈ Icc 0 T, Integrable (fun x ↦ ‖iteratedFDerivWithin ℝ k (uncurry F) (slab T) (x,t)‖ ^ 2) ∧
    ∫ x, ‖iteratedFDerivWithin ℝ k (uncurry F) (slab T) (x,t)‖ ^ 2 ≤ A ^ 2

namespace Wave

open SobolevEmbedding

/-- A function vanishes outside a fixed spatial ball after accounting for the time variable. -/
def ConeSupport (R : ℝ) (w : P → ℝ) : Prop := ∀ p : P, R + |p.2| < ‖p.1‖ → w p = 0

theorem ConeSupport.jet {R : ℝ} {w : P → ℝ} (hw : ConeSupport R w) (k : ℕ) (p : P)
    (hp : R + |p.2| < ‖p.1‖) : iteratedFDeriv ℝ k w p = 0 := by
  have he : w =ᶠ[𝓝 p] (0 : P → ℝ) := by
    filter_upwards [(isOpen_lt (continuous_const.add continuous_snd.abs) continuous_fst.norm).mem_nhds hp]
      with q hq using hw q hq
  exact (he.iteratedFDeriv ℝ k).eq_of_nhds.trans (by simp)

theorem ConeSupport.dir {R : ℝ} {w : P → ℝ} (hw : ConeSupport R w) (v : P) :
    ConeSupport R (dir v w) := by
  intro p hp
  have hh := congrArg (fun A : P [×1]→L[ℝ] ℝ ↦ A ![v]) (hw.jet 1 p hp)
  change fderiv ℝ w p v = 0
  simpa only [iteratedFDeriv_one_apply, Matrix.cons_val_zero, zero_apply] using hh

theorem ConeSupport.compact_slice {R : ℝ} {w : P → ℝ} (hw : ConeSupport R w) (t : ℝ) :
    HasCompactSupport (fun x ↦ w (x,t)) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ³) (R+|t|))
  intro x hx
  rw [mem_closedBall_zero_iff]
  exact le_of_not_gt fun h ↦ hx (hw (x,t) h)

theorem kirchhoff_cone_support {R : ℝ} {G : ℝ³ → ℝ → ℝ}
    (hG : ∀ x t, R < ‖x‖ → G x t = 0) : ConeSupport R (uncurry (kirchhoff G)) := by
  intro p hp
  show kirchhoff G p.1 p.2 = 0
  unfold kirchhoff
  have he : (∫ r in (0 : ℝ)..p.2, r * ∫ z : sphere (0 : ℝ³) 1,
      G (p.1 + r • (z : ℝ³)) (p.2 - r) ∂Measure.toSphere volume) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun r hr ↦ ?_)).trans intervalIntegral.integral_zero
    have hr' : |r| ≤ |p.2| := by
      by_cases h : 0 ≤ p.2
      · rw [uIcc_of_le h] at hr
        simpa only [abs_of_nonneg h, abs_of_nonneg hr.1] using hr.2
      · rw [uIcc_of_ge (le_of_not_ge h)] at hr
        rw [abs_of_nonpos hr.2, abs_of_nonpos (le_of_not_ge h)]
        linarith [hr.1]
    have hz (z : sphere (0 : ℝ³) 1) : G (p.1 + r • (z : ℝ³)) (p.2-r) = 0 := by
      apply hG
      have hh : ‖p.1‖ ≤ ‖p.1 + r • (z : ℝ³)‖ + ‖r • (z : ℝ³)‖ := by
        simpa only [add_sub_cancel_right, norm_neg] using norm_sub_le (p.1 + r • (z : ℝ³)) (r • (z : ℝ³))
      rw [norm_smul, mem_sphere_zero_iff_norm.mp z.2, mul_one, Real.norm_eq_abs] at hh
      linarith
    simp [hz]
  rw [he, mul_zero]

private theorem energy_compact {R : ℝ} {w : P → ℝ} (hw : ConeSupport R w) (t : ℝ) :
    HasCompactSupport (fun x ↦ energyDensity w (x,t)) := by
  apply ConeSupport.compact_slice (R := R)
  intro p hp
  simp only [energyDensity, hw.dir _ p hp, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero, add_zero]

private theorem space_parts {R : ℝ} {w : P → ℝ} (hw : ContDiff ℝ ∞ w) (hs : ConeSupport R w)
    (t : ℝ) (j : Fin 3) :
    (∫ x, dir (spatial j) w (x,t) * dir (spatial j) (dir temporal w) (x,t)) =
      -(∫ x, dir (spatial j) (dir (spatial j) w) (x,t) * dir temporal w (x,t)) := by
  let f (x : ℝ³) := dir (spatial j) w (x,t)
  let g (x : ℝ³) := dir temporal w (x,t)
  have hc : ContDiff ℝ ∞ (fun x : ℝ³ ↦ (x,t)) := by fun_prop
  have hf : ContDiff ℝ ∞ f := (dir_smooth hw _).comp hc
  have hg : ContDiff ℝ ∞ g := (dir_smooth hw _).comp hc
  have hfc := (hs.dir (spatial j)).compact_slice t
  have hgc := (hs.dir temporal).compact_slice t
  have hi {a b : ℝ³ → ℝ} (ha : Continuous a) (hb : Continuous b) (hs : HasCompactSupport a) :
      Integrable (fun x ↦ a x * b x) := (ha.mul hb).integrable_of_hasCompactSupport hs.mul_right
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := EuclideanSpace.single j 1)
    (f := f) (g := g)
    (hi ((hf.continuous_fderiv (by simp)).clm_apply continuous_const) hg.continuous (hfc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single j 1)))
    (hi hf.continuous ((hg.continuous_fderiv (by simp)).clm_apply continuous_const) hfc)
    (hi hf.continuous hg.continuous hfc)
    (fun x _ ↦ hf.differentiable (by simp) x) (fun x _ ↦ hg.differentiable (by simp) x)
  have hfE (x : ℝ³) : fderiv ℝ f x (EuclideanSpace.single j 1) =
      dir (spatial j) (dir (spatial j) w) (x,t) := dir_space (dir_smooth hw _) x t j
  have hgE (x : ℝ³) : fderiv ℝ g x (EuclideanSpace.single j 1) =
      dir (spatial j) (dir temporal w) (x,t) := dir_space (dir_smooth hw _) x t j
  simpa only [hfE,hgE] using h

private theorem cone_integrable_prod {R t : ℝ} {w : P → ℝ} (hw : Continuous w)
    (hs : ConeSupport R w) (_ht : 0 ≤ t) :
    Integrable w ((volume : Measure ℝ³).prod ((volume : Measure ℝ).restrict (Ioc 0 t))) := by
  rw [← Measure.restrict_univ (μ := (volume : Measure ℝ³)), Measure.prod_restrict]
  change IntegrableOn w (univ ×ˢ Ioc (0 : ℝ) t)
  let K := closedBall (0 : ℝ³) (R+t) ×ˢ Icc (0 : ℝ) t
  have hK : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hi := hw.continuousOn.integrableOn_compact (μ := (volume : Measure ℝ³).prod volume) hK
  have hme : MeasurableSet ((univ : Set ℝ³) ×ˢ Ioc (0 : ℝ) t) := MeasurableSet.univ.prod measurableSet_Ioc
  rw [← integrable_indicator_iff hme]
  refine (integrableOn_iff_integrable_of_support_subset (s := K) ?_).mp
    (hi.norm.mono' (hw.aestronglyMeasurable.indicator hme)
      (.of_forall fun p ↦ norm_indicator_le_norm_self w p))
  intro p hp
  have hh : p ∈ univ ×ˢ Ioc (0 : ℝ) t := by
    by_contra ht'
    exact hp (indicator_of_notMem ht' _)
  refine ⟨?_, Ioc_subset_Icc_self hh.2⟩
  by_contra hp'
  apply hp
  rw [indicator_of_mem hh]
  apply hs
  rw [mem_closedBall_zero_iff, not_le] at hp'
  rw [abs_of_nonneg hh.2.1.le]
  linarith [hh.2.2]

private theorem energy_balance {R : ℝ} {w g : P → ℝ} (hw : ContDiff ℝ ∞ w)
    (hs : ConeSupport R w) (heq : ∀ p : P, 0 ≤ p.2 → waveOp w p = g p)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ x, energyDensity w (x,t)) - (∫ x, energyDensity w (x,0)) =
      ∫ r in (0 : ℝ)..t, -2 * ∫ x, g (x,r) * dir temporal w (x,r) := by
  have hc : ∀ v, Continuous (dir v w) := fun v ↦ (dir_smooth hw v).continuous
  have hc₂ : ∀ u v, Continuous (dir u (dir v w)) := fun u v ↦ (dir_smooth (dir_smooth hw v) u).continuous
  have hEc : Continuous (energyDensity w) := ((hc _).pow 2).add (continuous_finsetSum _ fun i _ ↦ (hc _).pow 2)
  have hRc : Continuous (energyRate w) := continuous_const.mul
    (((hc _).mul (hc₂ _ _)).add (continuous_finsetSum _ fun i _ ↦ (hc _).mul (hc₂ _ _)))
  have hEi (r : ℝ) : Integrable (fun x ↦ energyDensity w (x,r)) :=
    (hEc.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport (energy_compact hs r)
  have hRcS : ConeSupport R (energyRate w) := fun p hp ↦ by
    have hz (v : P) := hs.dir v p hp
    simp [energyRate, hz]
  have hRprod := cone_integrable_prod hRc hRcS ht

  have hFTC (x : ℝ³) : (∫ r in (0 : ℝ)..t, energyRate w (x,r)) =
      energyDensity w (x,t) - energyDensity w (x,0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ energy_rate w hw x r)
      ((hRc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
  have hbalance : (∫ x, energyDensity w (x,t)) - (∫ x, energyDensity w (x,0)) =
      ∫ r in (0 : ℝ)..t, ∫ x, energyRate w (x,r) := by
    rw [← integral_sub (hEi t) (hEi 0)]
    simp_rw [← hFTC, intervalIntegral.integral_of_le ht]
    exact integral_integral_swap hRprod
  have hwork (r : ℝ) (hr : r ∈ Ioc 0 t) :
      (∫ x, energyRate w (x,r)) = -2 * ∫ x, g (x,r) * dir temporal w (x,r) := by
    have hi (v u : P) : Integrable (fun x ↦ dir v w (x,r) * dir v (dir u w) (x,r)) :=
      (((hc v).mul (hc₂ v u)).comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
        ((hs.dir v).compact_slice r).mul_right
    have hi' (i : Fin 3) : Integrable (fun x ↦ dir (spatial i) (dir (spatial i) w) (x,r) * dir temporal w (x,r)) :=
      (((hc₂ _ _).mul (hc _)).comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
        ((hs.dir _).compact_slice r).mul_left
    unfold energyRate
    rw [integral_const_mul, integral_add (hi _ _) (integrable_finsetSum _ fun i _ ↦ hi _ _),
      integral_finsetSum _ (fun i _ ↦ hi _ _)]
    simp_rw [space_parts hw hs r, Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ ↦ hi' i)]
    have hG : (∫ x, g (x,r) * dir temporal w (x,r)) =
        (∫ x, ∑ i, dir (spatial i) (dir (spatial i) w) (x,r) * dir temporal w (x,r)) -
        ∫ x, dir temporal w (x,r) * dir temporal (dir temporal w) (x,r) := by
      rw [← integral_sub (integrable_finsetSum _ fun i _ ↦ hi' i) (hi _ _)]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [← heq (x,r) hr.1.le, waveOp, sub_mul, Finset.sum_mul, mul_comm (dir temporal (dir temporal w) (x,r))]
    rw [hG]
    ring
  rw [hbalance, intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
  exact setIntegral_congr_fun measurableSet_Ioc hwork

/-- An energy estimate using the initial energy and the uniform squared integral of the forcing. -/
private theorem compact_energy_bound {R T A I : ℝ} {w g : P → ℝ} (hw : ContDiff ℝ ∞ w) (hg : Continuous g)
    (hs : ConeSupport R w) (hT : 0 ≤ T)
    (heq : ∀ p : P, 0 ≤ p.2 → waveOp w p = g p)
    (hgB : ∀ t ∈ Icc 0 T, Integrable (fun x ↦ g (x,t)^2) ∧ ∫ x, g (x,t)^2 ≤ A^2)
    (hI : (∫ x, energyDensity w (x,0)) ≤ I) (t : ℝ) (ht : t ∈ Icc 0 T) :
    Integrable (fun x ↦ energyDensity w (x,t)) ∧ ∫ x, energyDensity w (x,t) ≤ 2*I + 4*(1+T)^2*A^2 := by
  let E (r : ℝ) := ∫ x, energyDensity w (x,r)
  have hc : ∀ v, Continuous (dir v w) := fun v ↦ (dir_smooth hw v).continuous
  have hEc : Continuous (energyDensity w) := ((hc _).pow 2).add (continuous_finsetSum _ fun i _ ↦ (hc _).pow 2)
  have hEi (r : ℝ) : Integrable (fun x ↦ energyDensity w (x,r)) :=
    (hEc.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport (energy_compact hs r)
  have hE₀ (s : ℝ) : 0 ≤ E s := integral_nonneg fun x ↦ by unfold energyDensity; positivity
  let S := E '' Icc 0 T
  have hbdd : BddAbove S := by
    let B := closedBall (0 : ℝ³) (R+T)
    let K := B ×ˢ Icc (0 : ℝ) T
    have hB : IsCompact B := isCompact_closedBall _ _
    have hK : IsCompact K := hB.prod isCompact_Icc
    obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hEc.continuousOn
    let : IsFiniteMeasure ((volume : Measure ℝ³).restrict B) :=
      isFiniteMeasure_restrict.mpr hB.measure_lt_top.ne
    refine ⟨M * volume.real B, ?_⟩
    rintro _ ⟨s,hs',rfl⟩
    have hzero (x : ℝ³) (hx : x ∉ B) : energyDensity w (x,s) = 0 := by
      have hp : R+|s| < ‖x‖ := by
        rw [abs_of_nonneg hs'.1]
        rw [show B = closedBall (0 : ℝ³) (R+T) from rfl, mem_closedBall_zero_iff, not_le] at hx
        linarith [hs'.2]
      have hz (v : P) := hs.dir v (x,s) hp
      simp [energyDensity, hz]
    unfold E
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    have he := setIntegral_mono_on (hEi s).integrableOn (integrable_const (μ := volume.restrict B) M)
      (show MeasurableSet B from measurableSet_closedBall)
      (fun x hx ↦ (le_abs_self _).trans (hM (x,s) ⟨hx,hs'⟩))
    exact he.trans_eq (by simp [mul_comm])
  let J := sSup S
  have hJ (r : ℝ) (hr : r ∈ Icc 0 T) : E r ≤ J := le_csSup hbdd ⟨r,hr,rfl⟩
  have hJ₀ : 0 ≤ J := (hE₀ t).trans (hJ t ht)
  let c := 1+T
  have hc₀ : 0 < c := by dsimp [c]; linarith
  have hwork (r : ℝ) (hr : r ∈ Icc 0 T) : -2 * (∫ x, g (x,r) * dir temporal w (x,r)) ≤
      J / (2*c) + 2*c*A^2 := by
    have hwt : Integrable (fun x ↦ dir temporal w (x,r)^2) :=
      (((hc _).comp (continuous_id.prodMk continuous_const)).pow 2).integrable_of_hasCompactSupport
        (ConeSupport.compact_slice (w := fun p ↦ dir temporal w p ^ 2)
          (fun p hp ↦ by change dir temporal w p ^ 2 = 0; rw [hs.dir temporal p hp]; norm_num) r)
    have hwt' : (∫ x, dir temporal w (x,r)^2) ≤ E r :=
      integral_mono hwt (hEi r) fun x ↦ le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hgm : AEStronglyMeasurable (fun x : ℝ³ ↦ g (x,r)) volume :=
      (hg.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    have hwm : AEStronglyMeasurable (fun x : ℝ³ ↦ dir temporal w (x,r)) volume :=
      ((hc temporal).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    have hi := integrable_mul_of_sq hgm hwm (hgB r hr).1 hwt
    have h := integral_mul_le_sqrt hgm hwm (hgB r hr).1 hwt
    have hb : -(∫ x, g (x,r) * dir temporal w (x,r)) ≤ |A| * √J := by
      rw [← integral_neg]
      have hneg := integral_mono hi.neg hi.norm (fun x ↦ by
        change - (g (x,r) * dir temporal w (x,r)) ≤ |g (x,r) * dir temporal w (x,r)|
        exact neg_le_abs _)
      refine hneg.trans (h.trans ?_)
      refine mul_le_mul ?_ (Real.sqrt_le_sqrt (hwt'.trans (hJ r hr))) (Real.sqrt_nonneg _) (abs_nonneg _)
      exact (Real.sqrt_le_sqrt (hgB r hr).2).trans_eq (Real.sqrt_sq_eq_abs _)
    have hsq := sq_nonneg (√J - 2*c*|A|)
    have hY : 2 * (|A| * √J) ≤ J/(2*c) + 2*c*A^2 := by
      have h' : (2 * (|A| * √J) - 2*c*A^2) * (2*c) ≤ J := by
        rw [sub_sq, Real.sq_sqrt hJ₀, mul_pow, sq_abs] at hsq
        nlinarith only [hsq]
      linarith [(le_div_iff₀ (show 0 < 2*c by positivity)).mpr h']
    linarith
  have hbound (r : ℝ) (hr : r ∈ Icc 0 T) :
      E r ≤ I + J/2 + 2*c^2*A^2 := by
    have he := energy_balance hw hs heq hr.1
    change E r - E 0 = _ at he
    have hi : IntervalIntegrable (fun s ↦ -2 * ∫ x, g (x,s) * dir temporal w (x,s)) volume 0 r := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1]
      exact (cone_integrable_prod (hg.mul (hc temporal))
        (w := fun p ↦ g p * dir temporal w p)
        (fun p hp ↦ by dsimp only; rw [hs.dir temporal p hp, mul_zero]) hr.1).integral_prod_right.const_mul _

    have hh := intervalIntegral.integral_mono_on hr.1 hi intervalIntegrable_const
      (fun s hs ↦ hwork s ⟨hs.1,hs.2.trans hr.2⟩)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hh
    have hr' : r ≤ c := by dsimp [c]; linarith [hr.2]
    have hle := mul_le_mul_of_nonneg_right hr'
      (show 0 ≤ J/(2*c)+2*c*A^2 by positivity)
    have hid : c * (J/(2*c)+2*c*A^2) = J/2 + 2*c^2*A^2 := by field_simp
    rw [hid] at hle
    change E 0 ≤ I at hI
    linarith
  have hsup : J ≤ I + J/2 + 2*c^2*A^2 :=
    csSup_le ⟨E t,⟨t,ht,rfl⟩⟩ (by rintro _ ⟨r,hr,rfl⟩; exact hbound r hr)
  exact ⟨hEi t, show E t ≤ _ from by linarith [hJ t ht]⟩

/-- The operator norm bound for the jet of a linear change of variables. -/
theorem norm_comp_jet {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ E]
    [NormedSpace ℝ F] (A : E →L[ℝ] F) {g : F → ℝ} (hg : ContDiff ℝ ∞ g) (k : ℕ) (p : E) :
    ‖iteratedFDeriv ℝ k (g ∘ A) p‖ ≤ ‖iteratedFDeriv ℝ k g (A p)‖ * ‖A‖^k := by
  rw [A.iteratedFDeriv_comp_right hg p (by simp)]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (iteratedFDeriv ℝ k g (A p)).norm_compContinuousLinearMap_le (fun _ ↦ A)

end Wave

end GPFilament

end
