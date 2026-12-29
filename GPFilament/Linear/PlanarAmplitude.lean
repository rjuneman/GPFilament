/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.PlanarWeighted
public import Mathlib.Analysis.Calculus.DSlope

/-! # The amplitude component in angular mode zero -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff Topology

namespace GPFilament

open PlanarCoercivity

set_option maxHeartbeats 900000 in
/-- L1, the amplitude in mode zero: the field `a(r) i · i e^{iθ}` with `a = w g`, so `g = a / w`. -/
theorem amplitude_coercivity {w : ℝ → ℝ} (hw : IsVortexProfile w) : ∃ C : ℝ, ∀ R ≥ 3, ∀ {a : ℝ → ℝ}, ContDiff ℝ 1 a → a 0 = 0 →
    ∫ r in (0 : ℝ)..R, (deriv a r ^ 2 + a r ^ 2 / r ^ 2 + a r ^ 2 / w r ^ 2) * r ≤
      C * ∫ r in (0 : ℝ)..R, ((deriv a r - logDeriv w r * a r) ^ 2 + 2 * w r ^ 2 * a r ^ 2) * r := by
  obtain ⟨c,M,hc,hbounds⟩ := hw.toGL.exists_bound_min
  let N := max M 1
  have hN : 0 < N := zero_lt_one.trans_le (le_max_right _ _)
  let H := 8 / c ^ 2 + 4 / c ^ 4
  let J := 3 * N ^ 2 + 1
  let C := 2 + J * (2 * H + 1 / (2 * c ^ 4))
  refine ⟨C,?_⟩
  intro R hR a ha ha₀
  have hR₀ : 0 ≤ R := by linarith
  have hR₂ : 2 ≤ R := by linarith
  have hR₁ : 1 ≤ R := by linarith
  obtain ⟨u,v,hu,hv,huv⟩ := QuadraticGround.exists_extensions hw
  let g (r : ℝ) := dslope a 0 r / u r
  let F (r : ℝ) := deriv a r - v r * g r
  let V (r : ℝ) := (F r ^ 2 + 2 * w r ^ 2 * a r ^ 2) * r
  have hu₀ (r : ℝ) (hr : 0 ≤ r) := (huv r hr).2.2.1
  have huc : ContinuousOn u (Ici 0) := fun r hr ↦ (huv r hr).1.continuousAt.continuousWithinAt
  have hvc : ContinuousOn v (Ici 0) := fun r hr ↦ (huv r hr).2.1.continuousAt.continuousWithinAt
  have hs : Continuous (dslope a 0) := continuousOn_univ.1
    ((continuousOn_dslope (by simp : (univ : Set ℝ) ∈ 𝓝 (0 : ℝ))).2
      ⟨ha.continuous.continuousOn,ha.differentiable (by simp) 0⟩)
  have hgc : ContinuousOn g (Ici 0) := hs.continuousOn.div huc (fun r hr ↦ (hu₀ r hr).ne')
  have hFc : ContinuousOn F (Ici 0) := ha.continuous_deriv_one.continuousOn.sub (hvc.mul hgc)
  have hVc : ContinuousOn V (Ici 0) := by
    have hwc := hw.continuousOn
    have hac := ha.continuous.continuousOn (s := Ici 0)
    dsimp [V]
    fun_prop
  have hVI : IntervalIntegrable V volume 0 R := (hVc.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hR₀
  have hg (r : ℝ) (hr : 0 < r) : g r = a r / w r := by
    simp only [g,dslope_of_ne _ hr.ne',slope_def_field,sub_zero,ha₀,hu hr,QuadraticGround.radial]
    field_simp [hr.ne',(hw.pos hr).ne']
  have hag (r : ℝ) (hr : 0 < r) : a r = w r * g r := by
    rw [hg r hr]
    field_simp [(hw.pos hr).ne']
  have hF (r : ℝ) (hr : 0 < r) : F r = deriv a r - logDeriv w r * a r := by
    change deriv a r - v r * g r = _
    rw [hv hr,hg r hr,logDeriv_apply]
    ring
  have hgd (r : ℝ) (hr : 0 < r) : HasDerivAt g (F r / w r) r := by
    have hw' := (hw.toGL.hasDerivAt hr)
    refine (((ha.differentiable (by simp) r).hasDerivAt.div hw' (hw.pos hr).ne').congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [hF r hr,logDeriv_apply]
      field_simp [(hw.pos hr).ne']
    · filter_upwards [Ioi_mem_nhds hr] with t ht using hg t ht
  have huN (r : ℝ) (hr : 0 < r) : u r ≤ N := by
    have h := (hbounds r hr).2
    rw [hu hr,QuadraticGround.radial,div_le_iff₀ hr]
    have hM : 0 ≤ M := nonneg_of_mul_nonneg_left ((hw.pos hr).le.trans h) (lt_min hr zero_lt_one)
    exact (h.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hM)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le)
  have hvN (r : ℝ) (hr : 0 < r) : 0 ≤ v r ∧ v r ≤ N := by
    rw [hv hr]
    refine ⟨(hw.toGL.deriv_pos hr).le,?_⟩
    exact ((lt_div_iff₀ hr).2 (by simpa only [mul_comm] using hw.toGL.mul_deriv_lt hr)).le.trans
      (by rw [← QuadraticGround.radial,← hu hr]; exact huN r hr)
  have hVnonneg (r : ℝ) (hr : 0 ≤ r) : 0 ≤ V r := by unfold V; positivity
  let q (r : ℝ) := (1 - r ^ 2 / 4) * g r
  let dq (r : ℝ) := (1 - r ^ 2 / 4) * (F r / w r) - r / 2 * g r
  let e (r : ℝ) := ((1 - r ^ 2 / 4) * (F r / u r) - r ^ 2 / 2 * g r) ^ 2 * r
  have hq : ContinuousOn q (Icc 0 2) := by
    have hg' := hgc.mono (Icc_subset_Ici_self : Icc (0 : ℝ) 2 ⊆ Ici 0)
    dsimp [q]
    fun_prop
  have hdq (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 2) : HasDerivAt q (dq r) r := by
    have hp := (hasDerivAt_const r (1 : ℝ)).sub (((hasDerivAt_id' r).pow 2).div_const 4)
    exact (hp.fun_mul (hgd r hr.1)).congr_deriv (by dsimp [dq]; ring)
  have hec : ContinuousOn e (Ici 0) := by
    have hFu : ContinuousOn (fun r ↦ F r / u r) (Ici 0) := hFc.div huc fun r hr ↦ (hu₀ r hr).ne'
    dsimp only [e]
    fun_prop
  have heI : IntervalIntegrable e volume 0 2 := (hec.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (by norm_num)
  have hEq (r : ℝ) (hr : 0 < r) : e r = r ^ 3 * dq r ^ 2 := by
    simp only [e,dq,hu hr,QuadraticGround.radial]
    field_simp [hr.ne',(hw.pos hr).ne']
  have hdqI := heI.congr fun r hr ↦ hEq r (by rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hr; exact hr.1)
  have hhardy := weighted_hardy (by norm_num : (0 : ℝ) ≤ 2) hq (by norm_num [q]) hdq hdqI
  have h2V : IntervalIntegrable V volume 0 2 := hVI.mono_set (by rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2),uIcc_of_le hR₀]; exact Icc_subset_Icc_right hR₂)
  have heV : (∫ r in (0 : ℝ)..2, e r) ≤ H * ∫ r in (0 : ℝ)..2, V r := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) heI (h2V.const_mul H) fun r hr ↦ ?_
    have hr₀ : 0 < r := hr.1
    have hr₂ : r ≤ 2 := hr.2.le
    have hur : c / 2 ≤ u r := by
      rw [hu hr₀,QuadraticGround.radial,le_div_iff₀ hr₀]
      refine le_trans ?_ (hbounds r hr₀).1
      rw [show c / 2 * r = c * (r / 2) by ring]
      exact mul_le_mul_of_nonneg_left (le_min (by linarith) (by linarith)) hc.le
    have hun : 0 < u r := hu₀ r hr₀.le
    have h1 : |(1 - r ^ 2 / 4) * (F r / u r)| ≤ 2 / c * |F r| := by
      rw [abs_mul,abs_div,abs_of_pos hun,abs_of_nonneg (by nlinarith [sq_nonneg r] : 0 ≤ 1 - r ^ 2 / 4)]
      calc
        _ ≤ |F r| / u r := mul_le_of_le_one_left (by positivity) (by nlinarith [sq_nonneg r])
        _ ≤ |F r| / (c / 2) := div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hur
        _ = _ := by ring
    have hs₁ := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs,mul_pow (2 / c) |F r|,sq_abs] at hs₁
    have hwr₂ : c / 2 * r ≤ w r := by rwa [hu hr₀,QuadraticGround.radial,le_div_iff₀ hr₀] at hur
    have hrq : r / 2 ≤ w r / c := (le_div_iff₀ hc).2 (by linarith)
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ r / 2) hrq 4
    have h2 : (r ^ 2 / 2 * g r) ^ 2 ≤ 4 / c ^ 4 * (w r ^ 2 * a r ^ 2) := by
      rw [hag r hr₀]
      have hh := mul_le_mul_of_nonneg_right hp (sq_nonneg (g r))
      ring_nf at hh ⊢
      linarith
    have hS : ((1 - r ^ 2 / 4) * (F r / u r) - r ^ 2 / 2 * g r) ^ 2 ≤ H * (F r ^ 2 + 2 * w r ^ 2 * a r ^ 2) := by
      let X := (1 - r ^ 2 / 4) * (F r / u r)
      let Y := r ^ 2 / 2 * g r
      change (X - Y) ^ 2 ≤ _
      change X ^ 2 ≤ _ at hs₁
      change Y ^ 2 ≤ _ at h2
      calc
        _ ≤ 2 * X ^ 2 + 2 * Y ^ 2 := by nlinarith only [sq_nonneg (X + Y)]
        _ ≤ 2 * ((2 / c) ^ 2 * F r ^ 2) + 2 * (4 / c ^ 4 * (w r ^ 2 * a r ^ 2)) := by gcongr
        _ = 8 / c ^ 2 * F r ^ 2 + 4 / c ^ 4 * (2 * w r ^ 2 * a r ^ 2) := by ring
        _ ≤ _ := by
          unfold H
          nlinarith only [show 0 ≤ 4 / c ^ 4 * F r ^ 2 by positivity,
            show 0 ≤ 8 / c ^ 2 * (2 * w r ^ 2 * a r ^ 2) by positivity]
    change e r ≤ H * V r
    dsimp [e,V]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hS hr₀.le
  have hgI : IntervalIntegrable (fun r ↦ g r ^ 2 * r) volume 0 R :=
    (((hgc.mono Icc_subset_Ici_self).pow 2).mul continuousOn_id).intervalIntegrable_of_Icc hR₀
  have hqI : IntervalIntegrable (fun r ↦ q r ^ 2 * r) volume 0 2 :=
    ((hq.pow 2).mul continuousOn_id).intervalIntegrable_of_Icc (by norm_num)
  have hgNear : (∫ r in (0 : ℝ)..1, g r ^ 2 * r) ≤ 2 * H * ∫ r in (0 : ℝ)..R, V r := by
    have hsub : uIcc (0 : ℝ) 1 ⊆ uIcc 0 R := by rw [uIcc_of_le zero_le_one,uIcc_of_le hR₀]; exact Icc_subset_Icc_right hR₁
    have hsub' : uIcc (0 : ℝ) 1 ⊆ uIcc 0 2 := by rw [uIcc_of_le zero_le_one,uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)]; exact Icc_subset_Icc_right (by norm_num)
    have h1 : (∫ r in (0 : ℝ)..1, g r ^ 2 * r) ≤ 2 * (∫ r in (0 : ℝ)..1, q r ^ 2 * r) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on zero_le_one (hgI.mono_set hsub) ((hqI.mono_set hsub').const_mul _) fun r hr ↦ ?_
      have hr₂ : r ^ 2 ≤ 1 := by nlinarith [hr.1,hr.2,mul_nonneg hr.1 (sub_nonneg.mpr hr.2)]
      have ha' : 3 / 4 ≤ 1 - r ^ 2 / 4 := by linarith
      have hm := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 4) ha' 2
      have hp := mul_le_mul_of_nonneg_right hm (mul_nonneg (sq_nonneg (g r)) hr.1)
      dsimp [q]
      nlinarith [mul_nonneg (sq_nonneg (g r)) hr.1]
    have h2 := intervalIntegral.integral_mono_interval le_rfl zero_le_one (by norm_num : (1 : ℝ) ≤ 2)
      ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr ↦ mul_nonneg (sq_nonneg (q r)) hr.1.le)) hqI
    have h3 := intervalIntegral.integral_mono_interval le_rfl (by norm_num : (0 : ℝ) ≤ 2) hR₂
      ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr ↦ hVnonneg r hr.1.le)) hVI
    have he := intervalIntegral.integral_congr_Ioo_of_le (μ := volume) (by norm_num : (0 : ℝ) ≤ 2) fun r hr ↦ (hEq r hr.1).symm
    rw [he] at hhardy
    nlinarith [mul_le_mul_of_nonneg_left h3 (show 0 ≤ H by dsimp [H]; positivity)]
  have hgFar : (∫ r in (1 : ℝ)..R, g r ^ 2 * r) ≤ (1 / (2 * c ^ 4)) * (∫ r in (0 : ℝ)..R, V r) := by
    have hsub : uIcc 1 R ⊆ uIcc 0 R := by rw [uIcc_of_le hR₁,uIcc_of_le hR₀]; exact Icc_subset_Icc_left zero_le_one
    rw [← intervalIntegral.integral_const_mul]
    have hV' := hVI.const_mul (1 / (2 * c ^ 4))
    refine (intervalIntegral.integral_mono_on hR₁ (hgI.mono_set hsub) (hV'.mono_set hsub) fun r hr ↦ ?_).trans
      (intervalIntegral.integral_mono_interval zero_le_one hR₁ le_rfl
        ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr ↦ mul_nonneg (by positivity) (hVnonneg r hr.1.le))) hV')
    have hr₀ : 0 < r := zero_lt_one.trans_le hr.1
    have hwc := (hbounds r hr₀).1
    rw [min_eq_right hr.1,mul_one] at hwc
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le hwc 4) (mul_nonneg (sq_nonneg (g r)) hr₀.le)
    change g r ^ 2 * r ≤ (1 / (2 * c ^ 4)) * V r
    rw [one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
    simp only [V,hag r hr₀,mul_pow]
    nlinarith [show 0 ≤ F r ^ 2 * r by positivity]
  have hgsum : (∫ r in (0 : ℝ)..R, g r ^ 2 * r) ≤ (2 * H + 1 / (2 * c ^ 4)) * ∫ r in (0 : ℝ)..R, V r := by
    have hsub : uIcc (0 : ℝ) 1 ⊆ uIcc 0 R := by rw [uIcc_of_le zero_le_one,uIcc_of_le hR₀]; exact Icc_subset_Icc_right hR₁
    have hsub' : uIcc 1 R ⊆ uIcc 0 R := by rw [uIcc_of_le hR₁,uIcc_of_le hR₀]; exact Icc_subset_Icc_left zero_le_one
    rw [← intervalIntegral.integral_add_adjacent_intervals (hgI.mono_set hsub) (hgI.mono_set hsub')]
    linarith [add_le_add hgNear hgFar]
  let E (r : ℝ) := (deriv a r ^ 2 + (u r * g r) ^ 2 + g r ^ 2) * r
  have hEc : ContinuousOn E (Ici 0) := by dsimp [E]; fun_prop
  have hE := (hEc.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (μ := volume) hR₀
  have hEbound : (∫ r in (0 : ℝ)..R, E r) ≤ 2 * (∫ r in (0 : ℝ)..R, V r) + J * (∫ r in (0 : ℝ)..R, g r ^ 2 * r) := by
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul (r := J),
      ← intervalIntegral.integral_add (hVI.const_mul _) (hgI.const_mul _)]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hR₀ hE ((hVI.const_mul _).add (hgI.const_mul _)) fun r hr ↦ ?_
    have hr₀ : 0 < r := hr.1
    have hvN' := hvN r hr₀
    have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hvN'.1 hvN'.2 2) (sq_nonneg (g r))
    have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hu₀ r hr₀.le).le (huN r hr₀) 2) (sq_nonneg (g r))
    have hs : deriv a r ^ 2 + (u r * g r) ^ 2 + g r ^ 2 ≤
        2 * (F r ^ 2 + 2 * w r ^ 2 * a r ^ 2) + J * g r ^ 2 := by
      dsimp [F,J]
      ring_nf at h1 h2 ⊢
      nlinarith [sq_nonneg (deriv a r - 2 * v r * g r),mul_nonneg (sq_nonneg (w r)) (sq_nonneg (a r))]
    simpa only [E,V,Pi.add_apply,← mul_assoc,← add_mul] using mul_le_mul_of_nonneg_right hs hr₀.le
  have hEqL : (∫ r in (0 : ℝ)..R, (deriv a r ^ 2 + a r ^ 2 / r ^ 2 + a r ^ 2 / w r ^ 2) * r) =
      ∫ r in (0 : ℝ)..R, E r := by
    refine intervalIntegral.integral_congr_Ioo_of_le hR₀ fun r hr ↦ ?_
    simp only [E,hg r hr.1,hu hr.1,QuadraticGround.radial]
    field_simp [hr.1.ne',(hw.pos hr.1).ne']
  have hEqR : (∫ r in (0 : ℝ)..R, ((deriv a r - logDeriv w r * a r) ^ 2 + 2 * w r ^ 2 * a r ^ 2) * r) =
      ∫ r in (0 : ℝ)..R, V r := by
    refine intervalIntegral.integral_congr_Ioo_of_le hR₀ fun r hr ↦ ?_
    change _ = (F r ^ 2 + 2 * w r ^ 2 * a r ^ 2) * r
    rw [hF r hr.1]
  rw [hEqL,hEqR]
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  nlinarith [mul_le_mul_of_nonneg_left hgsum hJ]

end GPFilament
