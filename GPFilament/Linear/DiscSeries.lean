/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.DiscMean

/-! # Summing the planar estimates under the radial integral -/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Metric Real Set
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.DiscCoercivity

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem integrate_modes {R : ℝ} (hR : 0 ≤ R) {K : ℝ} (hK : 0 ≤ K)
    {E F : ℤ → ℝ → ℝ} {M N : ℝ → ℝ} (hM : IntervalIntegrable M volume 0 R)
    (he : ∀ r ∈ Ioc 0 R, HasSum (fun n ↦ E n r) (M r))
    (hf : ∀ r ∈ Ioc 0 R, HasSum (fun n ↦ F n r) (N r))
    (hF : ∀ n, ContinuousOn (F n) (Ioc 0 R))
    (hE₀ : ∀ n, ∀ r ∈ Ioc 0 R, 0 ≤ E n r)
    (hC : ∀ n, ∀ r ∈ Ioc 0 R, ‖F n r‖ ≤ K * E n r) :
    (∀ n, IntervalIntegrable (F n) volume 0 R) ∧
      HasSum (fun n ↦ ∫ r in (0 : ℝ)..R, F n r) (∫ r in (0 : ℝ)..R, N r) := by
  have hm (n : ℤ) := (hF n).aestronglyMeasurable measurableSet_Ioc (μ := volume)
  have heM (n : ℤ) (r : ℝ) (hr : r ∈ Ioc 0 R) : E n r ≤ M r := by
    rw [← (he r hr).tsum_eq]
    exact (he r hr).summable.le_tsum n (fun j _ ↦ hE₀ j r hr)
  refine ⟨?_,?_⟩
  · intro n
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
    refine (hM.const_mul K).1.mono' (hm n) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact (hC n r hr).trans (mul_le_mul_of_nonneg_left (heM n r hr) hK)
  · have hh (r : ℝ) (hr : r ∈ Ioc 0 R) := (he r hr).mul_left K
    have hb : IntervalIntegrable (fun r ↦ ∑' n, K * E n r) volume 0 R :=
      (hM.const_mul K).congr fun r hr ↦ (hh r (by rwa [uIoc_of_le hR] at hr)).tsum_eq.symm
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun n r ↦ K * E n r)
      (fun n ↦ by simpa only [uIoc_of_le hR] using hm n) _ _ hb _
    · intro n
      exact .of_forall fun r hr ↦ hC n r (by rwa [uIoc_of_le hR] at hr)
    · exact .of_forall fun r hr ↦ (hh r (by rwa [uIoc_of_le hR] at hr)).summable
    · exact .of_forall fun r hr ↦ hf r (by rwa [uIoc_of_le hR] at hr)

theorem polar_energy_continuous {w : ℝ → ℝ} (hw : IsVortexProfile w) {u : ℝ × ℝ → ℂ}
    (hu : ContDiff ℝ 1 u) : ContinuousOn (fun p ↦ polarEnergy w u p.1 p.2) polarDomain := by
  have hr : Continuous (polarPartial 0 u) := partial_continuous hu 0
  have ht : Continuous (fun p : ℝ × ℝ ↦ angular u p.1 p.2) := (partial_continuous hu 1).add (continuous_const.mul hu.continuous)
  have hwc : ContinuousOn w (Ici 0) := hw.continuousOn
  have huw : ContinuousOn (fun p : ℝ × ℝ ↦ w p.1) polarDomain := hwc.comp continuousOn_fst
    (show MapsTo Prod.fst polarDomain (Ici 0) from fun p hp ↦ (show 0 < p.1 from hp).le)
  have hR : ContinuousOn (fun p : ℝ × ℝ ↦ ‖radial u p.1 p.2‖ ^ 2) polarDomain := (hr.norm.pow 2).continuousOn
  have hT := (ht.norm.pow 2).continuousOn (s := polarDomain)
  have hN := (hu.continuous.norm.pow 2).continuousOn (s := polarDomain)
  have hA := ((Complex.continuous_im.comp hu.continuous).pow 2).continuousOn (s := polarDomain)
  have hden : ContinuousOn (fun p : ℝ × ℝ ↦ 1 + p.1 ^ 2) polarDomain :=
    continuousOn_const.add (continuousOn_fst.pow 2)
  exact (((hR.add (hT.div (continuousOn_fst.pow 2) fun p hp ↦ pow_ne_zero _ (show 0 < p.1 from hp).ne')).add
    (hN.div hden fun _ _ ↦ by positivity)).add
    ((huw.pow 2).mul hA))

theorem mode_energy_continuous {w : ℝ → ℝ} (hw : IsVortexProfile w) {u : ℝ × ℝ → ℂ}
    (hu : ContDiff ℝ 1 u) (n : ℤ) : ContinuousOn (modeEnergy w u n) (Ioi 0) := by
  have hp := (contDiff_radialCoeff hu n).1.continuous
  have hq := (contDiff_radialCoeff hu (-n)).1.continuous
  have hd := (contDiff_radialCoeff hu n).1.continuous_deriv_one
  have hwc := hw.continuousOn.mono Ioi_subset_Ici_self
  unfold modeEnergy modeKinetic modeMass modeAmplitude
  fun_prop (discharger := intro r hr; first | exact pow_ne_zero _ (show 0 < r from hr).ne' | positivity)

theorem mode_form_continuous {w : ℝ → ℝ} (hw : IsVortexProfile w) {u : ℝ × ℝ → ℂ}
    (hu : ContDiff ℝ 1 u) (n : ℤ) : ContinuousOn (modeForm w u n) (Ioi 0) := by
  have hp := (contDiff_radialCoeff hu n).1.continuous
  have hq := (contDiff_radialCoeff hu (-n)).1.continuous
  have hd := (contDiff_radialCoeff hu n).1.continuous_deriv_one
  have hwc := hw.continuousOn.mono Ioi_subset_Ici_self
  unfold modeForm modeKinetic modeMass modeAmplitude
  fun_prop (discharger := intro r hr; first | exact pow_ne_zero _ (show 0 < r from hr).ne' | positivity)

theorem series_form {w : ℝ → ℝ} (hw : IsVortexProfile w) {z : ℝ² → ℂ} (hz : ContDiff ℝ 1 z)
    {R : ℝ} (hR : 0 ≤ R) :
    (∀ n, IntervalIntegrable (modeForm w (slice z) n) volume 0 R) ∧
      HasSum (fun n ↦ ∫ r in (0 : ℝ)..R, modeForm w (slice z) n r)
        (∫ r in (0 : ℝ)..R, r * average (polarForm w (slice z) r)) := by
  have hu := slice_smooth hz
  exact integrate_modes hR (show 0 ≤ 3 + R ^ 2 by positivity) (original_integrable hw hz hR).2
    (fun r _ ↦ hasSum_energy hu r (slice_periodic z r)) (fun r _ ↦ hasSum_form hu r (slice_periodic z r))
    (fun n ↦ (mode_form_continuous hw hu n).mono Ioc_subset_Ioi_self)
    (fun n r hr ↦ mode_energy_nonneg w (slice z) n hr.1.le)
    (fun n r hr ↦ by rw [Real.norm_eq_abs]; exact mode_form_bound hw (slice z) n hr)

theorem removeMean_periodic (z : ℝ² → ℂ) (r : ℝ) : Periodic (fun t ↦ removeMean (slice z) (r,t)) (2 * Real.pi) :=
  fun t ↦ by simp only [removeMean,(slice_periodic z r) t]

theorem removed_average_le {w : ℝ → ℝ} (z : ℝ² → ℂ) (hz : ContDiff ℝ 1 z) {r : ℝ} (hr : 0 ≤ r) :
    r * average (polarEnergy w (removeMean (slice z)) r) ≤ r * average (polarEnergy w (slice z) r) := by
  have hu := slice_smooth hz
  have hZ := hasSum_energy (w := w) hu r (slice_periodic z r)
  have hR := hasSum_energy (w := w) (removeMean_smooth hu) r (removeMean_periodic z r)
  rw [← hZ.tsum_eq,← hR.tsum_eq]
  refine hR.summable.tsum_le_tsum (fun n ↦ ?_) hZ.summable
  rcases eq_or_ne n 0 with rfl | hn
  · exact mean_energy_remove_le hu w hr
  · rw [mode_energy_removeMean hn hu.continuous]

theorem removed_average_integrable {w : ℝ → ℝ} (hw : IsVortexProfile w) {z : ℝ² → ℂ} (hz : ContDiff ℝ 1 z)
    {R : ℝ} (hR : 0 ≤ R) : IntervalIntegrable (fun r ↦ r * average (polarEnergy w (removeMean (slice z)) r)) volume 0 R := by
  let u := removeMean (slice z)
  let F (p : ℝ × ℝ) := p.1 * polarEnergy w u p.1 p.2
  let μ := volume.restrict (Ioc (0 : ℝ) R)
  let ν := volume.restrict (Ioc (-Real.pi) Real.pi)
  have hc : ContinuousOn F polarDomain := continuousOn_fst.mul (polar_energy_continuous hw (removeMean_smooth (slice_smooth hz)))
  have hmeas : AEStronglyMeasurable F (μ.prod ν) := by
    unfold μ ν
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact (hc.mono (show Ioc (0 : ℝ) R ×ˢ Ioc (-Real.pi) Real.pi ⊆ polarDomain from fun p hp ↦ hp.1.1)).aestronglyMeasurable
      (measurableSet_Ioc.prod measurableSet_Ioc)
  have ha := AEStronglyMeasurable.integral_prod_right' hmeas
  have he : (fun r ↦ r * average (polarEnergy w u r)) = fun r ↦ (2 * Real.pi)⁻¹ * ∫ t, F (r,t) ∂ν := by
    ext r
    simp only [ν,← intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le),F,average,smul_eq_mul,intervalIntegral.integral_const_mul]
    ring
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
  have hm : AEStronglyMeasurable (fun r ↦ r * average (polarEnergy w u r)) μ := by
    rw [he]
    exact ha.const_mul _
  refine (original_integrable hw hz hR).2.1.mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have hh := hasSum_energy (w := w) (removeMean_smooth (slice_smooth hz)) r (removeMean_periodic z r)
  have h₀ : 0 ≤ r * average (polarEnergy w u r) := by
    rw [← hh.tsum_eq]
    exact tsum_nonneg fun n ↦ mode_energy_nonneg w u n hr.1.le
  rw [Real.norm_of_nonneg h₀]
  exact removed_average_le z hz hr.1.le

theorem removed_energy_integrable {w : ℝ → ℝ} (hw : IsVortexProfile w) {z : ℝ² → ℂ} (hz : ContDiff ℝ 1 z)
    {R : ℝ} (hR : 0 ≤ R) : IntegrableOn (planarEnergyDensity w (withoutZeroPhase w z)) (ball (0 : ℝ²) R) := by
  let u := removeMean (slice z)
  let F (p : ℝ × ℝ) := p.1 * polarEnergy w u p.1 p.2
  have hc : ContinuousOn F polarDomain := continuousOn_fst.mul (polar_energy_continuous hw (removeMean_smooth (slice_smooth hz)))
  have hF (p : ℝ × ℝ) (hp : p ∈ polarDomain) : 0 ≤ F p := by
    have hr : 0 < p.1 := hp
    dsimp [F,polarEnergy,kinetic]
    positivity
  refine polar_integrable_ball hR hc hF
    (fun r hr t ↦ congrArg (r * ·) (energy_without (t := t) hw hz hr).symm) ?_
  refine ((removed_average_integrable hw hz hR).const_mul (2 * Real.pi)).congr fun r _ ↦ ?_
  simp only [average,smul_eq_mul,F,u,intervalIntegral.integral_const_mul]
  field_simp [Real.pi_pos.ne']

theorem series_energy {w : ℝ → ℝ} (hw : IsVortexProfile w) {z : ℝ² → ℂ} (hz : ContDiff ℝ 1 z)
    {R : ℝ} (hR : 0 ≤ R) :
    (∀ n, IntervalIntegrable (modeEnergy w (removeMean (slice z)) n) volume 0 R) ∧
      HasSum (fun n ↦ ∫ r in (0 : ℝ)..R, modeEnergy w (removeMean (slice z)) n r)
        ((2 * Real.pi)⁻¹ * ∫ y in ball (0 : ℝ²) R, planarEnergyDensity w (withoutZeroPhase w z) y) := by
  let u := removeMean (slice z)
  have hu : ContDiff ℝ 1 u := removeMean_smooth (slice_smooth hz)
  have hsum (r : ℝ) (_ : r ∈ Ioc 0 R) := hasSum_energy (w := w) hu r (removeMean_periodic z r)
  have h := integrate_modes hR zero_le_one (removed_average_integrable hw hz hR) hsum hsum
    (fun n ↦ (mode_energy_continuous hw hu n).mono Ioc_subset_Ioi_self)
    (fun n r hr ↦ mode_energy_nonneg w u n hr.1.le)
    (fun n r hr ↦ by rw [Real.norm_of_nonneg (mode_energy_nonneg w u n hr.1.le),one_mul])
  have he : (2 * Real.pi)⁻¹ * (∫ y in ball (0 : ℝ²) R, planarEnergyDensity w (withoutZeroPhase w z) y) =
      ∫ r in (0 : ℝ)..R, r * average (polarEnergy w u r) := by
    rw [integral_ball_average hR (removed_energy_integrable hw hz hR),← mul_assoc,inv_mul_cancel₀ period_pos.ne',one_mul]
    apply intervalIntegral.integral_congr_Ioo_of_le hR
    intro r hr
    change r * average (fun t ↦ planarEnergyDensity w (withoutZeroPhase w z) (EuclideanSpace.polar r t)) =
      r * average (polarEnergy w u r)
    congr 1
    unfold average
    congr 1
    exact intervalIntegral.integral_congr fun t _ ↦ energy_without hw hz (t := t) hr.1
  exact ⟨h.1,he.symm ▸ h.2⟩

end GPFilament.DiscCoercivity
