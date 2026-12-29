/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.RelativePhaseNormal
public import GPFilament.Inner.RelativePhaseIntegral
import GLSolvability.Preliminaries.Analysis.InnerProductSpace.LaplacianPolar

/-! # The common axis limit of the corrected phase -/

@[expose] public noncomputable section

open MeasureTheory Set Function Filter
open scoped ContDiff InnerProductSpace Real Topology Interval

namespace GPFilament.RelativePhase

open EuclideanSpace
open scoped Matrix

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

private theorem radialIntegrand_continuous {g : ℝ² → ℝ²} {ρ C : ℝ}
    (hg : ContinuousOn g (puncturedDisc ρ)) (_hC : 0 ≤ C)
    (hbound : ∀ z ∈ puncturedDisc ρ, ‖g z‖ ≤ C*‖z‖*logWeight ‖z‖)
    {z : ℝ²} (hz : 0 < ‖z‖) {b : ℝ} (hb : b*‖z‖ < ρ) :
    ContinuousOn (fun t : ℝ ↦ if t = 0 then 0 else ⟪g (t • z),z⟫_ℝ) (Icc 0 b) := by
  let f (t : ℝ) : ℝ := if t = 0 then 0 else ⟪g (t • z),z⟫_ℝ
  have hmap (t : ℝ) (ht : t ∈ Icc 0 b) (ht₀ : 0 < t) : t • z ∈ puncturedDisc ρ := by
    change 0 < ‖t • z‖ ∧ ‖t • z‖ < ρ
    rw [norm_smul,Real.norm_of_nonneg ht₀.le]
    exact ⟨mul_pos ht₀ hz,(mul_le_mul_of_nonneg_right ht.2 hz.le).trans_lt hb⟩
  have h (t : ℝ) (ht : t ∈ Icc 0 b) :
      ‖f t‖ ≤ (C*‖z‖)*((t*‖z‖)*logWeight (t*‖z‖)) := by
    by_cases h0 : t = 0
    · simp [f,h0]
    · have hp := lt_of_le_of_ne ht.1 (Ne.symm h0)
      change ‖if t = 0 then 0 else ⟪g (t • z),z⟫_ℝ‖ ≤ _
      rw [ite_eq_right h0]
      refine (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right (hbound _ (hmap t ht hp)) (norm_nonneg _)).trans_eq ?_)
      rw [norm_smul,Real.norm_of_nonneg hp.le]
      ring
  intro t ht
  by_cases h0 : t = 0
  · subst t
    change Tendsto f (𝓝[Icc 0 b] 0) (𝓝 (f 0))
    rw [show f 0 = 0 by simp [f],tendsto_zero_iff_norm_tendsto_zero]
    have H := (radial_weight_limit ‖z‖).const_mul (C*‖z‖)
    refine squeeze_zero' (g := fun x ↦ C * ‖z‖ * (x * ‖z‖ * logWeight (x * ‖z‖)))
      (.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with q hq using h q hq
    · simpa only [mul_zero] using H.mono_left nhdsWithin_le_nhds
  · have hp := lt_of_le_of_ne ht.1 (Ne.symm h0)
    let V := Icc (0:ℝ) b ∩ Ioi 0
    have hc : ContinuousOn (fun u : ℝ ↦ ⟪g (u • z),z⟫_ℝ) V :=
      (hg.comp (continuous_id.smul continuous_const).continuousOn
        (fun u (hu : u ∈ V) ↦ hmap u hu.1 hu.2)).inner continuousOn_const
    have H : ContinuousOn f V := hc.congr (fun y (hy : y ∈ V) ↦
      (show f y = _ from ite_eq_right (show 0 < y from hy.2).ne'))
    exact (H t ⟨ht,hp⟩).congr_set
      (mem_nhdsWithin_iff_eventuallyEqSet.mp (nhdsWithin_le_nhds (Ioi_mem_nhds hp))).symm

/-- Each ray has an axis limit after removing the winding and phase jet. -/
theorem ray_limit {U : ℝ² → ℂ} {g : ℝ² → ℝ²} {ρ C : ℝ} (hC : 0 ≤ C)
    (hg : ContinuousOn g (puncturedDisc ρ))
    (hbound : ∀ z ∈ puncturedDisc ρ, ‖g z‖ ≤ C*‖z‖*logWeight ‖z‖)
    (hgrad : ∀ z ∈ puncturedDisc ρ, ∃ D : ℝ² →L[ℝ] ℂ, HasFDerivAt U D z ∧
      ∀ w, D w = Complex.I * (⟪g z,w⟫_ℝ : ℂ) * U z)
    {z : ℝ²} (hz : z ∈ puncturedDisc ρ) :
    Tendsto (fun t : ℝ ↦ U (t • z)) (𝓝[>] 0)
      (𝓝 (U z * unitExp (-radialRemainder (fun p : ℝ × ℝ² ↦ g p.2) (0:ℝ) z))) := by
  let r := ‖z‖
  let b := (1+ρ/r)/2
  have hbr : 1 < b := by
    unfold b
    have hh : 1 < ρ/r := (lt_div_iff₀ hz.1).mpr (by rw [one_mul]; exact hz.2)
    linarith
  have hb : b * ‖z‖ < ρ := by
    unfold b r
    rw [div_mul_eq_mul_div,add_mul,one_mul,div_mul_cancel₀ _ hz.1.ne']
    linarith [hz.2]
  let f (t : ℝ) := radialIntegrand (fun p : ℝ × ℝ² ↦ g p.2) 0 z t
  let a (t : ℝ) := ∫ s in (0:ℝ)..t, f s
  have hf : ContinuousOn f (Icc 0 b) :=
    radialIntegrand_continuous hg hC hbound hz.1 hb
  have ha (t : ℝ) (ht : t ∈ Ioo (0:ℝ) b) : HasDerivAt a (f t) t := by
    have hs : IntervalIntegrable f volume 0 t :=
      (hf.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le
    have hfc := (hf t ⟨ht.1.le,ht.2.le⟩).continuousAt
      (mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self)
    exact intervalIntegral.integral_hasDerivAt_right hs
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hf.mono Ioo_subset_Icc_self) t ht) hfc
  let V (t : ℝ) := U (t • z) * unitExp (-a t)
  have hd (t : ℝ) (ht : t ∈ Ioo (0:ℝ) b) : HasDerivAt V 0 t := by
    have htz : t • z ∈ puncturedDisc ρ := by
      change 0 < ‖t • z‖ ∧ ‖t • z‖ < ρ
      rw [norm_smul,Real.norm_of_nonneg ht.1.le]
      exact ⟨mul_pos ht.1 hz.1,(mul_le_mul_of_nonneg_right ht.2.le hz.1.le).trans_lt hb⟩
    obtain ⟨D,H,hD⟩ := hgrad _ htz
    have hU := H.comp_hasDerivAt t (by simpa only [id_eq,one_smul] using (hasDerivAt_id t).smul_const z)
    have hE := (unitExp_deriv (S := univ) (ha t ht).neg.hasDerivWithinAt).hasDerivAt univ_mem
    have hh := hU.mul hE
    apply hh.congr_deriv
    rw [hD]
    change Complex.I * (⟪g (t • z),z⟫_ℝ : ℂ) * U (t • z) * unitExp (-a t) +
      U (t • z) * (Complex.I * ((-f t : ℝ) : ℂ) * unitExp (-a t)) = 0
    rw [show f t = ⟪g (t • z),z⟫_ℝ from ite_eq_right ht.1.ne',Complex.ofReal_neg]
    ring
  have he (t : ℝ) (ht : t ∈ Ioo (0:ℝ) b) : V t = V 1 := by
    exact (convex_Ioo 0 b).is_const_of_fderivWithin_eq_zero
      (fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [(hd s hs).hasDerivWithinAt.hasFDerivWithinAt.fderivWithin
          ((uniqueDiffOn_Ioo 0 b) s hs)]
        exact ContinuousLinearMap.toSpanSingleton_zero ℝ) ht ⟨one_pos,hbr⟩
  have hac : ContinuousWithinAt a (Icc 0 b) 0 := by
    have hb' : 0 ≤ b := (zero_lt_one.trans hbr).le
    apply intervalIntegral.continuousWithinAt_primitive (a := 0) (measure_singleton 0)
    simpa only [min_self,max_eq_right hb'] using hf.intervalIntegrable_of_Icc hb'
  have htend : Tendsto a (𝓝[>] 0) (𝓝 0) := by
    have H : Icc (0:ℝ) b ∈ 𝓝[>] 0 := by
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (lt_trans zero_lt_one hbr))] with t ht ht'
      exact ⟨le_of_lt ht,ht'.le⟩
    have HH : 𝓝[>] (0:ℝ) ≤ 𝓝[Icc 0 b] 0 := le_inf nhdsWithin_le_nhds (le_principal_iff.mpr H)
    simpa only [ContinuousWithinAt,a,intervalIntegral.integral_same] using hac.mono_left HH
  have heq : (fun t : ℝ ↦ U (t • z)) =ᶠ[𝓝[>] 0] fun t ↦ V 1 * unitExp (a t) := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (lt_trans zero_lt_one hbr))] with t ht ht'
    have H := he t ⟨ht,ht'⟩
    rw [← H]
    change _ = U (t • z) * unitExp (-a t) * unitExp (a t)
    rw [unitExp_neg,mul_assoc,inv_mul_cancel₀ (norm_ne_zero_iff.mp
      (by rw [unitExp_norm]; norm_num)),mul_one]
  have hE : Continuous unitExp := by unfold unitExp; fun_prop
  have h := (hE.continuousAt.tendsto.comp htend).const_mul (V 1)
  have he1 : V 1 = U z * unitExp (-radialRemainder (fun p : ℝ × ℝ² ↦ g p.2) 0 z) := by
    simp only [V,one_smul,a,radialRemainder,f]
  simpa only [Function.comp_def,he1,unitExp,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one] using
    h.congr' heq.symm

/-- The angular variation at a small radius tends to zero with the radius. -/
theorem angular_difference {U : ℝ² → ℂ} {g : ℝ² → ℝ²} {ρ C : ℝ}
    (hbound : ∀ z ∈ puncturedDisc ρ, ‖g z‖ ≤ C*‖z‖*logWeight ‖z‖)
    (hunit : ∀ z ∈ puncturedDisc ρ, ‖U z‖ = 1)
    (hgrad : ∀ z ∈ puncturedDisc ρ, ∃ D : ℝ² →L[ℝ] ℂ, HasFDerivAt U D z ∧
      ∀ w, D w = Complex.I * (⟪g z,w⟫_ℝ : ℂ) * U z)
    {r : ℝ} (hr : 0 < r) (hrρ : r < ρ) (θ φ : ℝ) :
    ‖U (polar r θ) - U (polar r φ)‖ ≤ C*r^2*logWeight r * |θ-φ| := by
  let f (t : ℝ) := U (polar r t)
  have hdata (t : ℝ) : DifferentiableAt ℝ f t ∧ ‖deriv f t‖ ≤ C*r^2*logWeight r := by
    have hn := EuclideanSpace.norm_polar_of_pos hr t
    have hp : polar r t ∈ puncturedDisc ρ := by exact ⟨hn.symm ▸ hr,hn.symm ▸ hrρ⟩
    obtain ⟨D,H,hD⟩ := hgrad _ hp
    have H' := hasDerivAt_comp_polar_angular (θ := t) H.differentiableAt
    rw [H.fderiv] at H'
    refine ⟨H'.differentiableAt,?_⟩
    rw [H'.deriv,hD,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,hunit _ hp,mul_one]
    have hPN : ‖!₂[-(r * Real.sin t), r * Real.cos t]‖ = r := by
      rw [← sq_eq_sq₀ (norm_nonneg _) hr.le,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero,Matrix.cons_val_one,neg_sq]
      calc
        _ = r^2*(Real.sin t^2+Real.cos t^2) := by ring
        _ = _ := by rw [Real.sin_sq_add_cos_sq,mul_one]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hPN]
    exact (mul_le_mul_of_nonneg_right (by simpa only [hn] using hbound _ hp) hr.le).trans_eq (by ring)
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t (_ : t ∈ univ) ↦ (hdata t).1) (fun t _ ↦ (hdata t).2) convex_univ
    (mem_univ φ) (mem_univ θ)

/-- Transverse rays give the same axis value. -/
theorem ray_limit_eq {U : ℝ² → ℂ} {g : ℝ² → ℝ²} {ρ C : ℝ} (hC : 0 ≤ C)
    (hg : ContinuousOn g (puncturedDisc ρ))
    (hbound : ∀ z ∈ puncturedDisc ρ, ‖g z‖ ≤ C*‖z‖*logWeight ‖z‖)
    (hunit : ∀ z ∈ puncturedDisc ρ, ‖U z‖ = 1)
    (hgrad : ∀ z ∈ puncturedDisc ρ, ∃ D : ℝ² →L[ℝ] ℂ, HasFDerivAt U D z ∧
      ∀ w, D w = Complex.I * (⟪g z,w⟫_ℝ : ℂ) * U z)
    {z y : ℝ²} (hz : z ∈ puncturedDisc ρ) (hy : y ∈ puncturedDisc ρ) :
    U z * unitExp (-radialRemainder (fun p : ℝ × ℝ² ↦ g p.2) (0:ℝ) z) =
      U y * unitExp (-radialRemainder (fun p : ℝ × ℝ² ↦ g p.2) (0:ℝ) y) := by
  let R (w : ℝ²) := U w * unitExp (-radialRemainder (fun p : ℝ × ℝ² ↦ g p.2) (0:ℝ) w)
  have hpolar {w : ℝ²} (hw : w ∈ puncturedDisc ρ) {θ : ℝ} (he : polar ‖w‖ θ = w) :
      Tendsto (fun r : ℝ ↦ U (polar r θ)) (𝓝[>] 0) (𝓝 (R w)) := by
    have H : Tendsto (fun r : ℝ ↦ r / ‖w‖) (𝓝[>] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · simpa only [id_eq,zero_div] using
          (continuous_id.div_const ‖w‖).continuousAt.tendsto.mono_left
            (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact div_pos hr hw.1
    refine ((ray_limit hC hg hbound hgrad hw).comp H).congr fun r ↦ congrArg U ?_
    change (r / ‖w‖) • w = polar r θ
    let Rw := ‖w‖
    change (r / Rw) • w = polar r θ
    have hRw : Rw ≠ 0 := hw.1.ne'
    change polar Rw θ = w at he
    rw [← he]
    ext i
    fin_cases i
    · change (r / Rw) * (Rw * Real.cos θ) = r * Real.cos θ
      field_simp
    · change (r / Rw) * (Rw * Real.sin θ) = r * Real.sin θ
      field_simp
  obtain ⟨θ,hθ⟩ := exists_polar z
  obtain ⟨φ,hφ⟩ := exists_polar y
  have H := ((hpolar hz hθ).sub (hpolar hy hφ)).norm
  have h₀ : Tendsto (fun r : ℝ ↦ ‖U (polar r θ) - U (polar r φ)‖) (𝓝[>] 0) (𝓝 0) := by
    have hb : Tendsto (fun r : ℝ ↦ C * r^2 * logWeight r * |θ-φ|) (𝓝[>] 0) (𝓝 0) := by
      have hh := (continuous_id.continuousAt (x := (0:ℝ))).tendsto.mul
        (by simpa only [mul_one] using radial_weight_limit 1)
      have hh' := (hh.const_mul C).mul_const |θ-φ|
      have he : (fun r : ℝ ↦ C * (id r * (r * logWeight r)) * |θ-φ|) =
          fun r ↦ C * r^2 * logWeight r * |θ-φ| := by
        funext r
        simp only [id_eq]
        ring
      rw [he] at hh'
      simpa only [id_eq,mul_zero,zero_mul] using hh'.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hb
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (hz.1.trans hz.2))] with r hr hrρ
    exact angular_difference hbound hunit hgrad hr hrρ θ φ
  exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique H h₀))

end GPFilament.RelativePhase

end
