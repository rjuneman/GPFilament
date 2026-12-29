/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.ProjectionIdentity

@[expose] public noncomputable section

open Set Filter MeasureTheory Function
open scoped Real Matrix Interval InnerProductSpace ContDiff ENNReal

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 800000 in
theorem projection_source_integrable {w : ℝ → ℝ} (hw : IsVortexProfile w)
    {L lam ε R : ℝ} (hL : 0 < L) (hε : 0 < ε) (hR : 0 < R)
    {c e₁ e₂ : ℝ → ℝ³} (hf : IsFramedCurve lam c e₁ e₂)
    (X : ℝ → ℝ³) (s : ℝ)
    (T : ℝ² → ℝ²)
    (hT : ∀ y, T y = normalComponents e₁ e₂ s
      (loopBiotSavart L c (tubePoint c e₁ e₂ s (ε • y)) -
        biotSavartMain L lam c e₁ e₂ s (ε • y)))
    (hTc : ContinuousOn T (Metric.ball 0 R \ {0})) {B : ℝ} (_hB : 0 ≤ B)
    (hTb : ∀ y ∈ Metric.ball 0 R \ {0}, ‖T y‖ ≤ B * (‖y‖ * (1+|Real.log ‖y‖|)))
    (j : Fin 2) :
    IntegrableOn (fun y ↦ ⟪firstSource w L lam ε c e₁ e₂ X s y,
        fderiv ℝ (vortex w) y (EuclideanSpace.single j 1)⟫_ℝ) (Metric.ball 0 R) := by
  let k := normalCurvature lam c e₁ e₂ s
  let b := Real.log (L*lam/ε) - 1
  let U := -|Real.log ε| • normalComponents e₁ e₂ s (X s) + normalComponents e₁ e₂ s (loopField L c s)
  let a := rotPlane U j
  let S : Set ℝ² := Metric.ball 0 R \ {0}
  obtain ⟨D,hD,hDb⟩ := projection_radial_decay hw
  let A := |k 0| + |k 1|
  let g (r : ℝ) :=
    |w r * deriv w r| * (|a| + |b| *|k j| + A) +
    |w r * deriv w r * Real.log r| * |k j| +
    |deriv w r^2*r| * A +
    2*D*B * (r/(1+r)^3*(1+|Real.log r|))
  have hg : IntegrableOn g (Ioo 0 R) := by
    have hM := (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp
      (projection_radial_mass_integrable hw hR.le)
    obtain ⟨hK,hL⟩ := projection_core_integrable hw hR
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le] at hK hL
    have H₀ : IntegrableOn (fun r ↦ |w r * deriv w r| * (|a| + |b| * |k j| + A)) (Ioc 0 R) :=
      hM.abs.mul_const _
    have H₁ : IntegrableOn (fun r ↦ |w r * deriv w r * Real.log r| * |k j|) (Ioc 0 R) :=
      hL.abs.mul_const _
    have H₂ : IntegrableOn (fun r ↦ |deriv w r^2*r| * A) (Ioc 0 R) := hK.abs.mul_const _
    have H := ((H₀.add H₁).add H₂).mono_set Ioo_subset_Ioc_self
    exact H.add ((projection_integrable_majorant.mono_set Ioo_subset_Ioi_self).const_mul _)
  refine projection_integrable_of_polar_bound (g := g) ?_ hg ?_
  · have hnorm : ContinuousOn (fun y : ℝ² ↦ ‖y‖) S := continuous_norm.continuousOn
    have hpos (y : ℝ²) (hy : y ∈ S) : 0 < ‖y‖ :=
      norm_pos_iff.mpr (fun h ↦ hy.2 (by simp [h]))
    have hypos : MapsTo (fun y : ℝ² ↦ ‖y‖) S (Ioi 0) := hpos
    have hwd : ContinuousOn (fun y : ℝ² ↦ deriv w ‖y‖) S :=
      (hw.contDiffOn.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).comp hnorm hypos
    have hd : ContinuousOn (fun y ↦ firstDrift L ε c e₁ e₂ X s (ε • y)) S := by
      have hscale : Continuous (fun y : ℝ² ↦ ε • y) := by fun_prop
      have hN : ContinuousOn (fun y : ℝ² ↦ ‖ε • y‖) S :=
        (continuous_norm.comp hscale).continuousOn
      have hNpos (y : ℝ²) (hy : y ∈ S) : 0 < ‖ε • y‖ :=
        norm_pos_iff.mpr (smul_ne_zero hε.ne' (norm_ne_zero_iff.mp (hpos y hy).ne'))
      have hl : ContinuousOn (fun y : ℝ² ↦ Real.log (L*lam/‖ε • y‖) - 1) S :=
        (Real.continuousOn_log.comp (continuousOn_const.div hN (fun y hy ↦ (hNpos y hy).ne'))
          (fun y hy ↦ div_ne_zero (mul_ne_zero hL.ne' hf.pos.ne') (hNpos y hy).ne')).sub continuousOn_const
      have hp : ContinuousOn (fun y : ℝ² ↦ polarField (ε • y)) S := by
        unfold polarField
        apply ((hN.pow 2).inv₀ (fun y hy ↦ pow_ne_zero _ (hNpos y hy).ne')).smul
        fun_prop
      have Hinner : ContinuousOn (fun y : ℝ² ↦ ⟪k, ε • y⟫_ℝ) S :=
        (continuous_const.inner hscale).continuousOn
      have H : ContinuousOn (fun y : ℝ² ↦
          -|Real.log ε| • normalComponents e₁ e₂ s (X s) +
          (Real.log (L*lam/‖ε • y‖)-1) • rotPlane k +
          ⟪k,ε • y⟫_ℝ • polarField (ε • y) +
          normalComponents e₁ e₂ s (loopField L c s) + (2:ℝ) • T y) S :=
        (((continuousOn_const.add (hl.smul continuousOn_const)).add (Hinner.smul hp)).add
        continuousOn_const).add ((continuousOn_const (c := (2:ℝ))).smul hTc)
      exact H.congr (fun y _ ↦ by rw [firstDrift_eq_main_add_remainder hf,← hT])
    have hdW := hw.contDiff_vortex.continuous_fderiv_apply (by simp)
    have hW : ContinuousOn (fun y ↦ fderiv ℝ (vortex w) y (firstDrift L ε c e₁ e₂ X s (ε • y))) S :=
      hdW.continuousOn.comp (continuousOn_id.prodMk hd) (mapsTo_univ _ _)
    have hC : ContinuousOn (fun y : ℝ² ↦ deriv w ‖y‖ * ⟪k,y⟫_ℝ / ‖y‖^2) S :=
      (hwd.mul (continuous_const.inner continuous_id).continuousOn).div (hnorm.pow 2)
        (fun y hy ↦ pow_ne_zero _ (hpos y hy).ne')
    have hcomplex : Continuous (fun y : ℝ² ↦ (y 0 : ℂ) + (y 1 : ℂ)*Complex.I) := by fun_prop
    have hs : ContinuousOn (firstSource w L lam ε c e₁ e₂ X s) S :=
      (continuousOn_const.mul hW).sub
        ((Complex.continuous_ofReal.continuousOn.comp hC (mapsTo_univ _ _)).mul hcomplex.continuousOn)
    exact hs.inner ((hdW.comp (continuous_id.prodMk continuous_const)).continuousOn)
  · intro r hr θ _
    let y := EuclideanSpace.polar r θ
    have hn : ‖y‖ = r := (EuclideanSpace.norm_polar r θ).trans (abs_of_pos hr.1)
    have hy : y ∈ S := ⟨by simpa [Metric.mem_ball,dist_zero_right,hn] using hr.2,
      norm_ne_zero_iff.mp (hn.trans_ne hr.1.ne')⟩
    rw [Real.norm_eq_abs]
    conv_lhs => arg 1; rw [← abs_of_pos hr.1]
    rw [← abs_mul]
    have H := projection_polar_density hw hL hε hr.1 hf X s θ j
    simp only [← hT,projection_rot_add,projection_rot_smul,projection_rot_rot,PiLp.add_apply,
      PiLp.smul_apply,PiLp.neg_apply,smul_eq_mul] at H
    rw [H]
    have hU : |rotPlane (-|Real.log ε| • normalComponents e₁ e₂ s (X s)) j -
        (Real.log (L*lam/ε)-Real.log r-1)*k j +
          rotPlane (normalComponents e₁ e₂ s (loopField L c s)) j| ≤
          |a| + |b| * |k j| + |Real.log r| * |k j| := by
      have heq : rotPlane (-|Real.log ε| • normalComponents e₁ e₂ s (X s)) j -
        (Real.log (L*lam/ε)-Real.log r-1)*k j +
          rotPlane (normalComponents e₁ e₂ s (loopField L c s)) j =
            (a-b*k j)+Real.log r*k j := by dsimp [a,b,U]; rw [projection_rot_add, PiLp.add_apply]; ring
      rw [heq]
      exact (abs_add_le ..).trans (add_le_add ((abs_sub ..).trans_eq (by rw [abs_mul])) (by rw [abs_mul]))
    have htrig : |(!₂[Real.cos θ,Real.sin θ] : ℝ²) j| ≤ 1 := by
      fin_cases j
      · exact Real.abs_cos_le_one _
      · exact Real.abs_sin_le_one _
    have hTP : |(k 0*Real.cos θ+k 1*Real.sin θ)*(!₂[Real.cos θ,Real.sin θ] : ℝ²) j| ≤ A := by
      rw [abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) htrig).trans ((abs_add_le ..).trans ?_)
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
        (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
    have hrot : |rotPlane (T y) j| ≤ ‖T y‖ := by
      fin_cases j
      · simpa [rotPlane,Real.norm_eq_abs] using PiLp.norm_apply_le (T y) 1
      · simpa [rotPlane,Real.norm_eq_abs] using PiLp.norm_apply_le (T y) 0
    have hbnd := hrot.trans (hTb y hy)
    rw [hn] at hbnd
    refine (abs_add_le ..).trans (add_le_add (abs_sub ..) (le_refl _)) |>.trans ?_
    have hi₀ := mul_le_mul_of_nonneg_left hU (abs_nonneg (w r * deriv w r))
    simp only [projection_rot_smul, PiLp.smul_apply, smul_eq_mul] at hi₀
    have hi₁ := mul_le_mul (abs_add_le (w r*deriv w r) (deriv w r^2*r)) hTP
      (abs_nonneg _) (by positivity)
    have hi₂ := mul_le_mul (hDb r hr.1) hbnd (abs_nonneg _)
      (div_nonneg hD (pow_nonneg (by linarith [hr.1]) _))
    rw [abs_mul, abs_mul (w r * deriv w r + deriv w r^2*r), abs_mul 2,
      abs_two, abs_mul (w r * deriv w r)]
    calc
      _ ≤ |w r * deriv w r| * (|a| + |b| * |k j| + |Real.log r| * |k j|) +
          (|w r * deriv w r| + |deriv w r^2*r|) * A +
          2 * (D / (1 + r)^3 * (B * (r * (1 + |Real.log r|)))) := by
        refine add_le_add (add_le_add ?_ hi₁) (mul_le_mul_of_nonneg_left hi₂ (by norm_num))
        convert hi₀ using 1
        dsimp only [k]
        ring_nf
      _ = g r := by
        dsimp [g]
        rw [abs_mul (w r * deriv w r) (Real.log r)]
        ring
