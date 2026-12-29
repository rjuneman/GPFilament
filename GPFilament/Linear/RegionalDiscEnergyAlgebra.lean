/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.RegionalDisc

/-! # Quadratic algebra of the split energy -/

@[expose] public noncomputable section

open MeasureTheory Set Metric Function Filter InnerProductSpace
open scoped ContDiff InnerProductSpace Real

namespace GPFilament.Regional

open DiscCoercivity DiscPhase EuclideanSpace ContinuousLinearMap

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
variable {w : ℝ → ℝ} {z Z : ℝ² → ℂ}

theorem zeroPhase_add (hw : IsVortexProfile w) (hz : Continuous z) (hZ : Continuous Z) :
    zeroPhase w (z+Z) = zeroPhase w z+zeroPhase w Z := by
  funext r
  let F (θ : ℝ) := ⟪phaseField w (EuclideanSpace.polar r θ),z (EuclideanSpace.polar r θ)⟫_ℝ
  let G (θ : ℝ) := ⟪phaseField w (EuclideanSpace.polar r θ),Z (EuclideanSpace.polar r θ)⟫_ℝ
  have hpolar := continuous_polar_angle r
  have hV : Continuous (phaseField w) := continuous_const.mul hw.contDiff_vortex.continuous
  have hF : IntervalIntegrable F volume 0 (2*Real.pi) :=
    ((hV.comp hpolar).inner (hz.comp hpolar)).intervalIntegrable _ _
  have hG : IntervalIntegrable G volume 0 (2*Real.pi) :=
    ((hV.comp hpolar).inner (hZ.comp hpolar)).intervalIntegrable _ _
  simp only [zeroPhase,Pi.add_apply,inner_add_right]
  change _ * (∫ θ in (0:ℝ)..2*Real.pi, F θ+G θ) = _
  rw [intervalIntegral.integral_add hF hG,mul_add]

theorem zeroPhase_smul (a : ℝ) : zeroPhase w (a • z) = a • zeroPhase w z := by
  funext r
  simp only [zeroPhase,Pi.smul_apply,real_inner_smul_right,smul_eq_mul,intervalIntegral.integral_const_mul]
  ring

theorem zeroPhase_sub (hw : IsVortexProfile w) (hz : Continuous z) (hZ : Continuous Z) :
    zeroPhase w (z-Z) = zeroPhase w z-zeroPhase w Z := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ Z,zeroPhase_add hw hz (hZ.const_smul _),zeroPhase_smul,
    neg_one_smul,← sub_eq_add_neg]

theorem withoutZeroPhase_add (hw : IsVortexProfile w) (hz : Continuous z) (hZ : Continuous Z) :
    withoutZeroPhase w (z+Z) = withoutZeroPhase w z + withoutZeroPhase w Z := by
  funext y
  simp only [withoutZeroPhase,zeroPhase_add hw hz hZ,Pi.add_apply,add_smul]
  abel

theorem withoutZeroPhase_smul (a : ℝ) :
    withoutZeroPhase w (a • z) = a • withoutZeroPhase w z := by
  funext y
  simp only [withoutZeroPhase,zeroPhase_smul,Pi.smul_apply,smul_sub,smul_smul,smul_eq_mul]

theorem withoutZeroPhase_sub (hw : IsVortexProfile w) (hz : Continuous z) (hZ : Continuous Z) :
    withoutZeroPhase w (z-Z) = withoutZeroPhase w z - withoutZeroPhase w Z := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ Z,withoutZeroPhase_add hw hz (hZ.const_smul _),
    withoutZeroPhase_smul,neg_one_smul,← sub_eq_add_neg]

theorem splitEnergy_smul (a : ℝ) (hw : IsVortexProfile w) (hz : ContDiff ℝ 1 z)
    {R : ℝ} (hR : 0 < R) : splitEnergy w R (a • z) = a^2*splitEnergy w R z := by
  have hr := hR.le
  unfold splitEnergy
  rw [mul_add]
  congr 1
  · rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_Ioo_of_le hr fun r h ↦ ?_
    have hf := (zeroPhase_smoothAt hw hz h.1).differentiableAt (by simp)
    rw [zeroPhase_smul,(hf.hasDerivAt.const_smul a).deriv]
    simp only [smul_eq_mul]
    ring
  · rw [← integral_const_mul]
    apply integral_congr_ae
    have hn : ∀ᵐ y : ℝ² ∂volume.restrict (ball 0 R), y ≠ 0 :=
      ae_restrict_of_ae (by
        rw [ae_iff]
        change volume {y : ℝ² | ¬y ≠ 0} = 0
        rw [show {y : ℝ² | ¬y ≠ 0} = {0} from by ext y; simp,measure_singleton])
    filter_upwards [hn] with y hy
    have hf := (without_smoothAt hw hz hy).differentiableAt (by simp)
    rw [withoutZeroPhase_smul (z := z) a]
    unfold planarEnergyDensity planarGradSq
    have he := (hf.hasFDerivAt.const_smul a).fderiv
    rw [he]
    simp only [Fin.sum_univ_two,Pi.smul_apply,smul_apply,norm_smul,Real.norm_eq_abs,
      inner_smul_right,mul_pow,sq_abs]
    ring

private theorem abs_integral_phase_mean {R : ℝ} (hw : IsVortexProfile w) (hz : ContDiff ℝ 1 z) (hR : 0 < R) :
    IntervalIntegrable (fun r ↦ (w r * deriv (zeroPhase w z) r)^2*r) volume 0 R :=
  (mean_disc_identity hw hz hR ((series_form hw hz hR.le).1 0)).1

theorem splitEnergy_pair (hw : IsVortexProfile w) (hz : ContDiff ℝ 1 z) (hZ : ContDiff ℝ 1 Z)
    {R : ℝ} (hR : 0 < R) :
    splitEnergy w R (z+Z) + splitEnergy w R (z-Z) = 2*splitEnergy w R z+2*splitEnergy w R Z := by
  let P (f : ℝ² → ℂ) (r : ℝ) := (w r*deriv (zeroPhase w f) r)^2*r
  let Q (f : ℝ² → ℂ) (y : ℝ²) := planarEnergyDensity w (withoutZeroPhase w f) y
  have hp (f : ℝ² → ℂ) (hf : ContDiff ℝ 1 f) : IntervalIntegrable (P f) volume 0 R :=
    abs_integral_phase_mean hw hf hR
  have hq (f : ℝ² → ℂ) (hf : ContDiff ℝ 1 f) : IntegrableOn (Q f) (ball 0 R) :=
    removed_energy_integrable hw hf hR.le
  have hp' : (∫ r in (0:ℝ)..R, P (z+Z) r+P (z-Z) r) = ∫ r in (0:ℝ)..R, 2*P z r+2*P Z r := by
    refine intervalIntegral.integral_congr_Ioo_of_le hR.le fun r hr ↦ ?_
    have hdz := (zeroPhase_smoothAt hw hz hr.1).differentiableAt (by simp)
    have hdZ := (zeroPhase_smoothAt hw hZ hr.1).differentiableAt (by simp)
    dsimp only [P]
    rw [zeroPhase_add hw hz.continuous hZ.continuous,zeroPhase_sub hw hz.continuous hZ.continuous,
      (hdz.hasDerivAt.add hdZ.hasDerivAt).deriv,(hdz.hasDerivAt.sub hdZ.hasDerivAt).deriv]
    ring
  have hq' : (∫ y in ball 0 R, Q (z+Z) y+Q (z-Z) y) = ∫ y in ball 0 R, 2*Q z y+2*Q Z y := by
    apply integral_congr_ae
    have hn : ∀ᵐ y : ℝ² ∂volume.restrict (ball 0 R), y ≠ 0 :=
      ae_restrict_of_ae (by
        rw [ae_iff]
        change volume {y : ℝ² | ¬y ≠ 0} = 0
        rw [show {y : ℝ² | ¬y ≠ 0} = {0} from by ext y; simp,measure_singleton])
    filter_upwards [hn] with y hy
    have hd := (without_smoothAt hw hz hy).differentiableAt (by simp)
    have hd' := (without_smoothAt hw hZ hy).differentiableAt (by simp)
    dsimp only [Q]
    rw [withoutZeroPhase_add hw hz.continuous hZ.continuous,withoutZeroPhase_sub hw hz.continuous hZ.continuous]
    unfold planarEnergyDensity planarGradSq
    rw [(hd.hasFDerivAt.add hd'.hasFDerivAt).fderiv,(hd.hasFDerivAt.sub hd'.hasFDerivAt).fderiv]
    simp only [Fin.sum_univ_two,add_apply,sub_apply,Pi.add_apply,Pi.sub_apply,
      norm_add_sq_real,norm_sub_sq_real,inner_add_right,inner_sub_right,add_div,sub_div]
    ring
  have hp₁ := intervalIntegral.integral_add (hp (z+Z) (hz.add hZ)) (hp (z-Z) (hz.sub hZ))
  have hp₂ := intervalIntegral.integral_add ((hp z hz).const_mul 2) ((hp Z hZ).const_mul 2)
  have hq₁ := integral_add (hq (z+Z) (hz.add hZ)) (hq (z-Z) (hz.sub hZ))
  have hq₂ := integral_add ((hq z hz).const_mul 2) ((hq Z hZ).const_mul 2)
  have hhP := hp₁.symm.trans (hp'.trans hp₂)
  have hhQ := hq₁.symm.trans (hq'.trans hq₂)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hhP
  rw [integral_const_mul,integral_const_mul] at hhQ
  unfold splitEnergy
  change ((∫ r in (0:ℝ)..R, P (z+Z) r)+(∫ y in ball 0 R, Q (z+Z) y)) +
    ((∫ r in (0:ℝ)..R, P (z-Z) r)+(∫ y in ball 0 R, Q (z-Z) y)) =
     2*((∫ r in (0:ℝ)..R, P z r)+(∫ y in ball 0 R, Q z y)) +
       2*((∫ r in (0:ℝ)..R, P Z r)+(∫ y in ball 0 R, Q Z y))
  linarith only [hhP,hhQ]

end GPFilament.Regional

end
