/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Wave.KirchhoffFormula
import all GPFilament.Wave.KirchhoffFormula
import Mathlib.Analysis.Convolution

/-! # The Newtonian potential of a smooth compactly supported density -/

@[expose] public section

open MeasureTheory Set Metric Function Filter InnerProductSpace
open scoped ContDiff Laplacian Topology Convolution

noncomputable section

namespace GPFilament

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The Newtonian potential of a density on three-dimensional Euclidean space. -/
def newtonPotential (η : ℝ³ → ℝ) (x : ℝ³) : ℝ := (4 * Real.pi)⁻¹ * ∫ y, η y / ‖x - y‖

namespace Wave

private abbrev potentialMul := ContinuousLinearMap.mul ℝ ℝ

private theorem invNorm_local : LocallyIntegrable (fun z : ℝ³ ↦ ‖z‖⁻¹) volume := by
  refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball (0 : ℝ³)).mp hK.isBounded
  apply IntegrableOn.mono_set _ hr
  rw [integrableOn_fun_norm_addHaar volume (f := fun u : ℝ ↦ u⁻¹)]
  refine ((continuous_id.continuousOn : ContinuousOn (fun u : ℝ ↦ u) (Icc 0 r)).integrableOn_compact
    isCompact_Icc |>.mono_set Ioo_subset_Icc_self).congr_fun ?_ measurableSet_Ioo
  intro u hu
  simp [smul_eq_mul, hu.1.ne', pow_two]

private theorem potential_eq_conv (η : ℝ³ → ℝ) :
    newtonPotential η = ((4*Real.pi)⁻¹ : ℝ) • ((fun z : ℝ³ ↦ ‖z‖⁻¹) ⋆[potentialMul, volume] η) := by
  funext x
  simp only [newtonPotential, MeasureTheory.convolution, ContinuousLinearMap.mul_apply', Pi.smul_apply, smul_eq_mul]
  congr 1
  convert (integral_sub_left_eq_self (fun y : ℝ³ ↦ η y / ‖x-y‖) volume x).symm using 1
  simp [div_eq_mul_inv, mul_comm]

private theorem potential_smooth_deriv {η : ℝ³ → ℝ} (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η) :
    ContDiff ℝ ∞ (newtonPotential η) ∧
      ∀ x v, fderiv ℝ (newtonPotential η) x v = newtonPotential (fun z ↦ fderiv ℝ η z v) x := by
  have h := hs.contDiff_convolution_right potentialMul invNorm_local
    (hη.of_le (by simp : (⊤ : ℕ∞) ≤ (∞ : ℕ∞ω)))
  refine ⟨?_, fun x v ↦ ?_⟩
  · rw [potential_eq_conv]
    exact h.const_smul ((4*Real.pi)⁻¹ : ℝ)
  have hd := hs.hasFDerivAt_convolution_right potentialMul invNorm_local (hη.of_le (by simp)) x
  have hi := (hs.fderiv ℝ).convolutionExists_right (potentialMul.precompR ℝ³) invNorm_local
    (hη.continuous_fderiv (by simp)) x
  have he := (hd.const_smul ((4*Real.pi)⁻¹ : ℝ)).fderiv
  rw [potential_eq_conv η,he,potential_eq_conv]
  change (4*Real.pi)⁻¹ *
    ((∫ z, (potentialMul.precompR ℝ³) (‖z‖⁻¹) (fderiv ℝ η (x-z))) v) = _
  rw [ContinuousLinearMap.integral_apply hi]
  rfl

private theorem potential_integrable {η : ℝ³ → ℝ} (hη : Continuous η) (hs : HasCompactSupport η) (x : ℝ³) :
    Integrable (fun y ↦ η y / ‖x-y‖) := by
  have hh := hs.convolutionExists_right potentialMul invNorm_local hη x
  have hp := hh.comp_sub_left x
  convert hp using 1
  ext y
  simp [div_eq_mul_inv, mul_comm]

private theorem directional_compact {η : ℝ³ → ℝ} (hs : HasCompactSupport η) (v : ℝ³) :
    HasCompactSupport (fun x ↦ fderiv ℝ η x v) :=
  (hs.fderiv ℝ).comp_left (g := fun f : ℝ³ →L[ℝ] ℝ ↦ f v) (by simp)

private theorem laplacian_potential_comm {η : ℝ³ → ℝ} (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η) :
    Δ (newtonPotential η) = newtonPotential (Δ η) := by
  let e := stdOrthonormalBasis ℝ ℝ³
  let η₂ (i : Fin (Module.finrank ℝ ℝ³)) (y : ℝ³) :=
    fderiv ℝ (fun z ↦ fderiv ℝ η z (e i)) y (e i)
  have he : Δ η = fun y ↦ ∑ i, η₂ i y := funext (laplacian_as_divergence hη)
  have hη₂ (i : Fin (Module.finrank ℝ ℝ³)) : ContDiff ℝ ∞ (η₂ i) :=
    smooth_direction (smooth_direction hη _) _
  have hs₂ (i : Fin (Module.finrank ℝ ℝ³)) : HasCompactSupport (η₂ i) :=
    directional_compact (directional_compact hs _) _
  funext x
  rw [laplacian_as_divergence (potential_smooth_deriv hη hs).1]
  have hD (v : ℝ³) : (fun y ↦ fderiv ℝ (newtonPotential η) y v) =
      newtonPotential (fun z ↦ fderiv ℝ η z v) :=
    funext fun y ↦ (potential_smooth_deriv hη hs).2 y v
  simp_rw [hD, (potential_smooth_deriv (smooth_direction hη _) (directional_compact hs _)).2]
  simp only [he,newtonPotential,← Finset.mul_sum]
  congr 1
  have hh (i : Fin (Module.finrank ℝ ℝ³)) := potential_integrable (hη₂ i).continuous (hs₂ i) x
  change (∑ i, ∫ y, η₂ i y / ‖x-y‖) = _
  rw [← integral_finsetSum Finset.univ (fun i _ ↦ hh i)]
  apply integral_congr_ae
  exact .of_forall fun y ↦ (Finset.sum_div _ _ _).symm

private theorem translated_laplacian {η : ℝ³ → ℝ} (hη : ContDiff ℝ ∞ η) (x : ℝ³) :
    Δ (fun z ↦ η (x+z)) = fun z ↦ (Δ η) (x+z) := by
  have hc : ContDiff ℝ ∞ (fun z ↦ η (x+z)) := hη.comp (contDiff_const.add contDiff_id)
  have hd {f : ℝ³ → ℝ} (hf : ContDiff ℝ ∞ f) (z v : ℝ³) :
      fderiv ℝ (fun y ↦ f (x+y)) z v = fderiv ℝ f (x+z) v := by
    have hh := ((hf.differentiable (by simp) (x+z)).hasFDerivAt.comp z ((hasFDerivAt_id z).const_add x)).fderiv
    exact congrArg (fun L : ℝ³ →L[ℝ] ℝ ↦ L v) hh
  funext z
  rw [laplacian_as_divergence hc,laplacian_as_divergence hη]
  simp_rw [hd hη,hd (smooth_direction hη _)]

private theorem potential_laplacian {η : ℝ³ → ℝ} (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η) :
    Δ (newtonPotential η) = -η := by
  rw [laplacian_potential_comm hη hs]
  funext x
  let g (z : ℝ³) := η (x+z)
  let N (r : ℝ) := r * sphericalMean g r
  let e := stdOrthonormalBasis ℝ ℝ³
  have hg : ContDiff ℝ ∞ g := hη.comp (contDiff_const.add contDiff_id)
  have hN : ContDiff ℝ ∞ N := contDiff_id.mul (sphericalMean_smooth hg)
  have hηΔ : ContDiff ℝ ∞ (Δ η) := by
    rw [show Δ η = _ from funext (laplacian_as_divergence hη)]
    exact ContDiff.sum fun i _ ↦ smooth_direction (smooth_direction hη _) _
  have hsΔ : HasCompactSupport (Δ η) := by
    rw [show Δ η = _ from funext (laplacian_as_divergence hη)]
    apply HasCompactSupport.intro' hs.isCompact (isClosed_tsupport _)
    intro z hz
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hh := tsupport_fderiv_apply_subset (𝕜 := ℝ)
      (f := fun y ↦ fderiv ℝ η y ((stdOrthonormalBasis ℝ ℝ³) i)) ((stdOrthonormalBasis ℝ ℝ³) i)
    change fderiv ℝ (fun y ↦ fderiv ℝ η y ((stdOrthonormalBasis ℝ ℝ³) i)) z ((stdOrthonormalBasis ℝ ℝ³) i) = 0
    exact image_eq_zero_of_notMem_tsupport (f := fun y ↦ fderiv ℝ (fun w ↦ fderiv ℝ η w ((stdOrthonormalBasis ℝ ℝ³) i)) y ((stdOrthonormalBasis ℝ ℝ³) i)) (fun hz' ↦
      hz (tsupport_fderiv_apply_subset (𝕜 := ℝ) ((stdOrthonormalBasis ℝ ℝ³) i) (hh hz')))

  have hi : Integrable (fun z ↦ (Δ g) z / ‖z‖) := by
    have hi := (potential_integrable hηΔ.continuous hsΔ x).comp_add_left x
    convert hi using 1
    ext z
    rw [translated_laplacian hη]
    simp [add_comm x z]
  have hpolar : (∫ z, (Δ g) z / ‖z‖) = ∫ r in Ioi (0 : ℝ), deriv (deriv N) r := by
    rw [integral_polar hi]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    rw [sphericalMean_radial hg hr]
    change r^2*(∫ z : sphere (0 : ℝ³) 1, (Δ g) (r • (z:ℝ³)) / ‖r • (z:ℝ³)‖ ∂(volume : Measure ℝ³).toSphere) = _
    have hn (z : sphere (0 : ℝ³) 1) : ‖r • (z:ℝ³)‖ = r := by
      rw [norm_smul,Real.norm_of_nonneg hr.le,← dist_zero_right (↑z : ℝ³),mem_sphere.mp z.2,mul_one]
    simp only [hn,integral_div]
    change r^2 * (sphericalMean (Δ g) r / r) = r * sphericalMean (Δ g) r
    field_simp
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_ball x).mp hs.isCompact.isBounded
  let S := max R 1 + 1
  have hS : 0 < S := by dsimp [S]; linarith [le_max_right R (1:ℝ)]
  have hR' : R < S := by dsimp [S]; linarith [le_max_left R (1:ℝ)]
  have hvan : EqOn N 0 (Ioi R ∩ Ioi 0) := by
    intro r hr
    have hvan' (z : sphere (0 : ℝ³) 1) : g (r • (z:ℝ³)) = 0 := by
      change η (x+r • (z:ℝ³)) = 0
      apply image_eq_zero_of_notMem_tsupport
      intro hz
      have hh := mem_ball.mp (hR hz)
      rw [dist_eq_norm,add_sub_cancel_left] at hh
      rw [norm_smul,Real.norm_of_nonneg hr.2.le,← dist_zero_right (↑z : ℝ³),mem_sphere.mp z.2,mul_one] at hh
      exact (not_lt_of_ge hr.1.le) hh
    simp [N,sphericalMean,hvan']
  have hvan1 : EqOn (deriv N) 0 (Ioi R ∩ Ioi 0) := by
    intro r hr
    have he := hvan.eventuallyEq_of_mem ((isOpen_Ioi.inter isOpen_Ioi).mem_nhds hr)
    simpa using he.deriv_eq
  have hvan2 : EqOn (deriv (deriv N)) 0 (Ioi R ∩ Ioi 0) := by
    intro r hr
    have he := hvan1.eventuallyEq_of_mem ((isOpen_Ioi.inter isOpen_Ioi).mem_nhds hr)
    simpa using he.deriv_eq
  have hzero : deriv N 0 = (4*Real.pi)*η x := by
    have hh := ((hasDerivAt_id (0:ℝ)).mul
      (((sphericalMean_smooth hg).differentiable (by simp) 0).hasDerivAt)).deriv
    change deriv N 0 = _ at hh
    rw [hh]
    have hm : sphericalMean g 0 = (4*Real.pi)*η x := by
      calc
        _ = (Measure.real ((volume : Measure ℝ³).toSphere) univ) * η x := by
          simp only [sphericalMean,zero_smul,g,add_zero,integral_const,smul_eq_mul]
        _ = _ := by rw [sphere_area]
    simpa only [one_mul,id_eq,zero_mul,add_zero] using hm
  have hftc :
      (∫ r in Ioi (0 : ℝ), deriv (deriv N) r) = -(4*Real.pi)*η x := by
    calc
      _ = ∫ r in Ioc (0:ℝ) S, deriv (deriv N) r := by
        exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
          (fun _ hr ↦ hr.1) (fun r hr ↦
            hvan2 ⟨hR'.trans_le (le_of_not_ge (fun hh ↦ hr.2 ⟨hr.1,hh⟩)),hr.1⟩)
      _ = ∫ r in (0:ℝ)..S, deriv (deriv N) r := (intervalIntegral.integral_of_le hS.le).symm
      _ = deriv N S - deriv N 0 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ ↦ (((hN.deriv' (n := ∞)).differentiable (by simp)) r).hasDerivAt)
        (((hN.deriv' (n := ∞)).deriv' (n := ∞)).continuous.intervalIntegrable _ _)
      _ = _ := by rw [hvan1 ⟨hR',hS⟩,hzero]; change (0:ℝ) - _ = _; ring
  have hshift : (∫ y, (Δ η) y / ‖x-y‖) = ∫ z, (Δ g) z / ‖z‖ := by
    calc
      _ = ∫ y, (Δ η) (x+y) / ‖x-(x+y)‖ :=
        (integral_add_left_eq_self (μ := volume) (fun y ↦ (Δ η) y / ‖x-y‖) x).symm
      _ = _ := integral_congr_ae (.of_forall fun z ↦ by
        rw [translated_laplacian hη]
        simp only [show x-(x+z) = -z by abel,norm_neg])
  simp only [newtonPotential,Pi.neg_apply]
  rw [hshift,hpolar,hftc]
  field_simp [Real.pi_ne_zero]


end Wave

end GPFilament

end
