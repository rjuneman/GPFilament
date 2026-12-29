/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.MatchingAverages
import all GLSolvability.Proof.Fourier.LowModes
import all GPFilament.Planar.InverseNormal

/-! # The real mean of the phase quotient -/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Function
open scoped ContDiff InnerProductSpace Real Topology

namespace GPFilament

open EuclideanSpace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The mean of the phase component on the circle of radius `r`. -/
def phaseMean (w : ℝ → ℝ) (h : ℝ² → ℂ) (r : ℝ) : ℝ :=
  (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, (psi w h (EuclideanSpace.polar r θ)).re

namespace Matching

def phaseProject (h : ℝ² → ℂ) : ℝ² → ℂ :=
  (1/2:ℝ) • (modeZeroProjection h + reflectionConj (modeZeroProjection h))

theorem reflection_smooth {h : ℝ² → ℂ} (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (reflectionConj h) :=
  (Complex.conjLIE.toContinuousLinearEquiv.contDiff.comp
    (hh.comp planeReflection.toContinuousLinearEquiv.contDiff)).neg

theorem reflection_jet {h : ℝ² → ℂ} (x : ℝ²) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (reflectionConj h) x‖ =
      ‖iteratedFDeriv ℝ j h (planeReflection x)‖ := by
  change ‖iteratedFDeriv ℝ j (-(Complex.conjLIE ∘ (h ∘ planeReflection))) x‖ = _
  rw [iteratedFDeriv_neg_apply,norm_neg,Complex.conjLIE.norm_iteratedFDeriv_comp_left]
  exact (planeReflection).norm_iteratedFDeriv_comp_right h x j

theorem mode_average_smooth {h : ℝ² → ℂ} (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (modeZeroProjection h) := by
  rw [modeZero_average,← contDiffOn_univ]
  apply circleAverage_smooth isOpen_univ
  exact (weightedRotation_smooth hh).contDiffOn

theorem phaseProject_smooth {h : ℝ² → ℂ} (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (phaseProject h) := by
  have H := mode_average_smooth hh
  exact (H.add (reflection_smooth H)).const_smul (1/2:ℝ)

theorem phaseProject_zero_tail {h : ℝ² → ℂ} {R : ℝ}
    (hh : ∀ x : ℝ², R ≤ ‖x‖ → h x = 0) {y : ℝ²} (hy : R ≤ ‖y‖) :
    phaseProject h y = 0 := by
  have hzero (x : ℝ²) (hx : R ≤ ‖x‖) : modeZeroProjection h x = 0 := by
    rw [modeZero_average,circleAverage]
    have H (t : ℝ) : weightedRotation h x t = 0 := by
      unfold weightedRotation
      rw [hh _ (by simpa using hx),mul_zero]
    simp_rw [H,intervalIntegral.integral_zero,smul_zero]
  simp [phaseProject,reflectionConj,hzero y hy,hzero (planeReflection y) (by simpa using hy)]

theorem modeZero_add {h k : ℝ² → ℂ} (hh : Continuous h) (hk : Continuous k) :
    modeZeroProjection (h+k) = modeZeroProjection h + modeZeroProjection k := by
  funext x
  have hi (f : ℝ² → ℂ) (hf : Continuous f) :
      IntervalIntegrable (weightedRotation f x) volume (-π) π := by
    have H : Continuous (fun t : ℝ ↦ Complex.exp (t*Complex.I)) := by fun_prop
    exact (H.mul (hf.comp (continuous_planeRotation_apply x |>.comp continuous_neg))).intervalIntegrable _ _
  simp only [modeZero_average,circleAverage,Pi.add_apply,← smul_add]
  rw [← intervalIntegral.integral_add (hi h hh) (hi k hk)]
  apply congrArg ((2*π)⁻¹ • ·)
  apply intervalIntegral.integral_congr
  intro t _
  exact mul_add _ _ _

theorem modeZero_smul (c : ℝ) (h : ℝ² → ℂ) :
    modeZeroProjection (c • h) = c • modeZeroProjection h := by
  funext x
  simp only [modeZero_average,circleAverage,Pi.smul_apply]
  have H (t : ℝ) : weightedRotation (c • h) x t = c • weightedRotation h x t := by
    simp [weightedRotation]
    ring
  simp_rw [H,intervalIntegral.integral_smul]
  exact smul_comm _ _ _

def phaseProjectLinear : planarSource →ₗ[ℝ] planarSource where
  toFun h := by
    refine ⟨phaseProject h,phaseProject_smooth (PlanarSource.smooth h),?_⟩
    obtain ⟨R,_,hR⟩ := PlanarSource.exists_support_radius h
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℝ²) R)
    intro x hx
    apply mem_closedBall_zero_iff.mpr
    by_contra hn
    exact (mem_support.mp hx) (phaseProject_zero_tail hR (le_of_not_ge hn))
  map_add' h k := by
    apply Subtype.ext
    funext x
    change phaseProject ((h : ℝ² → ℂ)+(k : ℝ² → ℂ)) x = phaseProject h x + phaseProject k x
    simp only [phaseProject,modeZero_add (PlanarSource.smooth h).continuous
      (PlanarSource.smooth k).continuous,Pi.smul_apply,Pi.add_apply,reflectionConj,map_add]
    rw [← smul_add]
    exact congrArg ((1/2:ℝ) • ·) (by abel)
  map_smul' c h := by
    apply Subtype.ext
    funext x
    change phaseProject (c • (h : ℝ² → ℂ)) x = c • phaseProject h x
    simp only [phaseProject,modeZero_smul,Pi.smul_apply,Pi.add_apply,reflectionConj,
      Complex.real_smul,map_mul,Complex.conj_ofReal]
    ring

private theorem modeZero_psi_value (w : ℝ → ℝ) (h : ℝ² → ℂ) (x : ℝ²) :
    psi w (modeZeroProjection h) x =
      (2*π)⁻¹ • ∫ θ in (0:ℝ)..2*π, psi w h (polar ‖x‖ θ) := by
  obtain ⟨θ,hθ⟩ := EuclideanSpace.exists_polar x
  have hp := periodic_polar (psi w h) ‖x‖
  calc
    _ = psi w (modeZeroProjection h) (polar ‖x‖ θ) := congrArg _ hθ.symm
    _ = (2*π)⁻¹ • ∫ t in -π..π, psi w h (polar ‖x‖ (θ-t)) := by
      rw [modeZeroProjection,psi_rotationAverage_polar w]
      simp only [one_mul]
    _ = (2*π)⁻¹ • ∫ t in -π..π, psi w h (polar ‖x‖ t) := by
      rw [integral_comp_sub_of_periodic hp θ]
    _ = _ := by
      congr 1
      simpa only [show (-π) + 2*π = π by ring,zero_add] using hp.intervalIntegral_add_eq (-π) 0

private theorem phaseProject_psi_algebra (w : ℝ → ℝ) (h : ℝ² → ℂ) (x : ℝ²) :
    psi w (phaseProject h) x = (psi w (modeZeroProjection h) x).re := by
  let k := modeZeroProjection h
  have H : psi w k (planeReflection x) = psi w k x := by
    simp only [k,modeZero_psi_value,(planeReflection).norm_map]
  have he : psi w (phaseProject h) x =
      (1/2:ℝ) • (psi w k x + psi w (reflectionConj k) x) := by
    simp [psi,phaseProject,k,Complex.real_smul,mul_div_assoc,add_div]
  rw [he,psi_reflectionConj,H]
  apply Complex.ext
  · simp [Complex.add_re]
    ring
  · simp [Complex.add_im]

theorem phaseProject_psi {w : ℝ → ℝ} (hw : IsVortexProfile w) {h : ℝ² → ℂ} (hh : Continuous h)
    {x : ℝ²} (hx : x ≠ 0) : psi w (phaseProject h) x = phaseMean w h ‖x‖ := by
  rw [phaseProject_psi_algebra,modeZero_psi_value]
  have hi := (hw.toGL.continuous_psi_polar hh (norm_pos_iff.mpr hx)).intervalIntegrable (μ := volume) 0 (2*π)
  apply congrArg Complex.ofReal
  change Complex.reCLM ((2*π)⁻¹ • ∫ t in (0:ℝ)..2*π, psi w h (polar ‖x‖ t)) = _
  rw [map_smul,← Complex.reCLM.intervalIntegral_comp_comm hi]
  rfl

theorem phaseProject_value {w : ℝ → ℝ} (hw : IsVortexProfile w) {h : ℝ² → ℂ} (hh : Continuous h)
    {x : ℝ²} (hx : x ≠ 0) :
    phaseProject h x = Complex.I * GLSolvability.vortex w x * (phaseMean w h ‖x‖ : ℂ) := by
  rw [← phaseProject_psi hw hh hx,psi,
    mul_div_cancel₀ _ (mul_ne_zero Complex.I_ne_zero (hw.toGL.vortex_ne_zero hx))]

theorem phaseProject_orthogonal {w : ℝ → ℝ} (hw : IsVortexProfile w) (h : planarSource) :
    SatisfiesOrthogonality w (phaseProjectLinear h) := by
  intro j
  let f (x : ℝ²) := ⟪phaseProject h x, fderiv ℝ (GLSolvability.vortex w) x (EuclideanSpace.single j 1)⟫_ℝ
  change Integrable f ∧ (∫ x, f x) = 0
  have hc : Continuous f := (phaseProject_smooth (PlanarSource.smooth h)).continuous.inner
    ((hw.toGL.contDiff_vortex.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hcpt : HasCompactSupport f := (PlanarSource.compact (phaseProjectLinear h)).mono'
    (fun x hx ↦ subset_tsupport _ (mem_support.mpr (fun hz ↦
      (mem_support.mp hx) (by change phaseProject h x = 0 at hz; simp [f,hz]))))
  have hodd (x : ℝ²) : f (-x) = -f x := by
    by_cases hx : x = 0
    · subst x
      simp [f,phaseProject,modeZeroProjection_apply_zero,reflectionConj]
    · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
      simp only [f,fderiv_vortex_even hw,phaseProject_value hw (PlanarSource.smooth h).continuous hx,
        phaseProject_value hw (PlanarSource.smooth h).continuous hnx,vortex_odd,norm_neg,
        mul_neg,neg_mul,inner_neg_left]
  refine ⟨hc.integrable_of_hasCompactSupport hcpt,?_⟩
  have H := (Measure.measurePreserving_neg (volume : Measure ℝ²)).integral_comp'
    (f := MeasurableEquiv.neg ℝ²) f
  change (∫ x, f (-x)) = ∫ x, f x at H
  simp_rw [hodd,integral_neg] at H
  linarith

theorem phaseProject_core {h : ℝ² → ℂ} (hh : ContDiff ℝ ∞ h) {j : ℕ} {A : ℝ}
    (hb : ∀ y : ℝ², ‖y‖ ≤ 5 → ‖iteratedFDeriv ℝ j h y‖ ≤ A)
    {x : ℝ²} (hx : ‖x‖ ≤ 5) : ‖iteratedFDeriv ℝ j (phaseProject h) x‖ ≤ A := by
  let k := modeZeroProjection h
  have hs : ContDiff ℝ ∞ k := mode_average_smooth hh
  have hr : ContDiff ℝ ∞ (reflectionConj k) := reflection_smooth hs
  have hsadd : ContDiff ℝ ∞ (k + reflectionConj k) := hs.add hr
  have H (y : ℝ²) (hy : ‖y‖ ≤ 5) : ‖iteratedFDeriv ℝ j k y‖ ≤ A := by
    change ‖iteratedFDeriv ℝ j (modeZeroProjection h) y‖ ≤ A
    rw [modeZero_average]
    exact circleAverage_jet isOpen_univ (weightedRotation_smooth hh).contDiffOn (mem_univ _)
      (fun t ↦ (weightedRotation_jet hh y t j).trans_le (hb _ (by simpa using hy)))
  change ‖iteratedFDeriv ℝ j ((1/2:ℝ) • (k + reflectionConj k)) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply (hsadd.contDiffAt.of_le (by simp)),norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
    iteratedFDeriv_add_apply (hs.contDiffAt.of_le (by simp)) (hr.contDiffAt.of_le (by simp))]
  refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (by norm_num)).trans ?_
  rw [reflection_jet]
  exact (mul_le_mul_of_nonneg_left (add_le_add (H x hx) (H (planeReflection x) (by simpa using hx)))
    (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (by ring)

theorem phaseProject_average {w : ℝ → ℝ} (hw : IsVortexProfile w) {h : ℝ² → ℂ}
    (hh : Continuous h) {x : ℝ²} (hx : x ≠ 0) :
    (psi w (phaseProject h) x).re = circleAverage
      (fun y t ↦ (psi w h (planeRotation (-t) y)).re) x := by
  rw [phaseProject_psi_algebra,Complex.ofReal_re,modeZeroProjection,psi_rotationAverage_apply]
  simp only [one_mul]
  have hi : IntervalIntegrable (fun t ↦ psi w h (planeRotation (-t) x)) volume (-π) π := by
    obtain ⟨θ,hθ⟩ := EuclideanSpace.exists_polar x
    have H := (hw.toGL.continuous_psi_polar hh (norm_pos_iff.mpr hx)).comp
      (f := fun t : ℝ ↦ θ-t) (by fun_prop)
    have he (t : ℝ) : planeRotation (-t) x = polar ‖x‖ (θ-t) := by
      conv_lhs => rw [← hθ]
      rw [planeRotation_neg_polar]
    simpa only [he,Function.comp_def] using H.intervalIntegrable (μ := volume) (-π) π
  change Complex.reCLM ((2*π)⁻¹ • ∫ t in -π..π, psi w h (planeRotation (-t) x)) = _
  rw [map_smul,← Complex.reCLM.intervalIntegral_comp_comm hi]
  rfl

theorem phaseProject_order {w : ℝ → ℝ} (hw : IsVortexProfile w) {h : ℝ² → ℂ}
    (hh : ContDiff ℝ ∞ h) {n : ℕ} {A a b c : ℝ}
    (ho : HasOrder w n A a b 0 h) : HasOrder w n A a c 0 (phaseProject h) := by
  have hA := (norm_nonneg _).trans (ho.core 0 (Nat.zero_le _) 0 (by simp))
  refine ⟨fun j hj _ hx ↦ phaseProject_core hh (ho.core j hj) hx,?_,?_⟩
  let U : Set ℝ² := {0}ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  · intro j hj x hx
    have hxU : x ∈ U := mem_compl_singleton_iff.mpr (norm_pos_iff.mp (zero_lt_one.trans_le hx))
    let g (y : ℝ²) := (psi w h y).re
    let F (y : ℝ²) (t : ℝ) := g (planeRotation (-t) y)
    have hg : ContDiffOn ℝ ∞ g U :=
      Complex.reCLM.contDiff.comp_contDiffOn (contDiffOn_psi_smooth hw hh)
    have hF : ContDiffOn ℝ ∞ (uncurry F) (U ×ˢ univ) :=
      hg.comp rotation_joint.contDiffOn (fun z hz ↦ rotation_maps_compl hz.1)
    have he : (fun y ↦ (psi w (phaseProject h) y).re) =ᶠ[𝓝 x] circleAverage F := by
      filter_upwards [hU.mem_nhds hxU] with y hy
      exact phaseProject_average hw hh.continuous (mem_compl_singleton_iff.mp hy)
    rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
    refine circleAverage_jet hU hF hxU (fun t ↦ ?_)
    change ‖iteratedFDeriv ℝ j (fun y ↦ g (planeRotation (-t) y)) x‖ ≤ _
    rw [rotation_jet]
    simpa only [(planeRotation (-t)).norm_map] using ho.phase j hj (planeRotation (-t) x) (by simpa using hx)
  · intro j hj x hx
    have he : (fun y ↦ (psi w (phaseProject h) y).im) = (0 : ℝ² → ℝ) := by
      funext y
      rw [phaseProject_psi_algebra,Complex.ofReal_im,Pi.zero_apply]
    rw [he,iteratedFDeriv_zero,Pi.zero_apply,norm_zero]
    positivity

theorem phaseMean_sub {w : ℝ → ℝ} (hw : IsVortexProfile w) {h k : ℝ² → ℂ}
    (hh : Continuous h) (hk : Continuous k) {r : ℝ} (hr : 0 < r) :
    phaseMean w (h-k) r = phaseMean w h r - phaseMean w k r := by
  have h₁ := (Complex.continuous_re.comp (hw.toGL.continuous_psi_polar hh hr)).intervalIntegrable
    (μ := volume) 0 (2*π)
  have h₂ := (Complex.continuous_re.comp (hw.toGL.continuous_psi_polar hk hr)).intervalIntegrable
    (μ := volume) 0 (2*π)
  have he (θ : ℝ) : (psi w (h-k) (polar r θ)).re =
      (psi w h (polar r θ)).re - (psi w k (polar r θ)).re := by
    simp only [psi,Pi.sub_apply,sub_div,Complex.sub_re]
  change IntervalIntegrable (fun θ ↦ (psi w h (polar r θ)).re) volume 0 (2*π) at h₁
  change IntervalIntegrable (fun θ ↦ (psi w k (polar r θ)).re) volume 0 (2*π) at h₂
  simp only [phaseMean,he]
  rw [intervalIntegral.integral_sub h₁ h₂,mul_sub]


theorem phaseMean_phaseProject {w : ℝ → ℝ} (hw : IsVortexProfile w) {h : ℝ² → ℂ}
    (hh : Continuous h) {r : ℝ} (hr : 0 < r) : phaseMean w (phaseProject h) r = phaseMean w h r := by
  have hval (t : ℝ) : (psi w (phaseProject h) (polar r t)).re = phaseMean w h r := by
    have hn := EuclideanSpace.norm_polar_of_pos hr t
    rw [phaseProject_psi hw hh (norm_pos_iff.mp (hn.symm ▸ hr)),Complex.ofReal_re,hn]
  simp only [phaseMean,hval,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  field_simp [Real.pi_ne_zero]

end Matching

/-- Projection onto the circle mean of the real phase quotient. -/
theorem exists_phaseMean_projection {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ Q : planarSource →ₗ[ℝ] planarSource, ∀ h : planarSource,
      (∀ y ≠ 0, (Q h : ℝ² → ℂ) y = Complex.I * GLSolvability.vortex w y * (phaseMean w h ‖y‖ : ℂ)) ∧
      SatisfiesOrthogonality w (Q h) ∧ (∀ r > 0, phaseMean w (h - Q h : planarSource) r = 0) ∧
      ∀ (n : ℕ) (A a b c : ℝ), HasOrder w n A a b 0 h → HasOrder w n A a c 0 (Q h) := by
  let Q := Matching.phaseProjectLinear
  refine ⟨Q,fun h ↦ ⟨fun y hy ↦ Matching.phaseProject_value hw (PlanarSource.smooth h).continuous hy,
    Matching.phaseProject_orthogonal hw h,fun r hr ↦ ?_,fun n A a b c ho ↦
      Matching.phaseProject_order hw (PlanarSource.smooth h) ho⟩⟩
  have hs := (PlanarSource.smooth h).continuous
  change phaseMean w ((h : ℝ² → ℂ) - Matching.phaseProject h) r = 0
  rw [Matching.phaseMean_sub hw hs (Matching.phaseProject_smooth (PlanarSource.smooth h)).continuous hr,
    Matching.phaseMean_phaseProject hw hs hr,sub_self]


end GPFilament

end
