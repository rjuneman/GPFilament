/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.Core
public import GPFilament.Planar.Higher
public import GLSolvability.Proof.Fourier.Lift
import GLSolvability.Proof.HigherModes.ModeTwo
import GLSolvability.Proof.HigherModes.Symplectic
import GLSolvability.Preliminaries.MeasureTheory.Integral.EuclideanPolar

/-! # The finite-rank corrections of the planar inverse -/

@[expose] public section

open MeasureTheory Set Asymptotics Filter Function GLSolvability
open scoped ContDiff Topology InnerProductSpace Interval NNReal

set_option autoImplicit false

noncomputable section

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The change of sign which identifies the two real types of a Fourier block. -/
def modeOrientation : ModeType → ℝ² →L[ℝ] ℝ²
  | .one => ContinuousLinearMap.id ℝ ℝ²
  | .two => signFlip

theorem norm_modeOrientation (l : ModeType) (v : ℝ²) : ‖modeOrientation l v‖ = ‖v‖ := by
  cases l
  · rfl
  · exact norm_signFlip v

theorem modeOrientation_solution {w : ℝ → ℝ} {k : ℕ} {u u' f : ℝ → ℝ²}
    (hu : IsModeSolution w k 1 (Ioi 0) f u u') (l : ModeType) :
    IsModeSolution w k l.sign (Ioi 0) (modeOrientation l ∘ f)
      (modeOrientation l ∘ u) (modeOrientation l ∘ u') := by
  cases l
  · exact hu
  · rw [isModeSolution_two_iff]
    simpa [ModeType.sign, modeOrientation, Function.comp_apply, signFlip_signFlip] using hu

@[simp] theorem modeOrientation_modeOrientation (l : ModeType) (v : ℝ²) :
    modeOrientation l (modeOrientation l v) = v := by
  cases l
  · rfl
  · exact signFlip_signFlip v

theorem abs_modeOrientation_apply (l : ModeType) (v : ℝ²) (j : Fin 2) :
    |modeOrientation l v j| = |v j| := by
  cases l
  · rfl
  · exact abs_signFlip_apply v j

theorem inner_modeOrientation (l : ModeType) (v u : ℝ²) :
    ⟪modeOrientation l v, u⟫_ℝ = ⟪v, modeOrientation l u⟫_ℝ := by
  cases l
  · rfl
  · change ⟪signFlip v, u⟫_ℝ = ⟪v, signFlip u⟫_ℝ
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [signFlip_apply, star_trivial]
    change (u 0 * v 0 + u 1 * -(v 1)) = (u 0 * v 0 + -(u 1) * v 1)
    ring

/-- A homogeneous radial mode which is bounded at zero lifts to a smooth planar field. -/
theorem exists_homogeneous_lift {w : ℝ → ℝ} (hw : IsVortexProfile w) {k : ℕ} {l : ModeType}
    {u u' : ℝ → ℝ²} (hu : IsModeSolution w k l.sign (Ioi 0) 0 u u')
    (hb : u =O[𝓝[>] 0] fun _ => (1 : ℝ)) :
    ∃ Z : ℝ² → ℂ, ContDiff ℝ ∞ Z ∧ (∀ x, linearizedOp w Z x = 0) ∧
      ∀ x : ℝ², x ≠ 0 → psi w Z x = modeLift k l u x := by
  have hh : LocallyHolder (0 : ℝ² → ℂ) := by
    refine ⟨1 / 2, by norm_num, by norm_num, fun _ _ => ?_⟩
    exact ⟨0, by simp [HolderOnWith]⟩
  have hf : ∀ r ∈ Ioi (0 : ℝ), ∀ θ, psi w 0 (EuclideanSpace.polar r θ) = modeProfile k l (0 : ℝ²) θ := by
    intro r _ θ
    cases l <;> simp [psi, modeProfile]
  obtain ⟨Z, hZ, hL, hψ⟩ := hw.toGL.exists_solution_of_isModeSolution hh
    (continuousOn_const (c := (0 : ℝ²))) hf hu hb
  exact ⟨Z, contDiff_of_linearizedOp hw hZ contDiff_const hL, hL, hψ⟩

/-- The algebraically growing member of a higher-mode basis has a smooth homogeneous lift. -/
theorem exists_growth_field {w : ℝ → ℝ} (hw : IsVortexProfile w) {k : ℕ} (hk : 2 ≤ k)
    {z z' : Fin 4 → ℝ → ℝ²} (hz : IsHighModeBasis w k z z') (l : ModeType) :
    ∃ Z : ℝ² → ℂ, ContDiff ℝ ∞ Z ∧ (∀ x, linearizedOp w Z x = 0) ∧
      ∀ x : ℝ², x ≠ 0 → psi w Z x = modeLift k l (modeOrientation l ∘ z 1) x := by
  have hu := modeOrientation_solution (hz.1 1) l
  have hzero : (modeOrientation l ∘ (0 : ℝ → ℝ²)) = 0 := by ext r i; simp
  rw [hzero] at hu
  refine exists_homogeneous_lift hw hu ?_
  obtain ⟨C, h0, hfar⟩ := hz.2.2
  have hC : 0 ≤ C := by
    have h := (abs_nonneg _).trans ((hfar 1 (by norm_num)).2.1.1)
    simpa using h
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with r hr
  rw [Function.comp_apply, norm_modeOrientation, norm_one, mul_one]
  have hpow : r ^ ((k : ℤ) - 2) ≤ 1 :=
    zpow_le_one₀ hr.1 (hr.2.le.trans (by norm_num)) (by omega)
  exact ((h0 r ⟨hr.1, hr.2.le⟩).2.1.1).trans (mul_le_of_le_one_right hC hpow)

/-- The exterior lift of the decaying partner, normalized for real Fourier coefficients. -/
def growthDensity (w : ℝ → ℝ) (k : ℕ) (l : ModeType) (z : ℝ → ℝ²) : ℝ² → ℂ :=
  {x : ℝ² | 1 < ‖x‖}.indicator
    (fun x => (Real.pi⁻¹ : ℝ) • (Complex.I * GLSolvability.vortex w x * modeLift k l z x))

theorem growthDensity_locallyIntegrable {w : ℝ → ℝ} (hw : IsVortexProfile w) (k : ℕ) (l : ModeType)
    {z : ℝ → ℝ²} (hz : ContinuousOn z (Ioi 0)) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ r, 1 < r → ‖z r‖ ≤ M) : LocallyIntegrable (growthDensity w k l z) := by
  let s := {x : ℝ² | 1 < ‖x‖}
  have hs : IsOpen s := isOpen_lt continuous_const continuous_norm
  have hφ : ContinuousOn (fun x => Complex.I * GLSolvability.vortex w x * modeLift k l z x) s := by
    refine (continuousOn_const.mul hw.toGL.contDiff_vortex.continuous.continuousOn).mul ?_
    exact (continuousOn_modeLift k l subset_rfl hz).mono
      (fun x hx => zero_lt_one.trans (show 1 < ‖x‖ from hx))
  have hm : AEStronglyMeasurable (growthDensity w k l z) volume :=
    (aestronglyMeasurable_indicator_iff hs.measurableSet).mpr
      ((hφ.const_smul (Real.pi⁻¹ : ℝ)).aestronglyMeasurable hs.measurableSet)
  refine (locallyIntegrable_const (Real.pi⁻¹ * M) (μ := volume)).mono hm (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) hM)]
  by_cases hx : x ∈ s
  · have hx₀ : 0 < ‖x‖ := zero_lt_one.trans hx
    have hW : ‖GLSolvability.vortex w x‖ ≤ 1 := by
      rw [hw.toGL.norm_vortex_eq (norm_pos_iff.mp hx₀)]
      exact (hw.lt_one hx₀).le
    rw [growthDensity, indicator_of_mem hx, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr Real.pi_pos.le),
      norm_mul, norm_mul, Complex.norm_I, one_mul]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (norm_nonneg _) hW).trans ((norm_modeLift_le k l z x).trans (hb _ hx)))
      (inv_nonneg.mpr Real.pi_pos.le)
  · rw [growthDensity, indicator_of_notMem hx, norm_zero]
    positivity

private theorem complex_real_inner_mul_mul (c a b : ℂ) :
    ⟪c * a, c * b⟫_ℝ = ‖c‖ ^ 2 * ⟪a, b⟫_ℝ := by
  rw [Complex.inner, Complex.inner, map_mul]
  have he : c * b * (starRingEnd ℂ c * starRingEnd ℂ a) =
      (c * starRingEnd ℂ c) * (b * starRingEnd ℂ a) := by ring
  rw [he, Complex.mul_conj, Complex.re_ofReal_mul, Complex.normSq_eq_norm_sq]

private theorem integral_inner_modeProfile {q : ℝ² → ℂ} {r : ℝ}
    (hq : Continuous (fun t => q (EuclideanSpace.polar r t))) (k : ℕ) (l : ModeType) (z : ℝ²) :
    Real.pi⁻¹ * (∫ t in -Real.pi..Real.pi, ⟪modeProfile k l z t, q (EuclideanSpace.polar r t)⟫_ℝ) =
      ⟪modeCoeff q k l r, z⟫_ℝ := by
  have hre : Continuous (fun t => (q (EuclideanSpace.polar r t)).re) := Complex.continuous_re.comp hq
  have him : Continuous (fun t => (q (EuclideanSpace.polar r t)).im) := Complex.continuous_im.comp hq
  have hcos : Continuous (fun t : ℝ => Real.cos ((k : ℝ) * t)) := by fun_prop
  have hsin : Continuous (fun t : ℝ => Real.sin ((k : ℝ) * t)) := by fun_prop
  have hsplit {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) :
      (∫ t in -Real.pi..Real.pi, z 0 * a t + z 1 * b t) =
        z 0 * (∫ t in -Real.pi..Real.pi, a t) + z 1 * (∫ t in -Real.pi..Real.pi, b t) := by
    rw [intervalIntegral.integral_add
      (show IntervalIntegrable (fun t => z 0 * a t) volume (-Real.pi) Real.pi from
        (ha.intervalIntegrable ..).const_mul _)
      (show IntervalIntegrable (fun t => z 1 * b t) volume (-Real.pi) Real.pi from
        (hb.intervalIntegrable ..).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  cases l
  · have he t :
        ⟪modeProfile k .one z t, q (EuclideanSpace.polar r t)⟫_ℝ =
          z 0 * ((q (EuclideanSpace.polar r t)).re * Real.cos (k * t)) +
          z 1 * ((q (EuclideanSpace.polar r t)).im * Real.sin (k * t)) := by
      simp only [Complex.inner, modeProfile, Complex.mul_re, Complex.mul_im, Complex.conj_re,
        Complex.conj_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    simp_rw [he]
    rw [hsplit (a := fun t => (q (EuclideanSpace.polar r t)).re * Real.cos (k * t))
      (b := fun t => (q (EuclideanSpace.polar r t)).im * Real.sin (k * t)) (hre.mul hcos) (him.mul hsin),
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [modeCoeff]
    ring
  · have he t :
        ⟪modeProfile k .two z t, q (EuclideanSpace.polar r t)⟫_ℝ =
          z 0 * ((q (EuclideanSpace.polar r t)).re * Real.sin (k * t)) +
          z 1 * ((q (EuclideanSpace.polar r t)).im * Real.cos (k * t)) := by
      simp only [Complex.inner, modeProfile, Complex.mul_re, Complex.mul_im, Complex.conj_re,
        Complex.conj_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    simp_rw [he]
    rw [hsplit (a := fun t => (q (EuclideanSpace.polar r t)).re * Real.sin (k * t))
      (b := fun t => (q (EuclideanSpace.polar r t)).im * Real.cos (k * t)) (hre.mul hsin) (him.mul hcos),
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [modeCoeff]
    ring

/-- The exterior pairing against the lifted decaying mode is its radial Green coefficient. -/
theorem integral_growthDensity {w : ℝ → ℝ} (hw : IsVortexProfile w) (k : ℕ) (l : ModeType)
    {z : ℝ → ℝ²} {h : ℝ² → ℂ} (hh : Continuous h)
    (hi : Integrable (fun x => ⟪growthDensity w k l z x, h x⟫_ℝ)) :
    (∫ x, ⟪growthDensity w k l z x, h x⟫_ℝ) =
      growthCoeff w z (modeCoeff (psi w h) k l) := by
  rw [EuclideanSpace.integral_eq_integral_polar_iterated hi, growthCoeff, ← integral_indicator measurableSet_Ioi,
    ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (.of_forall fun r => ?_)
  by_cases hr : 0 < r
  · rw [indicator_of_mem hr]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le)]
    change (∫ t in -Real.pi..Real.pi, r * ⟪growthDensity w k l z (EuclideanSpace.polar r t),
      h (EuclideanSpace.polar r t)⟫_ℝ) = _
    by_cases hr₁ : 1 < r
    · rw [indicator_of_mem hr₁]
      have hcircle (t : ℝ) : r * ⟪growthDensity w k l z (EuclideanSpace.polar r t),
          h (EuclideanSpace.polar r t)⟫_ℝ =
          (w r ^ 2 * r * Real.pi⁻¹) * ⟪modeProfile k l (z r) t, psi w h (EuclideanSpace.polar r t)⟫_ℝ := by
        let x := EuclideanSpace.polar r t
        have hnorm : ‖x‖ = r := EuclideanSpace.norm_polar_of_pos hr t
        have hx : x ≠ 0 := norm_pos_iff.mp (hnorm ▸ hr)
        have hx' : x ∈ {y : ℝ² | 1 < ‖y‖} := by change 1 < ‖x‖; rwa [hnorm]
        change r * ⟪growthDensity w k l z x, h x⟫_ℝ = _
        have hhh : h x = (Complex.I * GLSolvability.vortex w x) * psi w h x := by
          rw [psi, mul_div_cancel₀ _ (mul_ne_zero Complex.I_ne_zero (hw.toGL.vortex_ne_zero hx))]
        rw [growthDensity, indicator_of_mem hx', real_inner_smul_left, hhh, complex_real_inner_mul_mul,
          norm_mul, Complex.norm_I, one_mul, hw.toGL.norm_vortex_eq hx, hnorm]
        change _ * (_ * (_ * ⟪modeLift k l z (EuclideanSpace.polar r t), _⟫_ℝ)) = _
        rw [modeLift_polar k l z hr t]
        ring
      simp_rw [hcircle]
      rw [intervalIntegral.integral_const_mul, mul_assoc]
      have hq : Continuous (fun t => psi w h (EuclideanSpace.polar r t)) := by
        have hp := EuclideanSpace.continuous_polar_angle r
        refine (hh.comp hp).div (continuous_const.mul (hw.toGL.contDiff_vortex.continuous.comp hp)) ?_
        intro t
        have hx : EuclideanSpace.polar r t ≠ 0 :=
          norm_pos_iff.mp (by rwa [EuclideanSpace.norm_polar_of_pos hr])
        exact mul_ne_zero Complex.I_ne_zero (hw.toGL.vortex_ne_zero hx)
      rw [integral_inner_modeProfile hq k l (z r)]
    · rw [indicator_of_notMem hr₁]
      have hzero t : growthDensity w k l z (EuclideanSpace.polar r t) = 0 := by
        apply indicator_of_notMem
        change ¬1 < ‖EuclideanSpace.polar r t‖
        simpa only [EuclideanSpace.norm_polar_of_pos hr] using hr₁
      simp [hzero]
  · rw [indicator_of_notMem hr, indicator_of_notMem (show r ∉ Ioi (1 : ℝ) from fun h =>
      hr (zero_lt_one.trans h))]

/-- Compact smooth sources pair integrably with the locally integrable correction densities. -/
theorem integrable_inner_of_compactSupport {κ h : ℝ² → ℂ} (hκ : LocallyIntegrable κ)
    (hh : Continuous h) (hhc : HasCompactSupport h) : Integrable (fun x => ⟪κ x, h x⟫_ℝ) := by
  have hκn : LocallyIntegrable (fun x => ‖κ x‖) := fun x => (hκ x).norm
  have hg := hκn.integrable_smul_left_of_hasCompactSupport hh.norm hhc.norm
  refine hg.mono' (continuous_inner.comp_aestronglyMeasurable
    (hκ.aestronglyMeasurable.prodMk hh.aestronglyMeasurable)) (.of_forall fun x => ?_)
  simpa only [smul_eq_mul, mul_comm] using norm_inner_le_norm (𝕜 := ℝ) (κ x) (h x)

end GPFilament
