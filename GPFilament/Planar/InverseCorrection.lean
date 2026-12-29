/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.InverseLow
import GPFilament.Planar.InverseKernelWeights
import GPFilament.Planar.InverseLocal
import all GPFilament.Planar.ModeGreen
import all GPFilament.Planar.Radial
import GLSolvability.Proof.Kernel

/-! # The finite-rank correction of the low-growth inverse -/

@[expose] public section

open MeasureTheory Set Filter Function Metric
open scoped ContDiff Topology InnerProductSpace

set_option autoImplicit false

noncomputable section

namespace GPFilament

open GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The real pairing of a locally integrable density with a smooth compact source. -/
def sourcePairing (κ : ℝ² → ℂ) (hκ : LocallyIntegrable κ) : planarSource →ₗ[ℝ] ℝ where
  toFun h := ∫ x, ⟪κ x, (h : ℝ² → ℂ) x⟫_ℝ
  map_add' h k := by
    change (∫ x, ⟪κ x, (h : ℝ² → ℂ) x + (k : ℝ² → ℂ) x⟫_ℝ) = _
    simp only [inner_add_right]
    exact integral_add
      (integrable_inner_of_compactSupport hκ (PlanarSource.smooth h).continuous (PlanarSource.compact h))
      (integrable_inner_of_compactSupport hκ (PlanarSource.smooth k).continuous (PlanarSource.compact k))
  map_smul' c h := by
    change (∫ x, ⟪κ x, c • (h : ℝ² → ℂ) x⟫_ℝ) = _
    simp only [real_inner_smul_right, integral_const_mul, RingHom.id_apply, smul_eq_mul]

theorem sourcePairing_growthDensity_radial {w : ℝ → ℝ} (hw : IsVortexProfile w) {k : ℕ} (hk : k ≠ 0)
    (l : ModeType) (z : ℝ → ℝ²) (hκ : LocallyIntegrable (growthDensity w k l z)) (h : planarSource)
    {g : ℝ → ℝ} (hg : ∀ x, (h : ℝ² → ℂ) x = phaseField w x * (Complex.I * g ‖x‖)) :
    sourcePairing (growthDensity w k l z) hκ h = 0 := by
  change (∫ x, ⟪growthDensity w k l z x, (h : ℝ² → ℂ) x⟫_ℝ) = 0
  rw [integral_growthDensity hw k l (PlanarSource.smooth h).continuous
    (integrable_inner_of_compactSupport hκ (PlanarSource.smooth h).continuous (PlanarSource.compact h))]
  unfold growthCoeff
  refine (setIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0) fun r hr => ?_).trans (by simp)
  have hr₀ : 0 < r := zero_lt_one.trans (mem_Ioi.mp hr)
  have hmode : modeCoeff (psi w h) k l r = 0 := by
    have ht (t : ℝ) : psi w h (EuclideanSpace.polar r t) = Complex.I * g r := by
      have hn := EuclideanSpace.norm_polar_of_pos hr₀ t
      have hx : EuclideanSpace.polar r t ≠ 0 := norm_pos_iff.mp (by rw [hn]; exact hr₀)
      rw [psi_of_imaginary_radial hw hg hx, hn]
    exact modeCoeff_const ht (by omega) l
  simp [hmode]

theorem PlanarNormalized.imaginary_radial {w : ℝ → ℝ} {u : ℝ² → ℂ} {g : ℝ → ℝ}
    (hu : ∀ x, u x = phaseField w x * (Complex.I * g ‖x‖)) : PlanarNormalized w u := by
  refine ⟨by rw [hu]; simp [phaseField, GLSolvability.vortex], ?_⟩
  have he x : ⟪u x, phaseField w x⟫_ℝ = 0 := by
    rw [hu]
    simp [Complex.inner, Complex.mul_re, Complex.mul_im]
    ring
  simp [phaseMoment, he]

theorem normalizedLowInverse_radial {w : ℝ → ℝ} (hw : IsVortexProfile w) (q : ℝ) (m : ℕ) :
    ∃ C : ℝ, ∀ (h : planarSource) (g : ℝ → ℝ) (A : ℝ),
      (∀ y, (h : ℝ² → ℂ) y = phaseField w y * (Complex.I * g ‖y‖)) →
      HasOrder w (4 * m + 20) A 0 q 0 h → HasOrder w m (C * A) 0 q 0 (normalizedLowInverse hw h) ∧
        ∃ g' : ℝ → ℝ, ∀ y, normalizedLowInverse hw h y = phaseField w y * (Complex.I * g' ‖y‖) := by
  obtain ⟨C, hC⟩ := radial_green hw q m
  refine ⟨C, fun h g A hg ho => ?_⟩
  obtain ⟨φ, g', hφ, hL, hl, hf, horder⟩ :=
    hC (PlanarSource.smooth h) (PlanarSource.compact h) hg ho
  have hφ' : IsNormalizedLowSolution w h φ := ⟨hφ, hL, hl, PlanarNormalized.imaginary_radial hf⟩
  rw [(normalizedLowInverse_spec hw h).unique hw hφ']
  exact ⟨horder, g', hf⟩

private def kernelLinear (w : ℝ → ℝ) : (ℝ × ℝ²) →ₗ[ℝ] (ℝ² → ℂ) where
  toFun ab := kernelField w ab.1 ab.2
  map_add' x y := by
    ext z
    simp [kernelField, add_mul, add_assoc, add_left_comm, add_comm]
  map_smul' c x := by
    funext z
    simp [kernelField, Complex.real_smul, mul_assoc]

private theorem contDiff_sum_fields {ι : Type*} [Fintype ι] {u : ι → ℝ² → ℂ}
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) : ContDiff ℝ ∞ (∑ i, u i) := by
  have h : (∑ i, u i) = fun x => ∑ i, u i x := by ext x; simp
  rw [h]
  exact ContDiff.sum fun i _ => hu i

private theorem normalized_sum_fields {ι : Type*} [Fintype ι] {w : ℝ → ℝ} (hw : IsVortexProfile w)
    {u : ι → ℝ² → ℂ} (hu : ∀ i, Continuous (u i)) (hn : ∀ i, PlanarNormalized w (u i)) :
    PlanarNormalized w (∑ i, u i) := by
  classical
  have h (s : Finset ι) : Continuous (∑ i ∈ s, u i) ∧ PlanarNormalized w (∑ i ∈ s, u i) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨by simp; exact continuous_const, by simp [PlanarNormalized, phaseMoment]⟩
    | insert i s hi hs =>
      rw [Finset.sum_insert hi]
      exact ⟨(hu i).add hs.1, (hn i).add hw (hu i) hs.1 hs.2⟩
  exact (h Finset.univ).2

private theorem sourcePairing_bound {κ : ℝ² → ℂ} (hκ : LocallyIntegrable κ) (R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (h : planarSource) (A : ℝ), 0 ≤ A →
      (∀ x : ℝ², R ≤ ‖x‖ → (h : ℝ² → ℂ) x = 0) →
      (∀ x, ‖(h : ℝ² → ℂ) x‖ ≤ A) → ‖sourcePairing κ hκ h‖ ≤ B * A := by
  let V := closedBall (0 : ℝ²) R
  let B := ∫ x in V, ‖κ x‖
  refine ⟨B, integral_nonneg (fun _ => norm_nonneg _), fun h A hA hR hh => ?_⟩
  have hi : IntegrableOn (fun x => ‖κ x‖) V := (hκ.integrableOn_isCompact (isCompact_closedBall _ _)).norm
  have he : (∫ x, ⟪κ x, (h : ℝ² → ℂ) x⟫_ℝ) = ∫ x in V, ⟪κ x, (h : ℝ² → ℂ) x⟫_ℝ := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero (s := V) (fun x hx => ?_)).symm
    rw [hR x (le_of_not_ge (fun hx' => hx (mem_closedBall_zero_iff.mpr hx'))), inner_zero_right]
  change ‖∫ x, ⟪κ x, (h : ℝ² → ℂ) x⟫_ℝ‖ ≤ B * A
  rw [he]
  change ‖∫ x in V, _‖ ≤ (∫ x in V, ‖κ x‖) * A
  rw [← integral_mul_const]
  exact norm_integral_le_of_norm_le (hi.mul_const A) (ae_restrict_of_forall_mem measurableSet_closedBall
    fun x _ => (norm_inner_le_norm (𝕜 := ℝ) (κ x) ((h : ℝ² → ℂ) x)).trans (mul_le_mul_of_nonneg_left (hh x) (norm_nonneg _)))

/-- The normalized and corrected planar inverse, with its polynomial and radial bounds. -/
theorem exists_corrected_inverse {w : ℝ → ℝ} (hw : IsVortexProfile w) (p : ℕ) :
    ∃ K : planarSource →ₗ[ℝ] (ℝ² → ℂ),
      (∀ h, ContDiff ℝ ∞ (K h) ∧ (∀ x, linearizedOp w (K h) x = (h : ℝ² → ℂ) x) ∧
        PlanarNormalized w (K h)) ∧
      (∀ q : ℝ, q ≤ p → ∀ m : ℕ, ∃ C : ℝ, ∀ (h : planarSource) (A : ℝ),
        HasOrder w (4 * m + 20) A (p - 2) q 0 h → (1 ≤ p ∨ SatisfiesOrthogonality w h) →
        HasOrder w m (C * A) p (max q (p - 2)) 2 (K h)) ∧
      (∀ (h : planarSource) (g : ℝ → ℝ),
        (∀ x, (h : ℝ² → ℂ) x = phaseField w x * (Complex.I * g ‖x‖)) → K h = normalizedLowInverse hw h) ∧
      (∀ (R S : ℝ) (m : ℕ), ∃ B : ℝ, 0 ≤ B ∧ ∀ (h : planarSource) (A : ℝ), 0 ≤ A →
        (∀ x : ℝ², R ≤ ‖x‖ → (h : ℝ² → ℂ) x = 0) →
        (∀ j ≤ m, ∀ x, ‖iteratedFDeriv ℝ j (h : ℝ² → ℂ) x‖ ≤ A) →
        ∀ j ≤ m, ∀ x, ‖x‖ ≤ S → ‖iteratedFDeriv ℝ j (K h) x‖ ≤ B * A) := by
  classical
  obtain ⟨z, z', Z, κ, hz, hfields⟩ := exists_indexed_growth_corrections hw p
  let I := Fin (p - 1) × Fin 2
  have hZ (i : I) := (hfields i).1
  have hL (i : I) := (hfields i).2.1
  have hκ (i : I) := (hfields i).2.2.1
  have hZd (i : I) := (hfields i).2.2.2.1
  have hκd (i : I) := (hfields i).2.2.2.2
  choose a b hab using fun i : I => exists_normalizing_kernel hw (hZ i).continuous
  let Z₀ (i : I) := Z i - kernelField w (a i) (b i)
  have hZ₀ (i : I) : ContDiff ℝ ∞ (Z₀ i) := (hZ i).sub (contDiff_kernelField hw _ _)
  have hL₀ (i : I) (x : ℝ²) : linearizedOp w (Z₀ i) x = 0 := by
    change linearizedOp w (Z i - kernelField w (a i) (b i)) x = 0
    rw [linearizedOp_sub_of_smooth (hZ i) (contDiff_kernelField hw _ _), hL, linearizedOp_kernelField hw, sub_zero]
  let c (i : I) := sourcePairing (κ i) (hκ i)
  let K := normalizedLowInverse hw - ∑ i, (c i).smulRight (Z₀ i)
  have hK (h : planarSource) : K h = normalizedLowInverse hw h - ∑ i, (c i h) • Z₀ i := by
    simp [K, LinearMap.smulRight_apply, LinearMap.sum_apply]
  have hs (h : planarSource) : ContDiff ℝ ∞ (∑ i, (c i h) • Z₀ i) :=
    contDiff_sum_fields fun i => by
      change ContDiff ℝ ∞ (fun x => (c i h) • Z₀ i x)
      exact (hZ₀ i).const_smul (c i h)
  have hn (h : planarSource) : PlanarNormalized w (K h) := by
    rw [hK]
    exact (normalizedLowInverse_spec hw h).2.2.2.sub hw
      (normalizedLowInverse_spec hw h).1.continuous (hs h).continuous
      (normalized_sum_fields hw (fun i => ((hZ₀ i).const_smul (c i h)).continuous) fun i => (hab i).smul _)
  have hspec (h : planarSource) : ContDiff ℝ ∞ (K h) ∧
      (∀ x, linearizedOp w (K h) x = (h : ℝ² → ℂ) x) ∧ PlanarNormalized w (K h) := by
    have hh := normalizedLowInverse_spec hw h
    refine ⟨by rw [hK]; exact hh.1.sub (hs h), fun x => ?_, hn h⟩
    rw [hK, linearizedOp_sub_of_smooth hh.1 (hs h), hh.2.1]
    have hsum : (∑ i, (c i h) • Z₀ i) = fun x => ∑ i, c i h • Z₀ i x := by ext x; simp
    rw [hsum, linearizedOp_homogeneous_sum_eq_zero hZ₀ hL₀, sub_zero]
  refine ⟨K, hspec, ?_, ?_, ?_⟩
  · intro q hq m
    obtain ⟨B, hB, hblocks⟩ := exists_corrected_block_bound hw hz hZ hκ hZd hκd hq (4 * m + 20)
    obtain ⟨D, _, horder⟩ := exists_hasOrder_of_blocks hw hq m
    obtain ⟨E, _, hnormalize⟩ := exists_normalization_order_bound hw m (Nat.cast_nonneg p)
      ((show (-3 : ℝ) ≤ p - 2 by have := Nat.cast_nonneg (α := ℝ) p; linarith).trans (le_max_right q _))
    let S := max 1 B
    refine ⟨E * (D * S), fun h A ho hp => ?_⟩
    have hA := (norm_nonneg _).trans (ho.core 0 (Nat.zero_le _) 0 (by norm_num))
    have hh := normalizedLowInverse_spec hw h
    obtain ⟨d, b₁, b₂, hb⟩ := hblocks (PlanarSource.smooth h) (PlanarSource.compact h) ho hp hh.1 hh.2.1 hh.2.2.1
    let e : ℝ² := b₁ • EuclideanSpace.single 1 1 - b₂ • EuclideanSpace.single 0 1
    let M := ∑ i, (c i h) • Z i
    let u := normalizedLowInverse hw h - M - kernelField w d e
    have hM : ContDiff ℝ ∞ M := contDiff_sum_fields fun i => by
      change ContDiff ℝ ∞ (fun x => (c i h) • Z i x)
      exact (hZ i).const_smul (c i h)
    have hu₀ : ContDiff ℝ ∞ (normalizedLowInverse hw h - M) := hh.1.sub hM
    have hu : ContDiff ℝ ∞ u := hu₀.sub (contDiff_kernelField hw d e)
    have hMu : ∀ x, linearizedOp w M x = 0 := by
      have he : M = fun x => ∑ i, (c i h) • Z i x := by ext x; simp [M]
      rw [he]
      exact linearizedOp_homogeneous_sum_eq_zero hZ hL _
    have hLu (x : ℝ²) : linearizedOp w u x = (h : ℝ² → ℂ) x := by
      change linearizedOp w (normalizedLowInverse hw h - M - kernelField w d e) x = _
      rw [linearizedOp_sub_of_smooth hu₀ (contDiff_kernelField hw d e),
        linearizedOp_sub_of_smooth hh.1 hM, hh.2.1, hMu, linearizedOp_kernelField hw, sub_zero, sub_zero]
    have hue : (fun x => normalizedLowInverse hw h x -
        ∑ i, (∫ y, ⟪κ i y, (h : ℝ² → ℂ) y⟫_ℝ) • Z i x - kernelField w d e x) = u := by
      funext x
      simp only [u, M, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply]
      rfl
    have hbound k l r (hr : 0 < r) := hb k l r hr
    have hraw := horder (PlanarSource.smooth h) hu hLu (ho.mono le_rfl (le_mul_of_one_le_left hA (le_max_left 1 B)))
      (fun k l r hr => ?_)
    let v : ℝ × ℝ² := -(d, e) - ∑ i, c i h • (a i, b i)
    have heq : u - kernelField w v.1 v.2 = K h := by
      change u - kernelLinear w v = K h
      rw [hK, show kernelLinear w v = -(kernelField w d e) - ∑ i, c i h • kernelField w (a i) (b i) by
        simp only [v, map_sub, map_neg, map_sum, map_smul]
        rfl]
      simp only [u, M, Z₀, smul_sub, Finset.sum_sub_distrib]
      abel
    have hn' : PlanarNormalized w (u - kernelField w v.1 v.2) := heq ▸ hn h
    have hnorm := hnormalize hu hraw hn'
    simpa only [heq, mul_assoc] using hnorm
    · have h := hbound k l r hr
      dsimp only at h
      have hue' := hue
      dsimp only [e] at hue'
      rw [hue'] at h
      have hB' : B * A ≤ S * A := mul_le_mul_of_nonneg_right (le_max_right 1 B) hA
      have hmono (t : ℝ) :
          B * A / (max 1 (k : ℝ)) ^ (4 * m + 20) * (1 + k) * modeWeight t r ≤
          S * A / (max 1 (k : ℝ)) ^ (4 * m + 20) * (1 + k) * modeWeight t r := by
        have hW : 0 ≤ modeWeight t r := by unfold modeWeight; positivity
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hB' (by positivity)) (by positivity)) hW
      exact ⟨h.1.trans (hmono _), h.2.trans (hmono _)⟩
  · intro h g hg
    have hc (i : I) : c i h = 0 := by
      change (∫ x, ⟪κ i x, (h : ℝ² → ℂ) x⟫_ℝ) = 0
      rw [hκd i]
      exact sourcePairing_growthDensity_radial hw (by omega) _ _ (hκd i ▸ hκ i) h hg
    rw [hK]
    simp [hc]
  · intro R S m
    let T := S + m
    obtain ⟨D, hD, hl⟩ := exists_normalizedLowInverse_bound hw R T
    obtain ⟨E, hE, hderiv⟩ := exists_core_derivative_bound (contDiff_linearizedPotential hw) m S
    choose B hB hb using fun i : I => sourcePairing_bound (hκ i) R
    have hex (i : I) := (isCompact_closedBall (0 : ℝ²) T).exists_bound_of_continuousOn (hZ₀ i).continuous.continuousOn
    choose C hc using hex
    let J := D + ∑ i, B i * max (C i) 0
    have hJ : 0 ≤ J := add_nonneg hD (Finset.sum_nonneg fun i _ => mul_nonneg (hB i) (le_max_right ..))
    let P := max J 1
    have hP : 0 ≤ P := zero_le_one.trans (le_max_right ..)
    refine ⟨E * P, by positivity, fun h A hA hR hh => ?_⟩
    have hh₀ (x : ℝ²) : ‖(h : ℝ² → ℂ) x‖ ≤ A := by simpa using hh 0 (Nat.zero_le _) x
    have hpoint (x : ℝ²) (hx : ‖x‖ ≤ T) : ‖K h x‖ ≤ P * A := by
      rw [hK, Pi.sub_apply, Finset.sum_apply]
      refine (norm_sub_le ..).trans ((add_le_add (hl h A hA hR hh₀ x hx)
        (show _ ≤ (∑ i, B i * max (C i) 0) * A from ?_)).trans ?_)
      · refine (norm_sum_le _ _).trans ?_
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum (fun i _ => by
          rw [Pi.smul_apply, norm_smul]
          calc
            _ ≤ (B i * A) * max (C i) 0 := mul_le_mul (hb i h A hA hR hh₀)
              ((hc i x (mem_closedBall_zero_iff.mpr hx)).trans (le_max_left ..)) (norm_nonneg _) (mul_nonneg (hB i) hA)
            _ = _ := by ring)
      · rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (le_max_left ..) hA
    have hk := hspec h
    have hest := hderiv (mul_nonneg hP hA) hk.1 (PlanarSource.smooth h)
      (fun x => (linearizedOp_eq (K h) x).symm.trans (hk.2.1 x)) hpoint
      (fun j hj x _ => (hh j hj x).trans (le_mul_of_one_le_left hA (le_max_right ..)))
    simpa only [mul_assoc] using hest

end GPFilament
