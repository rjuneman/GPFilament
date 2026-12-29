/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.LeadingProfileTailCutoff

@[expose] public noncomputable section

open MeasureTheory Set Filter Function InnerProductSpace
open scoped Real ContDiff InnerProductSpace Laplacian Topology Matrix

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace LeadingProfile

theorem uncut_remainder_order {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) (k : ℝ²) :
    ∃ B ≥ 0, ∀ R ≥ 8, HasOrder w n B (-3) (-1) 0 (tailRemainder w R k) := by
  obtain ⟨A,hA,hA'⟩ := exists_uniform_remainder_radial hw n
  obtain ⟨D,hD,hD'⟩ := exists_radialPhase_order n
  obtain ⟨K,hK⟩ := coreConstant_bounded hw
  let c (R : ℝ) := coreConstant w R - coreConstant w 8
  let u := tailRemainder w 8 k
  let v (y : ℝ²) := -Complex.I * fderiv ℝ (vortex w) y (rotPlane k)
  have he (R : ℝ) : tailRemainder w R k = u + c R • v := by
    funext y
    simp only [tailRemainder,u, c,v,Pi.add_apply,Pi.smul_apply,Complex.real_smul,leadingSource,
      zero_add,map_smul,Complex.ofReal_sub]
    ring
  have hc (R : ℝ) (hR : 8 ≤ R) : |c R| ≤ 2*K := by
    exact (abs_sub ..).trans ((add_le_add (hK R (by linarith)) (hK 8 (by norm_num))).trans_eq (by ring))
  have hu : ContDiff ℝ ∞ u := tailRemainder_smooth hw 8 k
  have hv : ContDiff ℝ ∞ v := contDiff_const.mul
    ((hw.contDiff_vortex.fderiv_right (by simp)).clm_apply contDiff_const)
  let U : Set ℝ² := {0}ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  let S := Metric.closedBall (0:ℝ²) 3 ∩ {y : ℝ² | 1 ≤ ‖y‖}
  have hS : IsCompact S := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hSU : S ⊆ U := fun _ hy ↦
    mem_compl_singleton_iff.mpr (norm_pos_iff.mp (zero_lt_one.trans_le hy.2))
  obtain ⟨B,hB,hB'⟩ := affine_jets_on_compact (isCompact_closedBall (0:ℝ²) 5) isOpen_univ
    (subset_univ _) hu.contDiffOn hv.contDiffOn n (2*K)
  have hsmall (p : ℂ →L[ℝ] ℝ) (hp : ∀ (c : ℝ) z, p ((c:ℂ)*z) = c*p z) :
      ∃ E ≥ 0, ∀ R ≥ 8, ∀ j ≤ n, ∀ y : ℝ², 1 ≤ ‖y‖ → ‖y‖ ≤ 3 →
        ‖iteratedFDeriv ℝ j (fun z ↦ p (GLSolvability.psi w (tailRemainder w R k) z)) y‖ ≤ E := by
    have hu' := p.contDiff.comp_contDiffOn (contDiffOn_psi_smooth hw hu)
    have hv' := p.contDiff.comp_contDiffOn (contDiffOn_psi_smooth hw hv)
    obtain ⟨E,hE,hE'⟩ := affine_jets_on_compact hS hU hSU hu' hv' n (2*K)
    refine ⟨E,hE,fun R hR j hj y hy hy' ↦ ?_⟩
    have H : (fun z ↦ p (GLSolvability.psi w (tailRemainder w R k) z)) =
        (fun z ↦ p (GLSolvability.psi w u z)) + c R • fun z ↦ p (GLSolvability.psi w v z) := by
      funext z
      simp only [he,GLSolvability.psi, Pi.add_apply, Pi.smul_apply, add_div,Complex.real_smul,
        mul_div_assoc,map_add,hp,smul_eq_mul]
    rw [H]
    exact hE' (hc R hR) j hj y ⟨Metric.mem_closedBall.mpr (by simpa using hy'),hy⟩
  obtain ⟨E,hE,hE'⟩ := hsmall Complex.reCLM (fun c z ↦ by simp [Complex.mul_re])
  obtain ⟨F,hF,hF'⟩ := hsmall Complex.imCLM (fun c z ↦ by simp [Complex.mul_im])
  let P := B + (E+F)*3^((3:ℝ)+n) + D*A*(‖rotPlane k‖+‖k‖)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  refine ⟨P,hP,fun R hR ↦ ⟨?_,?_,?_⟩⟩
  · intro j hj y hy
    rw [he]
    exact (hB' (hc R hR) j hj y (Metric.mem_closedBall.mpr (by simpa using hy))).trans
      (le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity)))
  · intro j hj y hy
    rw [pow_zero,mul_one]
    by_cases hz : 2 < ‖y‖
    · have hEq : (fun z ↦ (GLSolvability.psi w (tailRemainder w R k) z).re) =ᶠ[𝓝 y]
          radialPhase (remainderPhase w (coreConstant w R)) (rotPlane k) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with z hz'
        exact (remainder_psi_at hw R k z hz').1
      rw [(hEq.iteratedFDeriv ℝ j).eq_of_nhds]
      refine (hD' hA (remainderRadial_smooth hw _).1 (hA' R hR).1 _ j hj y hy).trans ?_
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      dsimp [P]
      nlinarith [mul_nonneg (mul_nonneg hD hA) (norm_nonneg k),
        mul_nonneg (add_nonneg hE hF) (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 3) (3+n))]
    · refine (hE' R hR j hj y hy (by linarith)).trans ?_
      have hRpow : ‖y‖^((3:ℝ)+j) ≤ 3^((3:ℝ)+n) :=
        (Real.rpow_le_rpow (norm_nonneg _) (by linarith) (by positivity)).trans
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by gcongr))
      rw [show (-3:ℝ)-j = -(3+j) by ring,Real.rpow_neg (norm_nonneg _),← div_eq_mul_inv]
      apply (le_div_iff₀ (by positivity)).mpr
      exact (mul_le_mul (le_add_of_nonneg_right hF) hRpow (by positivity) (add_nonneg hE hF)).trans
        (by dsimp [P]; linarith [mul_nonneg (mul_nonneg hD hA) (add_nonneg (norm_nonneg (rotPlane k)) (norm_nonneg k))])
  · intro j hj y hy
    rw [pow_zero,mul_one]
    by_cases hz : 2 < ‖y‖
    · have hEq : (fun z ↦ (GLSolvability.psi w (tailRemainder w R k) z).im) =ᶠ[𝓝 y]
          radialPhase (remainderAmplitude w (coreConstant w R)) k := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with z hz'
        exact (remainder_psi_at hw R k z hz').2
      rw [(hEq.iteratedFDeriv ℝ j).eq_of_nhds]
      refine (hD' hA (remainderRadial_smooth hw _).2 (hA' R hR).2 _ j hj y hy).trans ?_
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      dsimp [P]
      nlinarith [mul_nonneg (mul_nonneg hD hA) (norm_nonneg (rotPlane k)),
        mul_nonneg (add_nonneg hE hF) (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 3) (3+n))]
    · refine (hF' R hR j hj y hy (by linarith)).trans ?_
      have hRpow : ‖y‖^((1:ℝ)+j) ≤ 3^((3:ℝ)+n) :=
        (Real.rpow_le_rpow (norm_nonneg _) (by linarith) (by positivity)).trans
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast (show 1+j ≤ 3+n by omega)))
      rw [show (-1:ℝ)-j = -(1+j) by ring,Real.rpow_neg (norm_nonneg _),← div_eq_mul_inv]
      apply (le_div_iff₀ (by positivity)).mpr
      exact (mul_le_mul (le_add_of_nonneg_left hE) hRpow (by positivity) (add_nonneg hE hF)).trans
        (by dsimp [P]; linarith [mul_nonneg (mul_nonneg hD hA) (add_nonneg (norm_nonneg (rotPlane k)) (norm_nonneg k))])

theorem cutoff_remainder_order {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) (k : ℝ²) :
    ∃ B ≥ 0, ∀ R ≥ 8, HasOrder w n B (-3) (-1) 0
      (fun y ↦ -(matchingCutoff R y : ℂ) * tailRemainder w R k y) := by
  obtain ⟨A,hA,h⟩ := uncut_remainder_order hw n k
  obtain ⟨B,hB,h'⟩ := exists_matching_cutoff_order n
  exact ⟨B*A,by positivity,fun R hR ↦ h' hw hR (tailRemainder_smooth hw R k) (h R hR)⟩

end LeadingProfile
end GPFilament
