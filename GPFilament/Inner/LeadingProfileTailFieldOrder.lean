/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.LeadingProfileTailJets
public import GPFilament.Planar.InverseOrders
public import GPFilament.Inner.LeadingProfileTailCutoff
import all GPFilament.Planar.CoreEstimate

@[expose] public noncomputable section

open MeasureTheory Set Filter Function InnerProductSpace
open scoped Real ContDiff InnerProductSpace Laplacian Topology Matrix

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace LeadingProfile

theorem tail_psi_at {w : ℝ → ℝ} (hw : IsVortexProfile w) (k y : ℝ²) (hy : 2 < ‖y‖) :
    (GLSolvability.psi w (tailField w k) y).re = radialPhase tailPhase (rotPlane k) y ∧
    (GLSolvability.psi w (tailField w k) y).im = radialPhase tailAmplitude k y := by
  have hn := norm_pos_iff.mp (show 0 < ‖y‖ by linarith)
  have Hv : (Complex.I * GLSolvability.vortex w y) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (hw.toGL.vortex_ne_zero hn)
  have H : tailField w k y = (Complex.I * GLSolvability.vortex w y) *
      ((radialPhase tailPhase (rotPlane k) y : ℂ) + Complex.I * (radialPhase tailAmplitude k y : ℂ)) := by
    simp only [tailField, cutoff_one hy.le, Complex.ofReal_one, one_mul, phaseMode, vortex_eq]
    ring
  rw [GLSolvability.psi,H,mul_div_cancel_left₀ _ Hv]
  simp

theorem tailField_order {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) (k : ℝ²) :
    ∃ B ≥ 0, HasOrder w n B (-1) (-1) 2 (tailField w k) := by
  obtain ⟨A,hA,hA'⟩ := tailPhaseMode_bounds n
  let U : Set ℝ² := {0}ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  let S := Metric.closedBall (0:ℝ²) 3 ∩ {y : ℝ² | 1 ≤ ‖y‖}
  have hS : IsCompact S := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hSU : S ⊆ U := fun _ hy ↦
    mem_compl_singleton_iff.mpr (norm_pos_iff.mp (zero_lt_one.trans_le hy.2))
  have hs := tailField_smooth hw k
  have hp := contDiffOn_psi_smooth hw hs
  obtain ⟨B,hB,hB'⟩ := exists_compact_jets (isCompact_closedBall (0:ℝ²) 5) isOpen_univ
    (subset_univ _) hs.contDiffOn n
  obtain ⟨E,hE,hE'⟩ := exists_compact_jets hS hU hSU (Complex.reCLM.contDiff.comp_contDiffOn hp) n
  obtain ⟨F,hF,hF'⟩ := exists_compact_jets hS hU hSU (Complex.imCLM.contDiff.comp_contDiffOn hp) n
  let P := B + (E+F)*3^((1:ℝ)+n) + A*(‖rotPlane k‖+‖k‖)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hsmall (G : ℝ) (hG : 0 ≤ G) (hGE : G ≤ E+F) (j : ℕ) (hj : j ≤ n)
      (y : ℝ²) (hy : 1 ≤ ‖y‖) (hy' : ‖y‖ ≤ 3) :
      G ≤ P * ‖y‖^(-1-j:ℝ) * (1+Real.log ‖y‖)^2 := by
    have hr : 0 < ‖y‖ := zero_lt_one.trans_le hy
    have hl : 1 ≤ (1+Real.log ‖y‖)^2 := by nlinarith [Real.log_nonneg hy]
    have hpow : ‖y‖^((1:ℝ)+j) ≤ 3^((1:ℝ)+n) :=
      (Real.rpow_le_rpow (norm_nonneg _) hy' (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by gcongr))
    calc
      _ ≤ P * ‖y‖^(-1-j:ℝ) := by
        rw [show (-1:ℝ)-j = -(1+j) by ring,Real.rpow_neg hr.le,← div_eq_mul_inv]
        apply (le_div_iff₀ (by positivity)).mpr
        exact (mul_le_mul hGE hpow (by positivity) (add_nonneg hE hF)).trans (by dsimp [P]; linarith [mul_nonneg hA (add_nonneg (norm_nonneg (rotPlane k)) (norm_nonneg k))])
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hl
  refine ⟨P,hP,⟨?_,?_,?_⟩⟩
  · intro j hj y hy
    exact (hB' j hj y (Metric.mem_closedBall.mpr (by simpa using hy))).trans
      (le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity)))
  · intro j hj y hy
    by_cases hz : 2 < ‖y‖
    · have he : (fun z ↦ (GLSolvability.psi w (tailField w k) z).re) =ᶠ[𝓝 y] radialPhase tailPhase (rotPlane k) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with z hz'
        exact (tail_psi_at hw k z hz').1
      rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
      refine ((hA' j hj _ y hy).1).trans ?_
      gcongr
      dsimp [P]
      nlinarith [mul_nonneg hA (norm_nonneg k),
        mul_nonneg (add_nonneg hE hF) (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 3) (1+n))]
    · exact (hE' j hj y ⟨Metric.mem_closedBall.mpr (by simpa using (show ‖y‖ ≤ 3 by linarith)), hy⟩).trans
        (hsmall E hE (le_add_of_nonneg_right hF) j hj y hy (by linarith))
  · intro j hj y hy
    by_cases hz : 2 < ‖y‖
    · have he : (fun z ↦ (GLSolvability.psi w (tailField w k) z).im) =ᶠ[𝓝 y] radialPhase tailAmplitude k := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with z hz'
        exact (tail_psi_at hw k z hz').2
      rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
      refine ((hA' j hj _ y hy).2).trans ?_
      gcongr
      dsimp [P]
      nlinarith [mul_nonneg hA (norm_nonneg (rotPlane k)),
        mul_nonneg (add_nonneg hE hF) (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 3) (1+n))]
    · exact (hF' j hj y ⟨Metric.mem_closedBall.mpr (by simpa using (show ‖y‖ ≤ 3 by linarith)), hy⟩).trans
        (hsmall F hF (le_add_of_nonneg_left hE) j hj y hy (by linarith))

theorem cutoff_tailField_order {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) (k : ℝ²) :
    ∃ B ≥ 0, ∀ R ≥ 8, HasOrder w n B (-1) (-1) 2
      (fun y ↦ (matchingCutoff R y : ℂ)*tailField w k y) := by
  obtain ⟨A,hA,hA'⟩ := tailField_order hw n k
  obtain ⟨B,hB,hB'⟩ := exists_matching_cutoff_order n
  refine ⟨B*A,by positivity,fun R hR ↦ ?_⟩
  have H := hB' hw hR (tailField_smooth hw k) hA'
  have H' := H.smul hw ((Complex.ofRealCLM.contDiff.comp (Matching.cutoff_smooth R)).neg.mul
    (tailField_smooth hw k)) (-1)
  convert H' using 1
  · simp
  · funext y
    simp

theorem cartesian_tailField_jets {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) (k : ℝ²) :
    ∃ C ≥ 0, ∀ j ≤ n, ∀ y : ℝ², 1 ≤ ‖y‖ →
      ‖iteratedFDeriv ℝ j (tailField w k) y‖ ≤ C * ‖y‖^(-1-j:ℝ) * (1+Real.log ‖y‖)^4 := by
  obtain ⟨B,hB,ho⟩ := tailField_order hw n k
  obtain ⟨D,hD,hW⟩ := Matching.vortex_jets hw n
  let C := (2:ℝ)^n*D*(2*B)
  refine ⟨C,by positivity,fun j hj y hy ↦ ?_⟩
  let r := ‖y‖
  let l := 1+Real.log r
  let U : Set ℝ² := {0}ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hr : 0 < r := zero_lt_one.trans_le hy
  have hY : y ∈ U := mem_compl_singleton_iff.mpr (norm_pos_iff.mp hr)
  let W (y : ℝ²) := Complex.I * GLSolvability.vortex w y
  let u := tailField w k
  let g := GLSolvability.psi w u
  have hs := tailField_smooth hw k
  have hWs : ContDiff ℝ ∞ W := contDiff_const.mul hw.toGL.contDiff_vortex
  have hGs : ContDiffOn ℝ ∞ g U := contDiffOn_psi_smooth hw hs
  have he : u =ᶠ[𝓝 y] fun x ↦ W x * g x := by
    filter_upwards [hU.mem_nhds hY] with x hx
    exact (mul_div_cancel₀ (u x) (mul_ne_zero Complex.I_ne_zero
      (hw.toGL.vortex_ne_zero (mem_compl_singleton_iff.mp hx)))).symm
  have h₁ (i : ℕ) (hi : i ≤ j) :
      ‖iteratedFDeriv ℝ i W y‖ ≤ (D*l^2)*r^(0-i:ℝ) := by
    change ‖iteratedFDeriv ℝ i (Complex.I • GLSolvability.vortex w) y‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply (hw.toGL.contDiff_vortex.contDiffAt.of_le (by simp)),
      norm_smul,Complex.norm_I,one_mul,zero_sub]
    exact (hW i (hi.trans hj) y hy).trans_eq (by change D*r^(-(i:ℝ))*l^2 = _; ring)
  have h₂ (i : ℕ) (hi : i ≤ j) :
      ‖iteratedFDeriv ℝ i g y‖ ≤ (2*B*l^2)*r^(-1-i:ℝ) := by
    refine (norm_iteratedFDeriv_complex_le ((hGs.contDiffAt (hU.mem_nhds hY)).of_le
      (by simp : (i:ℕ∞ω) ≤ ∞))).trans ?_
    exact (add_le_add (ho.phase i (hi.trans hj) y hy) (ho.amplitude i (hi.trans hj) y hy)).trans_eq (by
      change B*r^(-1-i:ℝ)*l^2 + B*r^(-1-i:ℝ)*l^2 = _; ring)
  change ‖iteratedFDeriv ℝ j u y‖ ≤ _
  rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
  refine (Matching.product_jet (n := j) hU hWs.contDiffOn hGs hY hr (by positivity) (by positivity) h₁ h₂).trans ?_
  rw [zero_add]
  have hpow : (2:ℝ)^j ≤ 2^n := pow_le_pow_right₀ (by norm_num) hj
  calc
    _ ≤ (2:ℝ)^n*(D*l^2)*(2*B*l^2)*r^(-1-j:ℝ) := by gcongr
    _ = _ := by change _ = C*r^(-1-j:ℝ)*l^4; dsimp [C]; ring

end LeadingProfile
end GPFilament
