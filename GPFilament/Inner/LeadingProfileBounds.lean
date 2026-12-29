/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.LeadingProfileProjectionOrder
public import GPFilament.Inner.LeadingProfileTailInverse

@[expose] public noncomputable section

open MeasureTheory Set Filter Function InnerProductSpace
open scoped Real ContDiff InnerProductSpace Laplacian Topology Matrix

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace LeadingProfile

theorem psi_add_jets_le {w : ℝ → ℝ} (hw : IsVortexProfile w) {u v : ℝ² → ℂ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (p : ℂ →L[ℝ] ℝ) (j : ℕ)
    {y : ℝ²} (hy : y ≠ 0) :
    ‖iteratedFDeriv ℝ j (fun z ↦ p (GLSolvability.psi w (u+v) z)) y‖ ≤
      ‖iteratedFDeriv ℝ j (fun z ↦ p (GLSolvability.psi w u z)) y‖ +
      ‖iteratedFDeriv ℝ j (fun z ↦ p (GLSolvability.psi w v z)) y‖ := by
  let U : Set ℝ² := {0}ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hN := hU.mem_nhds (mem_compl_singleton_iff.mpr hy)
  have he : (fun z ↦ p (GLSolvability.psi w (u+v) z)) =
      (fun z ↦ p (GLSolvability.psi w u z)) + fun z ↦ p (GLSolvability.psi w v z) := by
    funext z
    simp only [GLSolvability.psi,Pi.add_apply,add_div,map_add]
  have h₁ : ContDiffAt ℝ j (fun z ↦ p (GLSolvability.psi w u z)) y :=
    (p.contDiff.contDiffAt.comp y ((contDiffOn_psi_smooth hw hu).contDiffAt hN)).of_le (by simp)
  have h₂ : ContDiffAt ℝ j (fun z ↦ p (GLSolvability.psi w v z)) y :=
    (p.contDiff.contDiffAt.comp y ((contDiffOn_psi_smooth hw hv).contDiffAt hN)).of_le (by simp)
  rw [he,iteratedFDeriv_add_apply h₁ h₂]
  exact norm_add_le ..

theorem individual_profile_bounds {w : ℝ → ℝ} (hw : IsVortexProfile w) (m : ℕ)
    (L : ℕ) {J : ℝ}
    (hJ : ∀ {h : planarSource} {A : ℝ},
      HasOrder w (4 * m + 32) A (-3) (-1) 0 h → GLSolvability.SatisfiesOrthogonality w h →
      (∀ r > 0, phaseMean w h r = 0) →
      HasOrder w m (J * A) (-1) (-1) L (normalizedLowInverse hw h))
    (i : Fin 2) :
    ∃ C ≥ 0, ∀ R ≥ 8, ∀ j ≤ m,
      (∀ y, ‖y‖ ≤ 5 → ‖iteratedFDeriv ℝ j (firstProfile hw R i) y‖ ≤ C) ∧ ∀ y, 1 ≤ ‖y‖ → ‖y‖ ≤ R →
        ‖iteratedFDeriv ℝ j (fun y ↦ (GLSolvability.psi w (firstProfile hw R i) y).re) y‖ ≤
          C * (‖y‖ ^ (-1 - j : ℝ) * (1 + Real.log ‖y‖) ^ (max 6 L) +
            R⁻¹ * (1 + Real.log R) ^ (max 6 L) * ‖y‖ ^ (-j : ℝ)) ∧
        ‖iteratedFDeriv ℝ j (fun y ↦ (GLSolvability.psi w (firstProfile hw R i) y).im) y‖ ≤
          C * ‖y‖ ^ (-1 - j : ℝ) * (1 + Real.log ‖y‖) ^ (max 6 L) := by
  let k : ℝ² := EuclideanSpace.single i 1
  obtain ⟨A,hA,hA'⟩ := cutoff_tailField_order hw m k
  obtain ⟨B,hB,hB'⟩ := projected_remainder_order hw (4*m+32) k
  obtain ⟨D,hD,hD'⟩ := projected_commutator_order hw (4*m+20) k
  obtain ⟨K,hK,hK'⟩ := Matching.exists_lowInverse_order hw m
  let E := A + max 0 J * B
  let H := K*D
  let C := E + H*4^4 + H
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hEC : E ≤ C := by dsimp [C]; linarith
  have hHC : H ≤ C := by dsimp [C]; linarith
  let p := max 6 L
  have hL : L ≤ p := le_max_right ..
  have hp : 6 ≤ p := le_max_left ..
  refine ⟨C,hC,fun R hR j hj ↦ ?_⟩
  let T (y : ℝ²) := (matchingCutoff R y : ℂ)*tailField w k y
  obtain ⟨f,g,hf,hg,hfo,hgo,hfm,he⟩ := cutoff_tail_inverse_split hw hR i
  have hf' : HasOrder w (4*m+32) B (-3) (-1) 0 f := by
    rw [hf]
    exact hB' R hR
  have hg' : HasOrder w (4*m+20) (D*(R⁻¹*(1+Real.log R)^4)) (-2) (-1) 0 g := by
    rw [hg]
    exact hD' R hR
  let u := normalizedLowInverse hw f
  let v := normalizedLowInverse hw g
  have hu : ContDiff ℝ ∞ u := (normalizedLowInverse_spec hw f).1
  have hv : ContDiff ℝ ∞ v := (normalizedLowInverse_spec hw g).1
  have hT : ContDiff ℝ ∞ T := (Complex.ofRealCLM.contDiff.comp (Matching.cutoff_smooth R)).mul (tailField_smooth hw k)
  have huo : HasOrder w m (max 0 J*B) (-1) (-1) p u :=
    ((hJ hf' hfo hfm).mono le_rfl (mul_le_mul_of_nonneg_right (le_max_right ..) hB)).mono_weights le_rfl le_rfl hL
  have hTo : HasOrder w m A (-1) (-1) p T :=
    (hA' R hR).mono_weights le_rfl le_rfl (by omega)
  have hS : ContDiff ℝ ∞ (T+u) := hT.add hu
  have hSo : HasOrder w m E (-1) (-1) p (T+u) := order_add hw hT hu hTo huo
  have hvo : HasOrder w m (H*(R⁻¹*(1+Real.log R)^4)) 0 (-1) 2 v := by
    convert hK' hg' hgo using 1
    dsimp [H]
    ring
  have hts : firstProfile hw R i = T+u+v := he
  have hls := log_four_over_radius (by linarith : 1 ≤ R)
  have hRc : 0 ≤ R⁻¹ := by positivity
  have hlogR : 1 ≤ 1+Real.log R := by linarith [Real.log_nonneg (by linarith : 1 ≤ R)]
  refine ⟨fun y hy ↦ ?_,fun y hy hRy ↦ ?_⟩
  · rw [hts,iteratedFDeriv_add_apply (hS.contDiffAt.of_le (by simp)) (hv.contDiffAt.of_le (by simp))]
    exact (norm_add_le ..).trans ((add_le_add (hSo.core j hj y hy)
      ((hvo.core j hj y hy).trans (mul_le_mul_of_nonneg_left hls hH))).trans
      (le_add_of_nonneg_right hH))
  · have hy' := norm_pos_iff.mp (zero_lt_one.trans_le hy)
    have hlogy : 1 ≤ 1+Real.log ‖y‖ := by linarith [Real.log_nonneg hy]
    have hlogYR : 1+Real.log ‖y‖ ≤ 1+Real.log R := by linarith [Real.log_le_log (zero_lt_one.trans_le hy) hRy]
    have hlog2 : (1+Real.log ‖y‖)^2 ≤ (1+Real.log ‖y‖)^p := pow_le_pow_right₀ hlogy (by omega)
    rw [hts]
    refine ⟨?_,?_⟩
    · have h₁ := psi_add_jets_le hw hS hv Complex.reCLM j hy'
      refine h₁.trans ((add_le_add (hSo.phase j hj y hy) (hvo.phase j hj y hy)).trans ?_)
      rw [zero_sub]
      have hlogs : (1+Real.log R)^4*(1+Real.log ‖y‖)^2 ≤ (1+Real.log R)^p := by
        calc
          _ ≤ (1+Real.log R)^4*(1+Real.log R)^2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hlogYR 2) (by positivity)
          _ = (1+Real.log R)^6 := by ring
          _ ≤ _ := pow_le_pow_right₀ hlogR hp
      calc
        _ = E * (‖y‖^(-1-j:ℝ)*(1+Real.log ‖y‖)^p) +
            H*R⁻¹*(((1+Real.log R)^4*(1+Real.log ‖y‖)^2) * ‖y‖^(-j:ℝ)) := by ring
        _ ≤ C * (‖y‖^(-1-j:ℝ)*(1+Real.log ‖y‖)^p) +
            C*R⁻¹*((1+Real.log R)^p*‖y‖^(-j:ℝ)) := by gcongr
        _ = _ := by change _ = C*(‖y‖^(-1-j:ℝ)*(1+Real.log ‖y‖)^p +
              R⁻¹*(1+Real.log R)^p*‖y‖^(-j:ℝ)); ring
    · have h₁ := psi_add_jets_le hw hS hv Complex.imCLM j hy'
      refine h₁.trans ((add_le_add (hSo.amplitude j hj y hy) (hvo.amplitude j hj y hy)).trans ?_)
      calc
        _ ≤ E * ‖y‖^(-1-j:ℝ)*(1+Real.log ‖y‖)^p +
              (H*4^4)*‖y‖^(-1-j:ℝ)*(1+Real.log ‖y‖)^p := by gcongr
        _ = (E+H*4^4)*‖y‖^(-1-j:ℝ)*(1+Real.log ‖y‖)^p := by ring
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_right hH

end LeadingProfile

open LeadingProfile

/-- I2 (`first-tail-separated-logarithms`): the bounds of the planar profiles. The decay `1/r` carries only powers of `log r`; powers of `log R` come with the
factor `1/R`. -/
theorem firstProfile_bounds {w : ℝ → ℝ} (hw : IsVortexProfile w) (m : ℕ) : ∃ (C : ℝ) (p : ℕ), ∀ R ≥ 8, ∀ i, ∀ j ≤ m,
    (∀ y, ‖y‖ ≤ 5 → ‖iteratedFDeriv ℝ j (firstProfile hw R i) y‖ ≤ C) ∧ ∀ y, 1 ≤ ‖y‖ → ‖y‖ ≤ R →
      ‖iteratedFDeriv ℝ j (fun y ↦ (GLSolvability.psi w (firstProfile hw R i) y).re) y‖ ≤
        C * (‖y‖ ^ (-1 - j : ℝ) * (1 + Real.log ‖y‖) ^ p + R⁻¹ * (1 + Real.log R) ^ p * ‖y‖ ^ (-j : ℝ)) ∧
      ‖iteratedFDeriv ℝ j (fun y ↦ (GLSolvability.psi w (firstProfile hw R i) y).im) y‖ ≤ C * ‖y‖ ^ (-1 - j : ℝ) * (1 + Real.log ‖y‖) ^ p := by
  obtain ⟨J,L,hJ⟩ := decaying_inverse hw m
  choose C hC h using fun i : Fin 2 ↦ individual_profile_bounds hw m L hJ i
  refine ⟨C 0+C 1,max 6 L,fun R hR i j hj ↦ ?_⟩
  have hc : C i ≤ C 0+C 1 := by
    fin_cases i
    · exact le_add_of_nonneg_right (hC 1)
    · exact le_add_of_nonneg_left (hC 0)
  obtain ⟨ha,hb⟩ := h i R hR j hj
  refine ⟨fun y hy ↦ (ha y hy).trans hc,fun y hy hy' ↦ ?_⟩
  obtain ⟨hp,hq⟩ := hb y hy hy'
  have hl := Real.log_nonneg hy
  have hl' := Real.log_nonneg (by linarith : 1 ≤ R)
  exact ⟨hp.trans (mul_le_mul_of_nonneg_right hc (by positivity)),
    hq.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity))⟩

end GPFilament
