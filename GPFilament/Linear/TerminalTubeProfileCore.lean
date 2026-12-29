/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TerminalTubeProfileTail
public import GPFilament.Linear.TerminalTubeSeparate
import GPFilament.Approximation.InnerFieldValueBounds
import GPFilament.Approximation.CalculusMixed
import GPFilament.Approximation.InnerFieldGlobalSymbols

/-! # Uniform derivatives of the first matching profile on the core -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.TerminalTube

open PhaseKernel ProfileUpdate SymbolCalculus InnerField LeadingProfile WaveResidual

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem static_envelope_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set ℝ²} (hD : IsOpen D) {n : ℕ} {f : ℝ² → E} {C : ℝ² → ℝ}
    (h : Envelope n (univ : Set ℝ) D (fun _ y ↦ f y) C)
    {i : ℕ} (hi : i ≤ n) {y : ℝ²} (hy : y ∈ D) :
    ‖iteratedFDeriv ℝ i f y‖ ≤ C y * scale y ^ (-(i:ℝ)) := by
  have H := scaled_mixed_bound (f := uncurry (fun (_ : ℝ) y ↦ f y)) uniqueDiffOn_univ
    hD (mem_univ (0 : ℝ)) hy h.smooth 0 i (scale_pos y)
  rw [norm_iteratedFDerivWithin_zero,zero_add] at H
  have hEq : (fun q : ℝ × ℝ² ↦ f (dilateAt (scale y) y q.2)) =
      uncurry (fun (_ : ℝ) y ↦ f y) ∘ rescale y := rfl
  change scale y ^ i * ‖iteratedFDeriv ℝ i f y‖ ≤
    ‖iteratedFDerivWithin ℝ i (fun q : ℝ × ℝ² ↦ f (dilateAt (scale y) y q.2))
      (domain univ D y) (0,0)‖ at H
  rw [hEq] at H
  have hB := H.trans (h.bound 0 (mem_univ _) y hy i hi)
  change scale y ^ i * ‖iteratedFDeriv ℝ i f y‖ ≤ C y at hB
  have hQ : ‖iteratedFDeriv ℝ i f y‖ ≤ C y / scale y ^ i :=
    (le_div_iff₀ (pow_pos (scale_pos y) _)).mpr (by rwa [mul_comm])
  rwa [div_eq_mul_inv, ← Real.rpow_natCast, ← Real.rpow_neg (scale_pos y).le] at hQ

theorem profileWeight_le {R₁ : ℝ} (hR₁ : 1 ≤ R₁) (P : ℕ) {y : ℝ²} (hy : 1 ≤ ‖y‖) :
    profileWeight R₁ P y ≤ 2 * (Real.exp 1 * P.factorial) := by
  have H (r : ℝ) (hr : 1 ≤ r) : r⁻¹ * (1 + Real.log r) ^ P ≤ Real.exp 1 * P.factorial := by
    have hr' : 0 < r := zero_lt_one.trans_le hr
    simpa only [Real.log_inv,abs_neg,abs_of_nonneg (Real.log_nonneg hr)] using
      eps_log_power_le (inv_pos.mpr hr') (inv_le_one_of_one_le₀ hr) P
  unfold profileWeight
  rw [div_eq_mul_inv, mul_comm ((1+Real.log ‖y‖)^P)]
  linarith only [H R₁ hR₁,H ‖y‖ hy]

theorem cut_first_profile_core {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    ∃ B ≥ 0, ∀ {R R₁ : ℝ}, 24 ≤ R → R ≤ R₁ → ∀ i : Fin 2, ∀ j ≤ n, ∀ y : ℝ²,
      ‖y‖ < 9 →
      ‖iteratedFDeriv ℝ j (fun z ↦ matchingCutoff (R/2) z • firstProfile hw R₁ i z) y‖ ≤ B := by
  obtain ⟨A,hA,hCore⟩ := firstProfile_bounds hw n
  obtain ⟨C,hC,P,hTail⟩ := first_profile_tail hw n
  obtain ⟨W,hW,hVortex⟩ := vortex_family_symbol (P := ℝ) hw n
  let B₀ := (2:ℝ)^n * C * (2*(Real.exp 1*P.factorial)) * W
  let B := max (max A 0) B₀
  refine ⟨B, (le_max_right _ 0).trans (le_max_left _ _), ?_⟩
  intro R R₁ hR hRR₁ i j hj y hy
  let D := profileAnnulus R
  let S : Set ℝ := univ
  let V (y : ℝ²) := matchingCutoff (R/2) y • firstProfile hw R₁ i y
  have hR₁ : 8 ≤ R₁ := by linarith
  by_cases hy₅ : ‖y‖ < 5
  · have hEq : EqOn V (firstProfile hw R₁ i) (ball (0 : ℝ²) 5) := by
      intro z hz
      have h := mem_ball_zero_iff.mp hz
      unfold V
      rw [Matching.cutoff_one (by linarith : 0 < R/2) (by linarith : ‖z‖ ≤ 7/8*(R/2)), one_smul]
    change ‖iteratedFDeriv ℝ j V y‖ ≤ B
    have hy' := mem_ball_zero_iff.mpr hy₅
    rw [← iteratedFDerivWithin_of_isOpen j isOpen_ball hy', hEq.iteratedFDerivWithin j hy',
      iteratedFDerivWithin_of_isOpen j isOpen_ball hy']
    exact ((hCore R₁ hR₁ i j hj).1 y hy₅.le).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hyD : y ∈ D := ⟨by linarith [le_of_not_gt hy₅],by linarith⟩
  have hD := profileAnnulus_open R
  have hv := hVortex (K := univ) (R := R) uniqueDiffOn_univ
  have hwj (k : ℕ) (hk : k ≤ n) (z : ℝ²) (hz : z ∈ D) :
      ‖iteratedFDeriv ℝ k (GLSolvability.vortex w) z‖ * scale z^k ≤ W := by
    have h := scaled_mixed_bound (f := uncurry (vortexFamily w))
      (uniqueDiffOn_univ.prod uniqueDiffOn_univ) isOpen_ball
      (show (0,0) ∈ uSet (univ : Set ℝ) from ⟨mem_univ _,mem_univ _⟩)
      (mem_ball_zero_iff.mpr hz.2) hv.smooth 0 k (scale_pos z)
    rw [norm_iteratedFDerivWithin_zero,zero_add] at h
    have H := hv.bound (0,0) ⟨mem_univ _,mem_univ _⟩ z (mem_ball_zero_iff.mpr hz.2) k hk
    simp only [Real.rpow_zero,mul_one] at H
    change scale z ^ k * ‖iteratedFDeriv ℝ k (GLSolvability.vortex w) z‖ ≤
      ‖iteratedFDerivWithin ℝ k (fun p : (ℝ × ℝ) × ℝ² ↦
        GLSolvability.vortex w (z+(1+‖z‖) • p.2))
        (uSet (univ : Set ℝ) ×ˢ {η | z+(1+‖z‖) • η ∈ ball 0 R}) ((0,0),0)‖ at h
    rw [mul_comm]
    exact h.trans H
  have hwE : Envelope n S D (fun _ y ↦ GLSolvability.vortex w y) (fun _ ↦ W) :=
    normal_envelope uniqueDiffOn_univ hD hw.toGL.contDiff_vortex.contDiffOn hwj
  have hP := (hTail (show 20 ≤ R by linarith) hRR₁ i).mono
    (C := fun _ ↦ C * (2*(Real.exp 1*P.factorial))) fun z hz ↦
      mul_le_mul_of_nonneg_left (profileWeight_le (by linarith : 1 ≤ R₁) P hz.1.le) hC
  have hvE : Envelope n S D (fun _ y ↦ V y) (fun _ ↦ B₀) := by
    refine ((hP.mul uniqueDiffOn_univ hD hwE).congr ?_).mono ?_
    · intro z hz
      change (matchingCutoff (R/2) z.2 • (firstProfile hw R₁ i z.2 / GLSolvability.vortex w z.2)) *
        GLSolvability.vortex w z.2 = V z.2
      rw [smul_mul_assoc, div_mul_cancel₀ _ (hw.toGL.vortex_ne_zero
        (norm_pos_iff.mp (zero_lt_one.trans hz.2.1)))]
    · intro _ _
      unfold B₀
      ring_nf
      exact le_rfl
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hScale : scale y ^ (-(j:ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_scale y) (neg_nonpos.mpr (Nat.cast_nonneg _))
  exact (static_envelope_bound hD hvE hj hyD).trans
    ((mul_le_of_le_one_right hB₀ hScale).trans (le_max_right _ _))

end GPFilament.TerminalTube
