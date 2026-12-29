/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Conclusion.TerminalCurve
public import GPFilament.Curve.Corrected
import GPFilament.Phase.Derivatives
import GPFilament.Approximation.ModulationTime
public import GPFilament.Approximation.CurveStepBounds
import GPFilament.Analysis.Circle

/-! # Spatial bounds for the terminal curve and the refined law -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament.Approximation

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem refined_curve_cOne {L T δ : ℝ} {γ₀ : ℝ → ℝ → ℝ³}
    (hγ₀ : IsAdmissibleFlow L T γ₀) {w : ℝ → ℝ} (hw : IsVortexProfile w) (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∃ B ≥ 0, ∀ ε ∈ Ioo 0 ε₀, ∀ {γ a},
      SolvesRefinedLaw L T δ ε w γ₀ γ a → ∀ t ∈ Icc 0 T, ∀ s,
        ‖γ s t-γ₀ s t‖ ≤ B * |Real.log ε|⁻¹ ∧
        ‖deriv (γ · t) s - deriv (γ₀ · t) s‖ ≤ B * |Real.log ε|⁻¹ := by
  obtain ⟨ε₀,hε₀,_,C,hC⟩ := corrected_curve hγ₀ hw hδ
  obtain ⟨M,hM⟩ := norm_le_circleNorm hγ₀.length_pos
  let B := max M 0 * |C 2|
  refine ⟨ε₀,hε₀,B,by positivity,?_⟩
  intro ε he γ a hγ t ht s
  obtain ⟨Γ,a',hΓ,hUnique,hNorm⟩ := hC ε he
  let f (s : ℝ) := Γ s t - γ₀ s t
  have hf : IsSmoothPeriodic L f := by
    refine ⟨(ModulationTime.space_slice hΓ.constant_speed.embedded.smooth ht).sub
      (ModulationTime.space_slice hγ₀.embedded.smooth ht),?_⟩
    exact (hΓ.constant_speed.embedded.periodic t ht).sub (hγ₀.embedded.periodic t ht)
  have hN : circleNorm L 2 f ≤ |C 2| * |Real.log ε|⁻¹ := by
    have H := (hNorm t ht).2 2 0
    simp only [iteratedDerivWithin_zero,Nat.mul_zero,Nat.add_zero] at H
    exact H.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have hγΓ : (γ · t) = (Γ · t) := funext (hUnique γ a hγ t ht)
  rw [congrFun hγΓ s,hγΓ]
  have h₀ : circleNorm L 1 f ≤ circleNorm L 2 f := circleNorm_mono hγ₀.length_pos.le (by decide)
  have h₁ : circleNorm L 1 (deriv f) ≤ circleNorm L 2 f := circleNorm_deriv_le hγ₀.length_pos.le 1
  have H (g : ℝ → ℝ³) (hg : IsSmoothPeriodic L g) (h : circleNorm L 1 g ≤ circleNorm L 2 f) :
      ‖g s‖ ≤ B * |Real.log ε|⁻¹ := by
    refine (hM hg s).trans ?_
    exact ((mul_le_mul_of_nonneg_right (le_max_left M 0) (circleNorm_nonneg ..)).trans
      (mul_le_mul_of_nonneg_left (h.trans hN) (le_max_right _ _))).trans_eq (by dsimp only [B]; ring)
  refine ⟨H f hf h₀,?_⟩
  have hd := H (deriv f) hf.deriv h₁
  have heq : deriv f s = deriv (Γ · t) s - deriv (γ₀ · t) s :=
    deriv_sub (ModulationTime.space_slice hΓ.constant_speed.embedded.smooth ht |>.differentiable (by simp) s)
      (ModulationTime.space_slice hγ₀.embedded.smooth ht |>.differentiable (by simp) s)
  rwa [heq] at hd

theorem spatial_slice_jets {T : ℝ} (hT : 0 < T) {n : ℕ} {M : ℕ → ℝ} {u : ℝ → ℝ → ℝ³}
    (h : IsBoundedFamily n M (Icc 0 T) u) {t : ℝ} (ht : t ∈ Icc 0 T) {k : ℕ} (hk : k ≤ n) (s : ℝ) :
    ‖iteratedDeriv k (u · t) s‖ ≤ CurveStep.orderBound M n := by
  have H := PhaseKernel.affine_iterated_bound (PhaseKernel.freezeRight (H := ℝ) t)
    (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)) uniqueDiffOn_univ
    (fun z hz ↦ ⟨hz,ht⟩) (mem_univ s) (h.smooth.of_le (by simp : (k : ℕ∞ω) ≤ ∞))
  change ‖iteratedFDerivWithin ℝ k (u · t) univ s‖ ≤
    ‖iteratedFDerivWithin ℝ k (uncurry u) (univ ×ˢ Icc 0 T) (s,t)‖ *
      ‖(PhaseKernel.freezeRight (H := ℝ) t).contLinear‖ ^ k at H
  rw [iteratedFDerivWithin_univ,norm_iteratedFDeriv_eq_norm_iteratedDeriv] at H
  have hA : ‖(PhaseKernel.freezeRight (H := ℝ) t).contLinear‖ ≤ 1 :=
    ContinuousLinearMap.norm_inl_le_one ℝ ℝ ℝ
  exact ((H.trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hA))).trans
    (h.bound k hk (s,t) ⟨mem_univ _,ht⟩)).trans (CurveStep.le_orderBound M hk)

theorem terminal_geometry_jets {L T : ℝ} {S : StageSetting} {D : TerminalStage} {M : ℕ → ℝ} {n : ℕ}
    {m₀ : ℝ} {lam : ℝ → ℝ} (hc : 0 < S.c) (hT : 0 < S.T) (hcT : S.c*S.T = T)
    (hb : IsTubeFamily L n M m₀ (Icc 0 S.T) lam (fun s τ ↦ D.Γ s (S.c*τ))
      (fun s τ ↦ D.e₁ s (S.c*τ)) (fun s τ ↦ D.e₂ s (S.c*τ))) :
    ∀ k ≤ n, ∀ t ∈ Icc 0 T, ∀ s, ‖iteratedDeriv k (D.Γ · t) s‖ ≤ CurveStep.orderBound M n ∧
      ‖iteratedDeriv k (D.e₁ · t) s‖ ≤ CurveStep.orderBound M n ∧
      ‖iteratedDeriv k (D.e₂ · t) s‖ ≤ CurveStep.orderBound M n := by
  intro k hk t ht s
  have hτ := ModulationTime.div_mem hc hcT ht
  have htime : S.c * (t/S.c) = t := mul_div_cancel₀ _ hc.ne'
  have H (f : ℝ → ℝ → ℝ³) (h : IsBoundedFamily n M (Icc 0 S.T) (fun s τ ↦ f s (S.c*τ))) :
      ‖iteratedDeriv k (f · t) s‖ ≤ CurveStep.orderBound M n := by
    simpa only [htime] using spatial_slice_jets hT h hτ hk s
  exact ⟨H _ hb.curve,H _ hb.fst,H _ hb.snd⟩

theorem circle_norm_of_jets {L : ℝ} (hL : 0 ≤ L) {f : ℝ → ℝ³} (hf : ContDiff ℝ ∞ f)
    {N : ℕ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ k ≤ N, ∀ s, ‖iteratedDeriv k f s‖ ≤ B) :
    sobolevNorm L N f ≤ (√(N+1:ℝ)*√L) * B := by
  change circleNorm L N f ≤ _
  refine (circleNorm_le_of_L2_bound hL (D := B*√L) (by positivity) ?_).trans_eq (by ring)
  intro k hk
  exact circleL2_le_const hL (hf.continuous_iteratedDeriv k (by simp)) hB (fun s _ ↦ h k hk s)

end GPFilament.Approximation
