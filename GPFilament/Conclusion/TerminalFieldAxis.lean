/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Conclusion.StageTerminal
import GPFilament.Conclusion.TerminalFieldCoordinates

/-! # The real axis phase in physical time -/

@[expose] public noncomputable section

open Set Metric Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.TerminalField

open PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Joint" => (ℝ × ℝ) × ℝ²

set_option maxHeartbeats 1500000 in
theorem terminal_axis {L m₀ : ℝ} (M : ℕ → ℝ) (n : ℕ) :
    ∃ C ≥ 0, ∀ {T₀ ρ A B : ℝ} {S : StageSetting} {X : StageData} {b : ℝ → Background}
      {Φ : ℝ → ℝ → ℝ² → ℝ} {β : ℝ → ℝ → ℝ},
      0 < S.T → 0 < S.c → S.c*S.T = T₀ → 0 ≤ A → 0 ≤ B →
      let γ (s τ : ℝ) := (stageGeometry L b S X s τ).1
      let e₁ (s τ : ℝ) := (stageGeometry L b S X s τ).2.1
      let e₂ (s τ : ℝ) := (stageGeometry L b S X s τ).2.2
      IsTubeFamily L n M m₀ (Icc 0 S.T) X.lam γ e₁ e₂ →
      IsRelativePhase L ρ (Icc 0 S.T) γ e₁ e₂ Φ β →
      (∀ j, 1 ≤ j → j ≤ n → ∀ p ∈ (univ : Set ℝ) ×ˢ Icc 0 S.T,
        ‖iteratedFDerivWithin ℝ j (uncurry β) (univ ×ˢ Icc 0 S.T) p‖ ≤ B) →
      ContDiffOn ℝ ∞ (uncurry X.α) (univ ×ˢ Icc 0 S.T) →
      (∀ j, 1 ≤ j → j ≤ n → ∀ p ∈ (univ : Set ℝ³) ×ˢ Icc 0 S.T,
        ‖iteratedFDerivWithin ℝ j (uncurry X.α) (univ ×ˢ Icc 0 S.T) p‖ ≤ A) →
      let D := stageTerminal L b S X β
      ContDiffOn ℝ ∞ (uncurry D.β) (univ ×ˢ Icc 0 T₀) ∧
        ∀ t ∈ Icc 0 T₀, Periodic (D.β · t) L ∧
          ∀ k ≤ n, 1 ≤ k → ∀ s, |iteratedDeriv k (D.β · t) s| ≤ B+C*A := by
  obtain ⟨J,hJ,hMat⟩ := material_jet (L := L) (m₀ := m₀) M n
  let C := (n.factorial:ℝ)*J^n
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro T₀ ρ A B S X b Φ β hT hc hcT hA hB γ e₁ e₂ hTube hPhase hβ hα hαB D
  let U : Set (ℝ × ℝ) := univ ×ˢ Icc 0 S.T
  let V : Set Joint := U ×ˢ ball 0 1
  let W : Set (ℝ³ × ℝ) := univ ×ˢ Icc 0 S.T
  have hU : UniqueDiffOn ℝ U := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have hV : UniqueDiffOn ℝ V := hU.prod isOpen_ball.uniqueDiffOn
  have hW : UniqueDiffOn ℝ W := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  let F := material 1 γ e₁ e₂
  let i : (ℝ × ℝ) →L[ℝ] Joint := inl ℝ (ℝ × ℝ) ℝ²
  have hi : MapsTo i U V := fun _ hz ↦ ⟨hz,mem_ball_self zero_lt_one⟩
  have hi₀ : ‖i‖ ≤ 1 := norm_inl_le_one _ _ _
  have hm : MapsTo F V W := fun _ hz ↦ ⟨mem_univ _,hz.1.2⟩
  obtain ⟨hF,hFB⟩ := hMat (ε := 1) (R := 1) hT one_pos le_rfl (by norm_num) hTube
  let g (p : ℝ × ℝ) := β p.1 p.2 + X.α (γ p.1 p.2) p.2
  have hαF : ContDiffOn ℝ ∞ (uncurry X.α ∘ F) V := hα.comp hF hm
  have hiEq : (uncurry X.α ∘ F) ∘ i = fun p ↦ X.α (γ p.1 p.2) p.2 := by
    funext p
    change X.α (tubePoint (γ · p.2) (e₁ · p.2) (e₂ · p.2) p.1 (1 • (0:ℝ²))) p.2 = _
    simp [tubePoint]
  have hα₀ : ContDiffOn ℝ ∞ (fun p ↦ X.α (γ p.1 p.2) p.2) U := by
    rw [← hiEq]
    exact hαF.comp i.contDiff.contDiffOn hi
  have hg : ContDiffOn ℝ ∞ g U := hPhase.smooth_axis.add hα₀
  have hgB (k : ℕ) (hk₁ : 1 ≤ k) (hk : k ≤ n) (p : ℝ × ℝ) (hp : p ∈ U) :
      ‖iteratedFDerivWithin ℝ k g U p‖ ≤ B+C*A := by
    have H := affine_iterated_bound i.toContinuousAffineMap hV hU hi hp
      (hαF.of_le (by simp : (k : ℕ∞ω) ≤ ∞))
    have H' := (H.trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hi₀))).trans
      (positive_comp hV hW hm hA hJ hF hFB hα hαB hk₁ hk (hi hp))
    change ‖iteratedFDerivWithin ℝ k ((uncurry X.α ∘ F) ∘ i) U p‖ ≤ _ at H'
    rw [hiEq] at H' 
    change ‖iteratedFDerivWithin ℝ k (fun p ↦ uncurry β p + X.α (γ p.1 p.2) p.2) U p‖ ≤ _
    rw [fun_iteratedFDerivWithin_add_apply ((hPhase.smooth_axis p hp).of_le (by simp))
      ((hα₀ p hp).of_le (by simp)) hU hp]
    exact (norm_add_le ..).trans (add_le_add (hβ k hk₁ hk p hp) (H'.trans_eq (by dsimp [C]; ring)))
  have ht_mem {t : ℝ} (ht : t ∈ Icc 0 T₀) : t/S.c ∈ Icc 0 S.T :=
    FarResidual.div_mem hc (hcT.symm ▸ ht)
  refine ⟨hg.comp (by fun_prop : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (p.1,p.2/S.c))).contDiffOn
    (fun p hp ↦ ⟨mem_univ _,ht_mem hp.2⟩),?_⟩
  intro t ht
  let τ := t/S.c
  have hτ : τ ∈ Icc 0 S.T := ht_mem ht
  refine ⟨?_,?_⟩
  · intro s
    change β (s+L) τ + X.α (γ (s+L) τ) τ = β s τ + X.α (γ s τ) τ
    have H : γ (s+L) τ = γ s τ := (hTube.periodic τ hτ).1 s
    rw [(hPhase.periodic τ hτ s).1,H]
  · intro k hk hk₁ s
    let j : ℝ →ᴬ[ℝ] ℝ × ℝ := (inl ℝ ℝ ℝ).toContinuousAffineMap +
      ContinuousAffineMap.const ℝ ℝ (0,τ)
    have hjp (x : ℝ) : j x = (x,τ) := by
      change (x+0,0+τ) = _
      simp
    have hj : MapsTo j univ U := fun x _ ↦ by
      rw [hjp]
      exact ⟨mem_univ _,hτ⟩
    have hj₁ : ‖j.contLinear‖ ≤ 1 := by
      change ‖inl ℝ ℝ ℝ + 0‖ ≤ 1
      rw [add_zero]
      exact norm_inl_le_one _ _ _
    have H := affine_iterated_bound j hU uniqueDiffOn_univ hj (mem_univ s)
      (hg.of_le (by simp : (k : ℕ∞ω) ≤ ∞))
    have he : g ∘ j = (D.β · t) := by
      funext s
      rw [comp_apply,hjp]
      rfl
    rw [he,iteratedFDerivWithin_univ,norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs] at H
    exact (H.trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hj₁))).trans
      (hgB k hk₁ hk _ (hj (mem_univ s)))

end GPFilament.TerminalField
