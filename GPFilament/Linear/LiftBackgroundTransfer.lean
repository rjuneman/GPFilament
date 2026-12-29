/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.Quantitative
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # Transfer of the first two derivatives through an invertible chart derivative -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap Metric
open scoped ContDiff

namespace GPFilament.LiftBackground

open PhaseKernel

variable {E H F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem inverse_model [FiniteDimensional ℝ H] [FiniteDimensional ℝ E] (B D : ℝ) :
    ∃ T : Set (H →L[ℝ] E), IsCompact T ∧
      T ⊆ range ((↑) : (H ≃L[ℝ] E) → H →L[ℝ] E) ∧
      ∀ e : H ≃L[ℝ] E, ‖(e : H →L[ℝ] E)‖ ≤ B → ‖(e.symm : E →L[ℝ] H)‖ ≤ D →
        (e : H →L[ℝ] E) ∈ T := by
  let Z : Set ((H →L[ℝ] E) × (E →L[ℝ] H)) :=
    {q | q.2.comp q.1 = ContinuousLinearMap.id ℝ H} ∩
      {q | q.1.comp q.2 = ContinuousLinearMap.id ℝ E}
  have hZ : IsClosed Z := (isClosed_eq (continuous_snd.clm_comp continuous_fst) continuous_const).inter
    (isClosed_eq (continuous_fst.clm_comp continuous_snd) continuous_const)
  let Q := (closedBall 0 B ×ˢ closedBall 0 D : Set ((H →L[ℝ] E) × (E →L[ℝ] H))) ∩ Z
  have hQ : IsCompact Q := ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right hZ
  refine ⟨Prod.fst '' Q,hQ.image continuous_fst,?_ ,?_⟩
  · rintro _ ⟨⟨a,b⟩,hq,rfl⟩
    have h₁ : LeftInverse b a := fun x ↦ DFunLike.congr_fun hq.2.1 x
    have h₂ : RightInverse b a := fun x ↦ DFunLike.congr_fun hq.2.2 x
    exact ⟨{ toLinearEquiv := { a.toLinearMap with invFun := b, left_inv := h₁, right_inv := h₂ }
             continuous_toFun := a.continuous
             continuous_invFun := b.continuous },rfl⟩
  · intro e he he'
    refine ⟨((e : H →L[ℝ] E),(e.symm : E →L[ℝ] H)),⟨⟨?_,?_⟩,?_⟩,rfl⟩
    · simpa only [mem_closedBall,dist_zero_right] using he
    · simpa only [mem_closedBall,dist_zero_right] using he'
    · exact ⟨by ext x; exact e.symm_apply_apply x,by ext x; exact e.apply_symm_apply x⟩

private theorem fderivWithin_of_chart {S : Set H} {U : Set E} {G : H → E}
    {f : H → F} {g : E → F} {q : H}
    (hS : UniqueDiffWithinAt ℝ S q) (hG : DifferentiableWithinAt ℝ G S q)
    (hg : DifferentiableWithinAt ℝ g U (G q)) (hm : MapsTo G S U) (hq : q ∈ S)
    (hEq : EqOn (g ∘ G) f S) {e : H ≃L[ℝ] E}
    (he : fderivWithin ℝ G S q = (e : H →L[ℝ] E)) :
    fderivWithin ℝ g U (G q) =
      (fderivWithin ℝ f S q).comp (e.symm : E →L[ℝ] H) := by
  have H := ((hg.hasFDerivWithinAt.comp q hG.hasFDerivWithinAt hm).congr
    (fun p hp ↦ (hEq hp).symm) (hEq hq).symm).fderivWithin hS
  rw [he] at H
  rw [H]
  ext v
  change _ = fderivWithin ℝ g U (G q) (e (e.symm v))
  rw [e.apply_symm_apply]

set_option maxSynthPendingDepth 12 in
theorem transfer_two [FiniteDimensional ℝ H] [FiniteDimensional ℝ E]
    {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) :
    ∃ C ≥ 0, ∀ {S : Set H} {U : Set E} {G : H → E} {f : H → F} {g : E → F} {A : ℝ},
      UniqueDiffOn ℝ S → UniqueDiffOn ℝ U → MapsTo G S U →
      ContDiffOn ℝ ∞ G S → JetBound 1 S (fderivWithin ℝ G S) B →
      (∀ q ∈ S, ∃ e : H ≃L[ℝ] E, fderivWithin ℝ G S q = (e : H →L[ℝ] E) ∧
        ‖(e.symm : E →L[ℝ] H)‖ ≤ D) →
      JetBound 2 S f A → EqOn (g ∘ G) f S → (∀ q ∈ S, ContDiffWithinAt ℝ ∞ g U (G q)) →
      ∀ q ∈ S, ∀ n ≤ 2, ‖iteratedFDerivWithin ℝ n g U (G q)‖ ≤ C * A := by
  obtain ⟨T,hT,hTO,hTmem⟩ := inverse_model (H := H) (E := E) B D
  let Ω := range ((↑) : (H ≃L[ℝ] E) → H →L[ℝ] E)
  have hopen : IsOpen Ω := ContinuousLinearEquiv.isOpen
  let : CompleteSpace H := FiniteDimensional.completeSpace ℝ H
  have hInv : ContDiffOn ℝ ∞ (ContinuousLinearMap.inverse : (H →L[ℝ] E) → E →L[ℝ] H) Ω := by
    rintro _ ⟨e,rfl⟩
    exact (contDiffAt_map_inverse e).contDiffWithinAt
  obtain ⟨J,hJ,hInvBound⟩ := compose_compact_model (H := H) hopen hT hTO hInv 1 hB
  let L : (H →L[ℝ] F) →L[ℝ] (E →L[ℝ] H) →L[ℝ] (E →L[ℝ] F) :=
    compL ℝ E H F
  let C := 1 + D + (D * (2 * ‖L‖ * J))
  have hCJ : 0 ≤ D * (2 * ‖L‖ * J) := by positivity
  have hC₁ : 1 ≤ C := by dsimp only [C]; linarith
  have hCD : D ≤ C := by dsimp only [C]; linarith
  refine ⟨C,zero_le_one.trans hC₁,?_⟩
  intro S U G f g A hS hU hm hG hG' he hf hEq hg q hq n hn
  have hF' : JetBound 1 S (fderivWithin ℝ f S) A := by
    refine ⟨hf.nonneg,hf.smooth.fderivWithin hS (by simp),?_⟩
    intro i hi p hp
    rw [norm_iteratedFDerivWithin_fderivWithin hS hp]
    exact hf.bound _ (by omega) p hp
  have hT' : MapsTo (fderivWithin ℝ G S) S T := by
    intro p hp
    obtain ⟨e,hEq,hD⟩ := he p hp
    rw [hEq]
    apply hTmem _ _ hD
    rw [← hEq]
    simpa only [norm_iteratedFDerivWithin_zero] using hG'.bound 0 (by decide) p hp
  have hj : JetBound 1 S (ContinuousLinearMap.inverse ∘ fderivWithin ℝ G S) J :=
    hInvBound hS hT' hG'
  have hcomp (q : H) (hq : q ∈ S) (e : H ≃L[ℝ] E)
      (heq : fderivWithin ℝ G S q = (e : H →L[ℝ] E)) :
      fderivWithin ℝ g U (G q) = (fderivWithin ℝ f S q).comp (e.symm : E →L[ℝ] H) :=
    fderivWithin_of_chart (hS q hq) ((hG q hq).differentiableWithinAt (by simp))
      ((hg q hq).differentiableWithinAt (by simp)) hm hq hEq heq
  have hGf : JetBound 1 S (fderivWithin ℝ g U ∘ G) (‖L‖ * (2:ℝ)^1 * A * J) := by
    refine (hF'.bilinear L hj hS).congr ?_
    intro p hp
    obtain ⟨e,heq,_⟩ := he p hp
    change fderivWithin ℝ g U (G p) = (fderivWithin ℝ f S p).comp ((fderivWithin ℝ G S p).inverse)
    rw [heq,inverse_equiv]
    exact hcomp p hp e heq
  obtain ⟨e,heq,heD⟩ := he q hq
  interval_cases n
  · rw [norm_iteratedFDerivWithin_zero, show g (G q) = f q from hEq hq]
    have H := hf.bound 0 (by decide) q hq
    rw [norm_iteratedFDerivWithin_zero] at H
    exact H.trans (le_mul_of_one_le_left hf.nonneg hC₁)
  · rw [norm_iteratedFDerivWithin_one _ (hU _ (hm hq)),hcomp q hq e heq]
    have H := hF'.bound 0 (by decide) q hq
    rw [norm_iteratedFDerivWithin_zero] at H
    refine ((opNorm_comp_le _ _).trans (mul_le_mul H heD (norm_nonneg _) hf.nonneg)).trans ?_
    exact (by rw [mul_comm A D]; exact mul_le_mul_of_nonneg_right hCD hf.nonneg)
  · have H := fderivWithin_of_chart (f := fderivWithin ℝ g U ∘ G)
      (g := fderivWithin ℝ g U) (hS q hq)
      ((hG q hq).differentiableWithinAt (by simp))
      (((hg q hq).fderivWithin_right hU (by simp : (∞:ℕ∞ω)+1 ≤ ∞) (hm hq)).differentiableWithinAt
        (by simp)) hm hq (fun _ _ ↦ rfl) heq
    rw [show (2:ℕ) = 1+1 by rfl,← norm_iteratedFDerivWithin_fderivWithin hU (hm hq),
      norm_iteratedFDerivWithin_one _ (hU _ (hm hq)),H]
    have H' := hGf.bound 1 le_rfl q hq
    rw [norm_iteratedFDerivWithin_one _ (hS q hq)] at H'
    refine ((opNorm_comp_le _ _).trans (mul_le_mul H' heD (norm_nonneg _) hGf.nonneg)).trans ?_
    calc
      _ = (D * (2 * ‖L‖ * J)) * A := by ring
      _ ≤ C * A := mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hf.nonneg

end GPFilament.LiftBackground
