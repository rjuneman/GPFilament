/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageResidualFamilyJets
public import GPFilament.Approximation.StageResidualFamilyWave
public import GPFilament.Approximation.StageResidualDrift

/-! # Bounds for the compressed drift with family derivatives -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology InnerProductSpace ComplexConjugate

namespace GPFilament.StageResidualFamily

open PhaseKernel FarSource StageResidual

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {Q P : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

private theorem inverseAway_smooth {s : ℝ} (hs : 0 < s) : ContDiff ℝ ∞ (inverseAway s) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds
      (show (0:ℝ) < s/2 by positivity)] with y hy
    change y < s/2 at hy
    have H : (2*y-s)/s ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hs.le
    simp [inverseAway,Real.smoothTransition.zero_of_nonpos H]
  · have H : ContDiff ℝ ∞ (fun y : ℝ ↦ Real.smoothTransition ((2*y-s)/s)) :=
      Real.smoothTransition.contDiff.comp (by fun_prop)
    exact H.contDiffAt.mul (contDiffAt_inv ℝ hx)

theorem reciprocal_family_jet (n : ℕ) {s B : ℝ} (hs : 0 < s) :
    ∃ C ≥ 0, ∀ {S : Set Q} {D : ℝ} (_hS : UniqueDiffOn ℝ S) (_hD : 1 ≤ D) {U : Q → ℂ},
      JetBound n S U D →
      (∀ q ∈ S, ‖U q‖ ≤ B) →
      JetBound n S (regularReciprocal s ∘ U) (C*D^n) := by
  have hf : ContDiff ℝ ∞ (regularReciprocal s) :=
    (inverseAway_smooth hs).comp (contDiff_norm_sq (𝕜 := ℝ) (E := ℂ))
  obtain ⟨C,hC,h⟩ := compact_model_bound isOpen_univ
    (isCompact_closedBall (0:ℂ) B) (subset_univ _) hf.contDiffOn n
  refine ⟨(n.factorial:ℝ)*C,by positivity,?_⟩
  intro S D hS hD U hU hval
  refine ⟨by positivity, hf.comp_contDiffOn hU.smooth,?_⟩
  intro k hk q hq
  have hq' := mem_closedBall_zero_iff.mpr (hval q hq)
  refine (norm_iteratedFDerivWithin_comp_le hf.contDiffOn hU.smooth (by simp : (k : ℕ∞ω) ≤ ∞)
    uniqueDiffOn_univ hS (mapsTo_univ ..) hq (C := C) (D := D)
    (fun j hj ↦ h j (hj.trans hk) _ hq') (fun j hj hjk ↦
      (hU.bound _ (hjk.trans hk) q hq).trans (le_self_pow₀ hD (by omega)))).trans ?_
  gcongr


theorem normalized_family_drift {s B : ℝ} (hs : 0 < s) (n q : ℕ) :
    ∃ C ≥ 0, ∀ {V : Set P} {ε T D : ℝ} {U : P → ℝ³ → ℝ → ℂ},
      IsOpen V → 0 < ε → ε ≤ 1 → 0 < T → 1 ≤ D →
      JetBound (q+n+1) (V ×ˢ slab T) (fun z : P × ℝ³ × ℝ ↦ U z.1 z.2.1 z.2.2) D →
      (∀ p ∈ V, ∀ x τ, τ ∈ Icc 0 T → ‖U p x τ‖ ≤ B) →
      ∀ i : Fin 3, FarSourceFamily.JetBound V T q (Bounded T n (C*D^(q+n+2)))
        (fun p x τ ↦ ε * regularReciprocal s (U p x τ) *
          (conj (U p x τ) * fderiv ℝ (U p · τ) x (EuclideanSpace.single i 1)).im) := by
  obtain ⟨C,hC,hRecip⟩ := reciprocal_family_jet (Q := P × ℝ³ × ℝ) (q+n) hs (B := B)
  let L : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ
  let L' : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  let C' := (‖L'‖*(2:ℝ)^(q+n)*C)*(‖Complex.imCLM‖*‖L‖*(2:ℝ)^(q+n)*‖Complex.conjCLE.toContinuousLinearMap‖)
  refine ⟨C',by dsimp [C']; positivity,?_⟩
  intro V ε T D U ho he he₁ hT hD hU hVal i
  let S := V ×ˢ slab T
  have hS : UniqueDiffOn ℝ S := ho.uniqueDiffOn.prod (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT))
  have hU₀ := hU.of_le_order (by omega : q+n ≤ q+n+1)
  have hc := hU₀.clm Complex.conjCLE.toContinuousLinearMap hS
  have he' : ‖(EuclideanSpace.single i 1 : ℝ³)‖ ≤ 1 := (EuclideanSpace.orthonormal_single.1 i).le
  have hi := ((hc.bilinear L (spatial_jet ho.uniqueDiffOn hT hU he') hS).clm Complex.imCLM hS)
  have hRec := hRecip hS hD hU₀ (fun z hz ↦ hVal z.1 hz.1 z.2.1 z.2.2 hz.2.2)
  have hJ := hRec.bilinear L' hi hS
  let E : ℝ →L[ℝ] ℝ := ε • ContinuousLinearMap.id ℝ ℝ
  have hE : ‖E‖ ≤ 1 := by
    rw [show ‖E‖ = ε from by simp [E,norm_smul,Real.norm_of_nonneg he.le]]
    exact he₁
  let f (p : P) (x : ℝ³) (τ : ℝ) := ε * regularReciprocal s (U p x τ) *
    (conj (U p x τ) * fderiv ℝ (U p · τ) x (EuclideanSpace.single i 1)).im
  have H : JetBound (q+n) S (fun z : P × ℝ³ × ℝ ↦ f z.1 z.2.1 z.2.2) (C'*D^(q+n+2)) := by
    refine (((hJ.clm E hS).mono (mul_le_of_le_one_left hJ.nonneg hE)).congr ?_).mono (le_of_eq ?_)
    · intro z hz
      change ε * regularReciprocal s (U z.1 z.2.1 z.2.2) * _ = ε * (regularReciprocal s (U z.1 z.2.1 z.2.2) * _)
      rw [mul_assoc]
      rfl
    · simp only [C',pow_add,pow_two]
      ring
  have hsF : Smooth V T f := H.smooth
  refine ⟨hsF,fun j hj p hp v hv ↦ ⟨(hsF.jet ho.uniqueDiffOn hT j v).slice hp,H.nonneg,?_⟩⟩
  intro k hk x τ hτ
  change _ ≤ C'*D^(q+n+2)*1
  rw [mul_one]
  exact (norm_mixed_jet_le hsF ho.uniqueDiffOn hT hp x hτ j k v hv).trans
    (H.bound (j+k) (by omega) _ ⟨hp,mem_univ _,hτ⟩)

end GPFilament.StageResidualFamily

end
