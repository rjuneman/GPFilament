/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

import GPFilament.Approximation.DefectIncrementBounds

public import GPFilament.Approximation.CurveStepFamilyPath

/-! # Background jets for one stage with a family parameter -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.StageResidualFamily

open PhaseKernel CurveStep ModulationTime

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem stage_background_time_rate {L T R 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T)
    {b : ℝ → Background} (hb : ∀ δ ∈ Icc (0:ℝ) 1, ∀ d, |d| ≤ c₀ → IsBackgroundPath L T R 𝔞 δ d b)
    (hc₀ : 0 ≤ c₀) (n : ℕ) : ∃ B ≥ 0, ∀ {V : Set P} {T' c δ d : ℝ},
      UniqueDiffOn ℝ V → 0 < c → c ≤ 1 → c*T' = T → δ ∈ Icc 0 1 → |d| ≤ c₀ →
      let b' := fun v : ℝ × P ↦ b (c*v.1)
      IsBackgroundFamily L R 𝔞 δ d n B ((Icc 0 T' ×ˢ V)) b' ∧
        IsBoundedFamily n (fun _ ↦ B) ((Icc 0 T' ×ˢ V))
          (familyDirectionalRate (Icc 0 T' ×ˢ V) c (1,0) (fun s v ↦ (backgroundJet (b' v) δ d s,(b' v).c s))) := by
  obtain ⟨B,hB,hBg⟩ := backgrounds_rescaled hT hc₀ hb (n+1)
  refine ⟨B,hB,?_⟩
  intro V T' c δ d hV hc hc₁ he hδ hd b'
  have hT' := positive hc hT he
  let K := (Icc 0 T' ×ˢ V)
  let f (s t : ℝ) := (backgroundJet (b t) δ d s,(b t).c s)
  have hP := hBg hδ hd zero_lt_one le_rfl (one_mul T)
  have hf : JetBound (n+1) (Slab T) (uncurry f) B :=
    (((jet_of_family hB hP.jet).pair (jet_of_family hB hP.curve) (unique hT)).mono
      (max_le le_rfl le_rfl)).congr (by intro x _; simp [f,uncurry])
  have hg := background_family_adjoin hT' hV hB (hBg hδ hd hc hc₁ he)
  let r (s t : ℝ) := derivWithin (f s) (Icc 0 T) t
  have hR := family_rate hT hf
  have hr := family_rescale hT hT' hc hc₁ he hB (family_of_jet hR)
  have hK : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc hT').prod hV
  have lift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {u : ℝ → ℝ → E}
      (hu : IsBoundedFamily n (fun _ ↦ B) (Icc 0 T') u) :
      IsBoundedFamily n (fun _ ↦ B) K (fun s v ↦ u s v.1) :=
    family_comp (V := K) (fst ℝ ℝ P) (norm_fst_le ..) (fun _ hv ↦ hv.1)
      (uniqueDiffOn_Icc hT') hK hB hu
  refine ⟨⟨hg.slice,finite_family_mono hg.jet (by omega) (fun _ _ ↦ le_rfl),
    finite_family_mono hg.curve (by omega) (fun _ _ ↦ le_rfl)⟩,family_congr (lift hr) ?_⟩
  intro x hx
  have hf' : ContDiffOn ℝ ∞ (uncurry fun s (v : ℝ × P) ↦ f s (c*v.1)) (univ ×ˢ K) :=
    (lift (family_rescale hT hT' hc hc₁ he hB (family_of_jet hf))).smooth
  change familyDirectionalRate (Icc 0 T' ×ˢ V) c (1,0) (fun s v ↦ f s (c*v.1)) x.1 x.2 = r x.1 (c*x.2.1)
  rw [show familyDirectionalRate K c (1,0) (fun s v ↦ f s (c*v.1)) x.1 x.2 =
    c⁻¹ • derivWithin (fun t ↦ f x.1 (c*t)) (Icc 0 T') x.2.1 from
    congrArg (c⁻¹ • ·) (family_time_deriv_eq hT' hV hf' _ hx.2.1 hx.2.2).symm,rate_mul hc hT' he hx.2.1
    ((time_slice hf.smooth x.1).differentiableOn (by simp) _ (mul_mem hc he hx.2.1)),
    smul_smul,inv_mul_cancel₀ hc.ne',one_smul]

end GPFilament.StageResidualFamily

end
