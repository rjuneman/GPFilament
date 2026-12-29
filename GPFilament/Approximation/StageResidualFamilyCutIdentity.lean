/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageResidualDrift

/-! # The cut residual identity in normalized space -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology InnerProductSpace ComplexConjugate

namespace GPFilament.StageResidualFamily

open StageResidual

open PhaseKernel FarSource

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)


theorem normalized_cut_identity {s ε T : ℝ} (hs : 0 < s) (hε : 0 < ε)
    (hε₁ : ε < 1) (hT : 0 < T) {U : ℝ³ → ℝ → ℂ} {χ : Field} :
    let c := FarResidual.scale ε
    let S := (univ : Set ℝ³) ×ˢ Icc 0 (c*T)
    let H₁ := CycleWave.realResidual ε T c χ U
    let H₂ := CycleWave.imagResidual ε T c χ U
    let F := CycleWave.source ε T c χ U
    let Uₙ (x : ℝ³) (τ : ℝ) := U (ε • x) (c*τ)
    let K (i : Fin 3) (x τ) := ε * regularReciprocal s (Uₙ x τ) *
      (conj (Uₙ x τ) * fderiv ℝ (Uₙ · τ) x (EuclideanSpace.single i 1)).im
    ContDiffOn ℝ ∞ (uncurry U) S → ContDiffOn ℝ ∞ (uncurry χ) S →
    (∀ x, ∀ t ∈ Icc 0 (c*T), U x t = 0 →
      ∀ᶠ q in 𝓝[S] (x,t), uncurry χ q = 1) →
    (∀ x t, t ∈ Icc 0 (c*T) → ‖U x t‖^2 < s → χ x t = 1) →
    ∀ x τ, τ ∈ Icc 0 T →
      scaledSpace ε H₁ x τ = (ε / √2) * scaledSpace ε (rate T H₂) x τ -
        ε^2 * scaledSpace ε F x τ + ∑ i, K i x τ * scaledSpace ε (dx i H₂) x τ := by
  intro c S H₁ H₂ F Uₙ K hU hχ hz hsmall
  have hc : 0 < c := FarResidual.scale_pos hε hε₁
  obtain ⟨hCut,_,_⟩ := cut_source_smooth hε (mul_pos hc hT) hU hχ hz
  let H (x : ℝ³) (t : ℝ) := (cutResidual ε (c*T) χ U x t).im
  have hH : Smooth (c*T) H := Complex.imCLM.contDiff.comp_contDiffOn hCut
  have hHz (x : ℝ³) (t : ℝ) (ht : t ∈ Icc 0 (c*T)) (hx : ‖U x t‖^2 < s) :
      (H · t) =ᶠ[𝓝 x] fun _ ↦ 0 := by
    have hu : Continuous (U · t) :=
      hU.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
        (fun _ ↦ ⟨mem_univ _,ht⟩)
    filter_upwards [(isOpen_lt (hu.norm.pow 2) continuous_const).mem_nhds hx] with y hy
    change ‖U y t‖^2 < s at hy
    simp [H,cutResidual,hsmall y t ht hy]
  intro x τ hτ
  have Hreal := cutReal_eq hε hc hT hCut (x := ε • x) hτ
  have Hdrift := cutDrift_eq hs hH hHz (ε • x) (FarResidual.mul_mem hc hτ)
  have hcomp (i : Fin 3) :
      fderiv ℝ (Uₙ · τ) x (EuclideanSpace.single i 1) =
        ε • fderiv ℝ (U · (c*τ)) (ε • x) (EuclideanSpace.single i 1) := by
    let P := ε • ContinuousLinearMap.id ℝ ℝ³
    have hu : ContDiff ℝ ∞ (U · (c*τ)) :=
      contDiffOn_univ.mp (hU.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun z _ ↦ ⟨mem_univ z,FarResidual.mul_mem hc hτ⟩))
    have hf := ((hu.differentiable (by simp) (P x)).hasFDerivAt.comp x P.hasFDerivAt).fderiv
    change fderiv ℝ (Uₙ · τ) x (EuclideanSpace.single i 1) = _
    rw [show (Uₙ · τ) = (U · (c*τ)) ∘ P from rfl,hf]
    change fderiv ℝ (U · (c*τ)) (ε • x) (ε • EuclideanSpace.single i 1) = _
    rw [map_smul]
  have hd : (H · (c*τ)) = (H₂ · τ) := rfl
  change H₁ (ε • x) τ = ε^2 *
    (slabRate T H₂ (ε • x) τ / (√2*ε) +
      ⟪phaseGradient (U · (c*τ)) (ε • x), gradient (H₂ · τ) (ε • x)⟫_ℝ - F (ε • x) τ) at Hreal
  rw [show scaledSpace ε H₁ x τ = H₁ (ε • x) τ from rfl,Hreal]
  change ε^2 * (slabRate T H₂ (ε • x) τ / (√2*ε) +
    ⟪phaseGradient (U · (c*τ)) (ε • x), gradient (H · (c*τ)) (ε • x)⟫_ℝ - F (ε • x) τ) = _
  rw [Hdrift]
  unfold scaledSpace
  have hSum :
      ∑ i, K i x τ * dx i H₂ (ε • x) τ =
        ε^2 * ∑ i : Fin 3, (regularReciprocal s (U (ε • x) (c*τ)) *
          (conj (U (ε • x) (c*τ)) * fderiv ℝ (U · (c*τ)) (ε • x) (EuclideanSpace.single i 1)).im) *
          dx i H (ε • x) (c*τ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold K
    rw [hcomp i]
    change _ * fderiv ℝ (H₂ · τ) (ε • x) (EuclideanSpace.single i 1) = _
    rw [← hd]
    have hi (u v : ℂ) : (u * (ε • v)).im = ε * (u*v).im := by
      change Complex.imCLM (u * (ε • v)) = ε • Complex.imCLM (u*v)
      rw [mul_smul_comm,map_smul]
    simp only [Uₙ,hi,dx,slabDeriv]
    ring
  rw [hSum]
  change ε^2 * (rate T H₂ (ε • x) τ / (√2*ε) + _ - F (ε • x) τ) = _
  field_simp [hε.ne',show (√2:ℝ) ≠ 0 by positivity]
  ring

end GPFilament.StageResidualFamily

end
