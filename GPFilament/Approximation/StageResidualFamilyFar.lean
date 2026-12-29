/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageResidualFamilyExterior
public import GPFilament.Approximation.TubeCutoffGeometry
public import GPFilament.Approximation.StageResidualProfile
import GPFilament.Approximation.MotionFamilyModel

/-! # The exterior carrier and the vanishing core in compressed family coordinates -/

@[expose] public noncomputable section

open Set Metric Function Filter ContinuousLinearMap
open scoped ContDiff Topology

namespace GPFilament.StageResidualFamily

open PhaseKernel

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

set_option maxHeartbeats 600000 in
theorem far_family_jets {L r B : ℝ} (hL : 0 < L) (hr : 0 < r) (hB : 0 ≤ B) (n : ℕ) :
    ∃ C ≥ 0, ∀ {ε : ℝ} {K : Set Q} {γ : ℝ → Q → ℝ³}
      {a f E : ℝ³ × Q → ℂ},
      0 < ε → ε ≤ 1 → Convex ℝ K → UniqueDiffOn ℝ K →
      JetBound (n+1) (univ ×ˢ K) (uncurry γ) B →
      (∀ q ∈ K, Periodic (γ · q) L) →
      ContDiffOn ℝ ∞ a (univ ×ˢ K) →
      (∀ q ∈ univ ×ˢ K, |(a q).re| ≤ 1) →
      (∀ k, 1 ≤ k → k ≤ n → ∀ q ∈ univ ×ˢ K,
        ‖iteratedFDerivWithin ℝ k a (univ ×ˢ K) q‖ ≤ 2) →
      (∀ x v, v ∈ K → (∀ s, r < ‖ε • x - γ s v‖) →
        f (x,v) = loopPhase L (γ · v) (ε • x) * Complex.exp (a (ε • x,v)) ∧ E (x,v) = 0) →
      ∀ x v, v ∈ K → (∀ s, r < ‖ε • x - γ s v‖) → ∀ k ≤ n,
        ‖iteratedFDerivWithin ℝ k f (univ ×ˢ K) (x,v)‖ ≤ C ∧
        iteratedFDerivWithin ℝ k E (univ ×ˢ K) (x,v) = 0 := by
  obtain ⟨J,hJ,hPhase⟩ := separated_phase_family (Q := Q) hr hL hB n
  obtain ⟨D,hD,hExp⟩ := StageResidual.exponent_jet (E := ℝ³ × Q) n (B := 1) (by norm_num)
  let L' := ContinuousLinearMap.mul ℝ ℂ
  refine ⟨‖L'‖*(2:ℝ)^n*J*(D*2^n),by positivity,?_⟩
  intro ε K γ a f E he he₁ hKc hK hγ hPer ha hRe hDer hExt x v hv hx k hk
  let S : Set (ℝ³ × Q) := univ ×ˢ K
  let L₀ := (ε • fst ℝ ℝ³ Q).prod (snd ℝ ℝ³ Q)
  have hL₀ : ‖L₀‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun z ↦ ?_
    change max ‖ε • z.1‖ ‖z.2‖ ≤ 1*‖z‖
    simp only [one_mul,Prod.norm_def,norm_smul,Real.norm_of_nonneg he.le]
    exact max_le_max (mul_le_of_le_one_left (norm_nonneg _) he₁) le_rfl
  obtain ⟨O,hO,hp,hSep⟩ := TubeCutoff.separated_neighborhood hL hγ.smooth hPer
    (p := (ε • x,v)) hv hx
  let U := S ∩ L₀ ⁻¹' O
  let W := S ∩ O
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hK
  have hUo := hO.preimage L₀.continuous
  have hU := hS.inter hUo
  have hW := hS.inter hO
  have hm : MapsTo L₀ U W := fun z hz ↦ ⟨⟨mem_univ _,hz.1.2⟩,hz.2⟩
  have hpU : (x,v) ∈ U := ⟨⟨mem_univ _,hv⟩,hp⟩
  have hset : U =ᶠ[𝓝 (x,v)] S := by
    filter_upwards [hUo.mem_nhds hpU.2] with z hz
    exact ⟨fun h ↦ h.1,fun h ↦ ⟨h,hz⟩⟩
  let ψ (z : ℝ³ × Q) := loopPhase L (γ · z.2) z.1 * Complex.exp (a z)
  have hc : JetBound n W (fun z : ℝ³ × Q ↦ loopPhase L (γ · z.2) z.1) J :=
    (hPhase hKc hK hγ hPer hO (fun z hz s ↦ (hSep z hz s).le)).of_le_order (by omega)
  have hA : JetBound n S (Complex.exp ∘ a) (D*2^n) :=
    hExp (D := 2) (by norm_num) hS ha hRe hDer
  have hA' : JetBound n W (Complex.exp ∘ a) (D*2^n) :=
    MotionFamily.jet_restrict hA hW hS inter_subset_left
  have hψ : JetBound n W ψ (‖L'‖*(2:ℝ)^n*J*(D*2^n)) :=
    hc.bilinear L' hA' hW
  have hf : JetBound n U (ψ ∘ L₀) (‖L'‖*(2:ℝ)^n*J*(D*2^n)) :=
    hψ.affine L₀.toContinuousAffineMap hW hU hm hL₀
  have hExt' (z : ℝ³ × Q) (hz : z ∈ U) : f z = ψ (L₀ z) ∧ E z = 0 := by
    have hLz : L₀ z = (ε • z.1,z.2) := rfl
    have hsep (s : ℝ) : r < ‖ε • z.1 - γ s z.2‖ := by
      have hs := hSep (L₀ z) (hm hz) s
      rw [hLz] at hs
      exact hs
    have H := hExt z.1 z.2 hz.1.2 hsep
    rw [hLz]
    change f (z.1,z.2) = loopPhase L (γ · z.2) (ε • z.1) * Complex.exp (a (ε • z.1,z.2)) ∧
      E (z.1,z.2) = 0
    exact H
  have hEq : EqOn f (ψ ∘ L₀) U := fun z hz ↦ (hExt' z hz).1
  have hzero : EqOn E (0 : (ℝ³ × Q) → ℂ) U := fun z hz ↦ (hExt' z hz).2
  have hRel₁ : iteratedFDerivWithin ℝ k f S (x,v) =
      iteratedFDerivWithin ℝ k (ψ ∘ L₀) U (x,v) :=
    ((iteratedFDerivWithin_congr_set (𝕜 := ℝ) (f := f) hset k).symm).trans
      (hEq.iteratedFDerivWithin k hpU)
  have hRel₂ : iteratedFDerivWithin ℝ k E S (x,v) =
      iteratedFDerivWithin ℝ k (0 : (ℝ³ × Q) → ℂ) U (x,v) :=
    ((iteratedFDerivWithin_congr_set (𝕜 := ℝ) (f := E) hset k).symm).trans
      (hzero.iteratedFDerivWithin k hpU)
  refine ⟨?_,?_⟩
  · rw [hRel₁]
    exact hf.bound k hk _ hpU
  · rw [hRel₂]
    simp

end GPFilament.StageResidualFamily

end
