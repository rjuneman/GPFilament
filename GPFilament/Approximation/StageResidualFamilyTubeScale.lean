/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageResidualFamilyTube
import GPFilament.Approximation.DefectIncrementBounds

/-! # Rescaling the parameter in the compressed tube chart -/

@[expose] public noncomputable section

open Set Metric Function Filter ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.StageResidualFamily

open PhaseKernel TransferSymbol

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Fiber" => ℝ × ℝ²

variable {Q F : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Rescaling the family parameter absorbs growth in the parameter column of the chart. -/
theorem tube_compressed_transfer_scaled (N : ℕ) {B C D : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) :
    ∃ J ≥ 0, ∀ {ε R M G : ℝ} {K : Set Q} {X : Fiber × Q → ℝ³}
      {u : (ℝ × Q) × ℝ² → F} {f : ℝ³ × Q → F} {a : Fiber} {v : Q},
      0 < ε → ε ≤ 1 → 1 ≤ G → Convex ℝ K → UniqueDiffOn ℝ K → v ∈ K →
      a.2 ∈ ball 0 (ε*R) →
      let U := (univ : Set ℝ) ×ˢ ball (0:ℝ²) (ε*R)
      let S := U ×ˢ K
      ContDiffOn ℝ ∞ X S →
      JetBound N S (fun z ↦ fiberDeriv X U K z) B →
      JetBound N S (fun z ↦ ε⁻¹ • (fderivWithin ℝ X S z).comp (inr ℝ Fiber Q)) (C*G) →
      (∀ z ∈ S, ∃ e : Fiber ≃L[ℝ] ℝ³,
        fiberDeriv X U K z = (e : Fiber →L[ℝ] ℝ³) ∧ ‖(e.symm : ℝ³ →L[ℝ] Fiber)‖ ≤ D) →
      JetBound N (((univ : Set ℝ) ×ˢ K) ×ˢ ball (0:ℝ²) R) u M →
      ContDiffOn ℝ ∞ f (univ ×ˢ K) →
      (∀ z ∈ S, f (ε⁻¹ • X z,z.2) = u ((z.1.1,z.2),ε⁻¹ • z.1.2)) →
      ∀ k ≤ N, ‖iteratedFDerivWithin ℝ k f (univ ×ˢ K) (ε⁻¹ • X (a,v),v)‖ ≤ J*M*G^N := by
  obtain ⟨J,hJ,h⟩ := tube_compressed_transfer (Q := Q) (F := F) N (D := D) hB hC
  refine ⟨J,hJ,?_⟩
  intro ε R M G K X u f a v he he₁ hG hKc hK hv ha U S hX hB' hC' hInv hu hf heq k hk
  have hg : 0 < G := zero_lt_one.trans_le hG
  let e : Q ≃L[ℝ] Q :=
    { toFun := fun q ↦ G⁻¹ • q
      invFun := fun q ↦ G • q
      left_inv := fun q ↦ by simp [smul_smul,hg.ne']
      right_inv := fun q ↦ by simp [smul_smul,hg.ne']
      map_add' := fun p q ↦ smul_add _ _ _
      map_smul' := fun c q ↦ by simp [smul_smul,mul_comm]
      continuous_toFun := continuous_id.const_smul _
      continuous_invFun := continuous_id.const_smul _ }
  let K' := e ⁻¹' K
  let T := U ×ˢ K'
  have hK'u := e.uniqueDiffOn_preimage_iff.mpr hK
  have hK'c : Convex ℝ K' := hKc.linear_preimage e.toLinearMap
  have hv' : e.symm v ∈ K' := by simpa [K'] using hv
  have hS : UniqueDiffOn ℝ S := (isOpen_univ.prod isOpen_ball).uniqueDiffOn.prod hK
  have hT : UniqueDiffOn ℝ T := (isOpen_univ.prod isOpen_ball).uniqueDiffOn.prod hK'u
  let A (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : E × Q →L[ℝ] E × Q :=
    (fst ℝ E Q).prod (e.toContinuousLinearMap.comp (snd ℝ E Q))
  have hA (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : ‖A E‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
    change max ‖x.1‖ ‖G⁻¹ • x.2‖ ≤ 1*‖x‖
    simp only [one_mul,Prod.norm_def,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hg.le)]
    exact max_le_max le_rfl (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hG))
  let Y := X ∘ A Fiber
  have hAm : MapsTo (A Fiber) T S := fun _ hz ↦ ⟨hz.1,hz.2⟩
  have hY : ContDiffOn ℝ ∞ Y T := hX.comp (A Fiber).contDiff.contDiffOn hAm
  have hYd (z : Fiber × Q) (hz : z ∈ T) :
      fderivWithin ℝ Y T z = (fderivWithin ℝ X S (A Fiber z)).comp (A Fiber) :=
    (((hX _ (hAm hz)).differentiableWithinAt (by simp)).hasFDerivWithinAt.comp _
      (A Fiber).hasFDerivAt.hasFDerivWithinAt hAm).fderivWithin (hT z hz)
  have hFiber (z : Fiber × Q) (hz : z ∈ T) :
      fiberDeriv Y U K' z = fiberDeriv X U K (A Fiber z) := by
    change (fderivWithin ℝ Y T z).comp _ = _
    rw [hYd z hz]
    apply ContinuousLinearMap.ext
    intro x
    change fderivWithin ℝ X S (A Fiber z) (x,G⁻¹ • (0:Q)) = fderivWithin ℝ X S (A Fiber z) (x,0)
    rw [smul_zero]
  have hBY := (hB'.affine (A Fiber).toContinuousAffineMap hS hT hAm (hA Fiber)).congr
    (fun z hz ↦ hFiber z hz)
  have hCY : JetBound N T (fun z ↦ ε⁻¹ • (fderivWithin ℝ Y T z).comp (inr ℝ Fiber Q)) C := by
    have hCol := DefectIncrement.scale_jet hT
      (hC'.affine (A Fiber).toContinuousAffineMap hS hT hAm (hA Fiber)) G⁻¹
    rw [abs_of_pos (inv_pos.mpr hg),mul_comm C G,← mul_assoc,inv_mul_cancel₀ hg.ne',one_mul] at hCol
    refine hCol.congr (fun z hz ↦ ?_)
    rw [hYd z hz]
    apply ContinuousLinearMap.ext
    intro x
    change ε⁻¹ • fderivWithin ℝ X S (A Fiber z) (0,G⁻¹ • x) =
      G⁻¹ • (ε⁻¹ • fderivWithin ℝ X S (A Fiber z) (0,x))
    rw [show (0,G⁻¹ • x) = G⁻¹ • ((0,x) : Fiber × Q) by simp,map_smul,smul_comm G⁻¹]
  have hI (z : Fiber × Q) (hz : z ∈ T) : ∃ η : Fiber ≃L[ℝ] ℝ³,
      fiberDeriv Y U K' z = (η : Fiber →L[ℝ] ℝ³) ∧ ‖(η.symm : ℝ³ →L[ℝ] Fiber)‖ ≤ D := by
    rw [hFiber z hz]
    exact hInv (A Fiber z) (hAm hz)
  let A' : (ℝ × Q) × ℝ² →L[ℝ] (ℝ × Q) × ℝ² :=
    ((A ℝ).comp (fst ℝ (ℝ × Q) ℝ²)).prod (snd ℝ (ℝ × Q) ℝ²)
  have hA' : ‖A'‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro x
    change max ‖A ℝ x.1‖ ‖x.2‖ ≤ 1*‖x‖
    rw [one_mul,Prod.norm_def]
    exact max_le_max (((A ℝ).le_opNorm x.1).trans (mul_le_of_le_one_left (norm_nonneg _) (hA ℝ))) le_rfl
  have hU := hu.affine A'.toContinuousAffineMap
    ((uniqueDiffOn_univ.prod hK).prod isOpen_ball.uniqueDiffOn)
    ((uniqueDiffOn_univ.prod hK'u).prod isOpen_ball.uniqueDiffOn)
    (fun z hz ↦ ⟨⟨hz.1.1,hz.1.2⟩,hz.2⟩) hA'
  let g := f ∘ A ℝ³
  have hD₁ : UniqueDiffOn ℝ ((univ : Set ℝ³) ×ˢ K) := uniqueDiffOn_univ.prod hK
  have hD₂ : UniqueDiffOn ℝ ((univ : Set ℝ³) ×ˢ K') := uniqueDiffOn_univ.prod hK'u
  have hAm' : MapsTo (A ℝ³) (univ ×ˢ K') (univ ×ˢ K) := fun z hz ↦ ⟨mem_univ _,hz.2⟩
  have hgSmooth : ContDiffOn ℝ ∞ g (univ ×ˢ K') := hf.comp (A ℝ³).contDiff.contDiffOn hAm'
  have h' := h he he₁ hK'c hK'u hv' ha hY hBY hCY hI hU hgSmooth
    (fun z hz ↦ heq (A Fiber z) (hAm hz)) k hk
  let L : ℝ³ × Q →L[ℝ] ℝ³ × Q :=
    (fst ℝ ℝ³ Q).prod (e.symm.toContinuousLinearMap.comp (snd ℝ ℝ³ Q))
  have hL : ‖L‖ ≤ G := by
    refine opNorm_le_bound _ hg.le fun x ↦ ?_
    change max ‖x.1‖ ‖G • x.2‖ ≤ G*‖x‖
    simp only [Prod.norm_def,norm_smul,Real.norm_of_nonneg hg.le]
    exact max_le ((le_mul_of_one_le_left (norm_nonneg _) hG).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hg.le))
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hg.le)
  have hLm : MapsTo L (univ ×ˢ K) (univ ×ˢ K') :=
    fun z hz ↦ ⟨mem_univ _,by simpa [K',L] using hz.2⟩
  have hEq : g ∘ L = f := by
    funext z
    change f (z.1,e (e.symm z.2)) = f z
    rw [e.apply_symm_apply]
  have hAt : (A Fiber) (a,e.symm v) = (a,v) := by
    change (a,e (e.symm v)) = _
    rw [e.apply_symm_apply]
  rw [show Y (a,e.symm v) = X (a,v) from congrArg X hAt] at h'
  have hb' := affine_iterated_bound L.toContinuousAffineMap hD₂ hD₁ hLm
    (show (ε⁻¹ • X (a,v),v) ∈ (univ : Set ℝ³) ×ˢ K from ⟨mem_univ _,hv⟩)
    (hgSmooth.of_le (by simp : (k : ℕ∞ω) ≤ ∞))
  change ‖iteratedFDerivWithin ℝ k (g ∘ L) (univ ×ˢ K) (ε⁻¹ • X (a,v),v)‖ ≤
    ‖iteratedFDerivWithin ℝ k g (univ ×ˢ K') (ε⁻¹ • X (a,v),e.symm v)‖ * ‖L‖^k at hb'
  rw [hEq] at hb'
  exact hb'.trans (mul_le_mul h'
    ((pow_le_pow_left₀ (norm_nonneg _) hL _).trans (pow_le_pow_right₀ hG hk))
    (by positivity) (mul_nonneg hJ hu.nonneg))

end GPFilament.StageResidualFamily

end
