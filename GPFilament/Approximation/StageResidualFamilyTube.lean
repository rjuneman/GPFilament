/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageResidualFamilyTransfer
public import GPFilament.Approximation.ChartForcingInputs

/-! # The compressed tube chart with a fixed-scale parameter -/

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

/-- The parameter derivative of the chart must be bounded after division by the spatial scale.
A derivative of the compressed field can then be taken in any joint direction. -/
theorem tube_compressed_transfer (N : ℕ) {B C D : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) :
    ∃ J ≥ 0, ∀ {ε R M : ℝ} {K : Set Q} {X : Fiber × Q → ℝ³}
      {u : (ℝ × Q) × ℝ² → F} {f : ℝ³ × Q → F} {a : Fiber} {v : Q},
      0 < ε → ε ≤ 1 → Convex ℝ K → UniqueDiffOn ℝ K → v ∈ K →
      a.2 ∈ ball 0 (ε*R) →
      let U := (univ : Set ℝ) ×ˢ ball (0:ℝ²) (ε*R)
      let S := U ×ˢ K
      ContDiffOn ℝ ∞ X S →
      JetBound N S (fun z ↦ fiberDeriv X U K z) B →
      JetBound N S (fun z ↦ ε⁻¹ • (fderivWithin ℝ X S z).comp (inr ℝ Fiber Q)) C →
      (∀ z ∈ S, ∃ e : Fiber ≃L[ℝ] ℝ³,
        fiberDeriv X U K z = (e : Fiber →L[ℝ] ℝ³) ∧ ‖(e.symm : ℝ³ →L[ℝ] Fiber)‖ ≤ D) →
      JetBound N (((univ : Set ℝ) ×ˢ K) ×ˢ ball (0:ℝ²) R) u M →
      ContDiffOn ℝ ∞ f (univ ×ˢ K) →
      (∀ z ∈ S, f (ε⁻¹ • X z,z.2) = u ((z.1.1,z.2),ε⁻¹ • z.1.2)) →
      ∀ k ≤ N, ‖iteratedFDerivWithin ℝ k f (univ ×ˢ K) (ε⁻¹ • X (a,v),v)‖ ≤ J*M := by
  let L₁ : (Fiber →L[ℝ] ℝ³) →L[ℝ] (Fiber × Q →L[ℝ] ℝ³) :=
    (compL ℝ (Fiber × Q) Fiber ℝ³).flip (fst ℝ Fiber Q)
  let L₂ : (Q →L[ℝ] ℝ³) →L[ℝ] (Fiber × Q →L[ℝ] ℝ³) :=
    (compL ℝ (Fiber × Q) Q ℝ³).flip (snd ℝ Fiber Q)
  obtain ⟨J,hJ,h⟩ := transfer_of_derivative (H := Fiber) (E := ℝ³) (Q := Q) (F := F)
    N (D := D) (B := ‖L₁‖*B+‖L₂‖*C) (by positivity)
  refine ⟨J,hJ,?_⟩
  intro ε R M K X u f a v he he₁ hKc hK hv ha U S hX hB' hC' hInv hu hf heq k hk
  let T (z : Fiber × Q) := (ε • z.1 + a,z.2)
  let L := (ε • fst ℝ Fiber Q).prod (snd ℝ Fiber Q)
  let A := L.toContinuousAffineMap + ContinuousAffineMap.const ℝ (Fiber × Q) (a,0)
  have hA (z : Fiber × Q) : A z = T z := by
    change (ε • z.1+a,z.2+0) = _
    rw [add_zero]
  have hA' : A.contLinear = L := by
    change L + 0 = L
    rw [add_zero]
  let U' : Set Fiber := (fun z : Fiber ↦ ε • z + a) ⁻¹' U
  have hUo : IsOpen U := isOpen_univ.prod isOpen_ball
  have hUc : Convex ℝ U := convex_univ.prod (convex_ball ..)
  have hU'o : IsOpen U' := hUo.preimage (by fun_prop)
  have hU'c : Convex ℝ U' := hUc.affine_preimage
    ((ε • ContinuousLinearMap.id ℝ Fiber).toContinuousAffineMap + ContinuousAffineMap.const ℝ Fiber a).toAffineMap
  have h0 : (0:Fiber) ∈ U' := by
    change ε • (0:Fiber) + a ∈ U
    simpa only [smul_zero,zero_add] using (show a ∈ U from ⟨mem_univ _,ha⟩)
  let S' := U' ×ˢ K
  have hS : UniqueDiffOn ℝ S := hUo.uniqueDiffOn.prod hK
  have hs' : UniqueDiffOn ℝ S' := hU'o.uniqueDiffOn.prod hK
  have hm : MapsTo A S' S := fun z hz ↦ by
    rw [hA]
    exact ⟨hz.1,hz.2⟩
  have hn : ‖A.contLinear‖ ≤ 1 := by
    rw [hA']
    apply opNorm_le_bound _ zero_le_one
    intro z
    change max ‖ε • z.1‖ ‖z.2‖ ≤ 1*‖z‖
    simp only [one_mul,Prod.norm_def,norm_smul,Real.norm_of_nonneg he.le]
    exact max_le_max (mul_le_of_le_one_left (le_max_of_le_left (norm_nonneg _)) he₁) le_rfl
  let Y : Fiber × Q → ℝ³ := fun z ↦ ε⁻¹ • X (A z)
  have hY : ContDiffOn ℝ ∞ Y S' := (hX.comp A.contDiff.contDiffOn hm).const_smul _
  have hYd (z : Fiber × Q) (hz : z ∈ S') :
      fderivWithin ℝ Y S' z = ε⁻¹ • (fderivWithin ℝ X S (A z)).comp L := by
    have Hres := (hX.differentiableOn (by simp) _ (hm hz)).hasFDerivWithinAt
    have J := Hres.comp z A.hasFDerivAt.hasFDerivWithinAt hm
    change fderivWithin ℝ (ε⁻¹ • (X ∘ A)) S' z = _
    simpa only [hA'] using (J.const_smul ε⁻¹).fderivWithin (hs' z hz)
  have heg (z : Fiber × Q) (hz : z ∈ S') :
      fderivWithin ℝ Y S' z =
        L₁ (fiberDeriv X U K (A z)) + L₂ (ε⁻¹ • (fderivWithin ℝ X S (A z)).comp (inr ℝ Fiber Q)) := by
    rw [hYd z hz]
    apply ContinuousLinearMap.ext
    intro x
    let D' := fderivWithin ℝ X S (A z)
    change ε⁻¹ • D' (ε • x.1,x.2) = D' (x.1,0) + ε⁻¹ • D' (0,x.2)
    rw [show (ε • x.1,x.2) = ε • (x.1,(0:Q)) + (0,x.2) by
      exact Prod.ext (add_zero _).symm (by simp),map_add,map_smul,smul_add,smul_smul,inv_mul_cancel₀ he.ne',one_smul]
  have hdY : JetBound N S' (fderivWithin ℝ Y S') (‖L₁‖*B+‖L₂‖*C) :=
    ((((hB'.affine A hS hs' hm hn).clm L₁ hs').add ((hC'.affine A hS hs' hm hn).clm L₂ hs') hs')).congr heg
  have hInvY (z : Fiber × Q) (hz : z ∈ S') : ∃ e : Fiber ≃L[ℝ] ℝ³,
      fiberDeriv Y U' K z = (e : Fiber →L[ℝ] ℝ³) ∧ ‖(e.symm : ℝ³ →L[ℝ] Fiber)‖ ≤ D := by
    obtain ⟨e,heq,heB⟩ := hInv (A z) (hm hz)
    refine ⟨e,?_,heB⟩
    rw [← heq]
    change (fderivWithin ℝ Y S' z).comp (inl ℝ Fiber Q) = _
    rw [hYd z hz]
    apply ContinuousLinearMap.ext
    intro x
    let D' := fderivWithin ℝ X S (A z)
    change ε⁻¹ • D' (ε • x,0) = D' (x,0)
    rw [show (ε • x,(0:Q)) = ε • (x,(0:Q)) by simp, map_smul,smul_smul,inv_mul_cancel₀ he.ne',one_smul]
  let P₀ : Fiber × Q →L[ℝ] (ℝ × Q) × ℝ² :=
    (((ε • (fst ℝ ℝ ℝ²).comp (fst ℝ Fiber Q)).prod (snd ℝ Fiber Q)).prod
      ((snd ℝ ℝ ℝ²).comp (fst ℝ Fiber Q)))
  let P' := P₀.toContinuousAffineMap + ContinuousAffineMap.const ℝ (Fiber × Q) ((a.1,0),ε⁻¹ • a.2)
  have hP (z : Fiber × Q) : P' z = ((ε*z.1.1+a.1,z.2),z.1.2+ε⁻¹ • a.2) := by
    change ((ε*z.1.1+a.1,z.2+0),z.1.2+ε⁻¹ • a.2) = _
    rw [add_zero]
  have hpN : ‖P'.contLinear‖ ≤ 1 := by
    change ‖P₀+0‖ ≤ 1
    rw [add_zero]
    apply opNorm_le_bound _ zero_le_one
    intro z
    change max (max ‖ε*z.1.1‖ ‖z.2‖) ‖z.1.2‖ ≤ 1*‖z‖
    simp only [one_mul,Prod.norm_def,norm_mul,Real.norm_of_nonneg he.le]
    exact max_le (max_le ((mul_le_of_le_one_left (norm_nonneg _) he₁).trans
      ((le_max_left _ _).trans (le_max_left _ _))) (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_left _ _))
  have hPt (z : Fiber × Q) : P' z = (((A z).1.1,(A z).2),ε⁻¹ • (A z).1.2) := by
    rw [hP,hA]
    change ((ε*z.1.1+a.1,z.2),z.1.2+ε⁻¹ • a.2) = ((ε*z.1.1+a.1,z.2),ε⁻¹ • (ε • z.1.2+a.2))
    rw [smul_add,smul_smul,inv_mul_cancel₀ he.ne',one_smul]
  have hPm : MapsTo P' S' (((univ : Set ℝ) ×ˢ K) ×ˢ ball (0:ℝ²) R) := by
    intro z hz
    rw [hPt]
    refine ⟨⟨mem_univ _,(hm hz).2⟩,?_⟩
    have hz' := mem_ball_zero_iff.mp (hm hz).1.2
    rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr he.le),← div_eq_inv_mul,div_lt_iff₀ he]
    exact hz'.trans_le (mul_comm _ _).le
  have hUjet := hu.affine P' ((uniqueDiffOn_univ.prod hK).prod isOpen_ball.uniqueDiffOn) hs' hPm hpN
  have hEq : EqOn (f ∘ forward Y) (u ∘ P') S' := fun z hz ↦ by
    rw [Function.comp_apply,Function.comp_apply,hPt]
    rw [show forward Y z = (ε⁻¹ • X (A z),(A z).2) by
      change (ε⁻¹ • X (A z), z.2) = _
      rw [hA]]
    exact heq (A z) (hm hz)
  have Hres := h hU'o hU'c hKc hK h0 hv hY hdY hInvY hUjet hf hEq k hk
  have h0' : forward Y ((0:Fiber),v) = (ε⁻¹ • X (a,v),v) := by
    unfold forward Y
    rw [hA]
    change (ε⁻¹ • X (ε • (0:Fiber)+a,v), v) = _
    rw [smul_zero,zero_add]
  rwa [h0'] at Hres

end GPFilament.StageResidualFamily

end
