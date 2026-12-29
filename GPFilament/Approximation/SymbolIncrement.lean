/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.Elliptic
import GPFilament.Approximation.UpdateBounds
import GPFilament.Phase.Derivatives

/-! # Symbol increments on a parameter interval -/

@[expose] public noncomputable section

open Set Metric Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament

open SymbolCalculus PhaseKernel
open ProfileUpdate (symbol_congr)

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

private theorem increment {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {J : Set P} {A B p : ℝ} {D : Set ℝ²} {m : ℕ}
    (hu : UniqueDiffOn ℝ J) (hD : IsOpen D) (hA : 0 < A)
    {f : (P × ℝ) → ℝ² → E} (hf : IsSymbol (m+1) B p (J ×ˢ Icc 0 A) D f) :
    IsSymbol m (A*B) p J D (fun v y ↦ f (v,A) y - f (v,0) y) := by
  let L : (P × ℝ²) →L[ℝ] (P × ℝ) × ℝ² :=
    ((fst ℝ P ℝ²).prod 0).prod (snd ℝ P ℝ²)
  let F (t : ℝ) : (P × ℝ²) →ᴬ[ℝ] (P × ℝ) × ℝ² :=
    { toFun := fun x ↦ ((x.1,t),x.2)
      linear := L.toLinearMap
      map_vadd' := fun x y ↦ by
        simp [L,Prod.add_def]
      cont := (continuous_fst.prodMk continuous_const).prodMk continuous_snd }
  have f_apply (t : ℝ) (x : P × ℝ²) : F t x = ((x.1,t),x.2) := rfl
  have f_map {t : ℝ} (ht : t ∈ Icc 0 A) : MapsTo (F t) (J ×ˢ D) ((J ×ˢ Icc 0 A) ×ˢ D) := by
    intro x hx
    rw [f_apply]
    exact ⟨⟨hx.1,ht⟩,hx.2⟩
  have h0 : (0:ℝ) ∈ Icc 0 A := ⟨le_rfl,hA.le⟩
  have h1 : A ∈ Icc 0 A := ⟨hA.le,le_rfl⟩
  refine ⟨(hf.smooth.comp (F A).contDiff.contDiffOn (f_map h1)).sub
    (hf.smooth.comp (F 0).contDiff.contDiffOn (f_map h0)),?_⟩
  intro v hv y hy n hn
  let S := domain J D y
  let U := domain (J ×ˢ Icc 0 A) D y
  let g := uncurry f ∘ rescale y
  have hs : UniqueDiffOn ℝ S := domain_uniqueDiff hu hD y
  have hu' : UniqueDiffOn ℝ U := domain_uniqueDiff (hu.prod (uniqueDiffOn_Icc hA)) hD y
  have hg : ContDiffOn ℝ ∞ g U := smooth_rescale hf.smooth y
  have hx : (v,0) ∈ S := center_mem hv hy
  let q (t : ℝ) : (P × ℝ) × ℝ² := ((v,t),0)
  have hq : MapsTo q (Icc 0 A) U := fun t ht ↦ center_mem ⟨hv,ht⟩ hy
  let d (t : ℝ) := iteratedFDerivWithin ℝ n g U (q t)
  let L' := (0 : ℝ →L[ℝ] P).prod (ContinuousLinearMap.id ℝ ℝ) |>.prod (0 : ℝ →L[ℝ] ℝ²)
  have hq' (t : ℝ) : HasFDerivAt q L' t :=
    (((hasFDerivAt_const v t).prodMk (ContinuousLinearMap.id ℝ ℝ).hasFDerivAt).prodMk
      (hasFDerivAt_const (0:ℝ²) t))
  have hL' : ‖L'‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro t
    change ‖(((0,t),0) : (P × ℝ) × ℝ²)‖ ≤ 1*‖t‖
    simp [Prod.norm_def]
  have hdn := hg.differentiableOn_iteratedFDerivWithin (by simp : (n : ℕ∞ω) < ∞) hu'
  have dd (t : ℝ) (ht : t ∈ Icc 0 A) : HasFDerivWithinAt d
      ((fderivWithin ℝ (iteratedFDerivWithin ℝ n g U) U (q t)).comp L') (Icc 0 A) t := (hdn _ (hq ht)).hasFDerivWithinAt.comp t
    (hq' t).hasFDerivWithinAt hq
  have hdiff : DifferentiableOn ℝ d (Icc 0 A) := fun t ht ↦ (dd t ht).differentiableWithinAt
  have hb : ‖d A - d 0‖ ≤ (B * scale y ^ p)*A := by
    simpa only [sub_zero,Real.norm_of_nonneg hA.le] using
      (convex_Icc (0:ℝ) A).norm_image_sub_le_of_norm_fderivWithin_le hdiff (fun t ht ↦ by
        rw [(dd t ht).fderivWithin (uniqueDiffOn_Icc hA _ ht)]
        apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
        rw [norm_fderivWithin_iteratedFDerivWithin]
        exact (mul_le_of_le_one_right (norm_nonneg _) hL').trans
          (symbol_bound hf ⟨hv,ht⟩ hy (by omega))) h0 h1
  have hL : ‖L‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro x
    change ‖(((x.1,0),x.2) : (P × ℝ) × ℝ²)‖ ≤ 1*‖x‖
    simp [Prod.norm_def]
  have hm {t : ℝ} (ht : t ∈ Icc 0 A) : MapsTo (F t) S U := by
    intro x hx
    rw [f_apply]
    exact ⟨⟨hx.1,ht⟩,hx.2⟩
  have hjet {t : ℝ} (ht : t ∈ Icc 0 A) :
      iteratedFDerivWithin ℝ n (g ∘ F t) S (v,0) =
        (d t).compContinuousLinearMap (fun _ ↦ L) :=
    affine_iterated (F t) hu' hs (hm ht) hx (hg.of_le (by simp))
  change ‖iteratedFDerivWithin ℝ n (fun x ↦ (g ∘ F A) x - (g ∘ F 0) x) S (v,0)‖ ≤ _
  rw [fun_iteratedFDerivWithin_sub_apply
    (((hg.comp (F A).contDiff.contDiffOn (hm h1)).of_le (by simp)) _ hx)
    (((hg.comp (F 0).contDiff.contDiffOn (hm h0)).of_le (by simp)) _ hx)
    hs hx,hjet h1,hjet h0]
  let C : (((P × ℝ) × ℝ²) [×n]→L[ℝ] E) →L[ℝ] ((P × ℝ²) [×n]→L[ℝ] E) :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin n ↦ L)
  change ‖C (d A) - C (d 0)‖ ≤ _
  rw [← map_sub]
  change ‖(d A - d 0).compContinuousLinearMap (fun _ ↦ L)‖ ≤ _
  have hh := ContinuousMultilinearMap.norm_compContinuousLinearMap_le (d A - d 0) (fun _ ↦ L)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hh
  exact (hh.trans ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)).trans hb)).trans_eq (by unfold scale; ring)

/-- A7: the change of a symbol along a parameter `σ ∈ [0, A]` has the factor `A`. -/
theorem symbol_increment (w : ℝ → ℝ) (m : ℕ) (a b : ℝ) : ∃ C : ℝ, ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {K : Set P} {T A B R : ℝ} {h : ℝ × (ℝ × (P × ℝ)) → ℝ² → ℂ},
    0 < T → 0 < A → Convex ℝ K → UniqueDiffOn ℝ K → IsFieldSymbol w (m + 1) B a b (univ ×ˢ (Icc 0 T ×ˢ (K ×ˢ Icc 0 A))) R h →
      IsFieldSymbol w m (C * A * B) a b (univ ×ˢ (Icc 0 T ×ˢ K)) R (fun v y ↦ h (v.1, (v.2.1, (v.2.2, A))) y - h (v.1, (v.2.1, (v.2.2, 0))) y) := by
  refine ⟨1,?_⟩
  intro P _ _ K T A B R h hT hA _ hK hf
  let J := (univ : Set ℝ) ×ˢ (Icc 0 T ×ˢ K)
  let J' := (univ : Set ℝ) ×ˢ (Icc 0 T ×ˢ (K ×ˢ Icc 0 A))
  let L : ((ℝ × (ℝ × P)) × ℝ) →L[ℝ] (ℝ × (ℝ × (P × ℝ))) :=
    let p := fst ℝ (ℝ × (ℝ × P)) ℝ
    (fst ℝ ℝ (ℝ × P) |>.comp p).prod
      ((fst ℝ ℝ P |>.comp ((snd ℝ ℝ (ℝ × P)).comp p)).prod
        (((snd ℝ ℝ P).comp ((snd ℝ ℝ (ℝ × P)).comp p)).prod (snd ℝ _ _)))
  have hL : ‖L‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro x
    change ‖(x.1.1,(x.1.2.1,(x.1.2.2,x.2)))‖ ≤ 1*‖x‖
    simp only [Prod.norm_def,one_mul]
    rw [max_assoc,max_assoc]
  have hmap : MapsTo L (J ×ˢ Icc 0 A) J' :=
    fun x hx ↦ ⟨hx.1.1,hx.1.2.1,hx.1.2.2,hx.2⟩
  have hu : UniqueDiffOn ℝ J := uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc hT).prod hK)
  have hu' : UniqueDiffOn ℝ J' := uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc hT).prod (hK.prod (uniqueDiffOn_Icc hA)))
  have lift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ} {D : Set ℝ²}
      (hD : IsOpen D) {f : (ℝ × (ℝ × (P × ℝ))) → ℝ² → E}
      (hf : IsSymbol (m+1) B p J' D f) :
      IsSymbol m (A*B) p J D (fun v y ↦ f (L (v,A)) y - f (L (v,0)) y) := by
    have H : IsSymbol (m+1) B p (J ×ˢ Icc 0 A) D (fun v y ↦ f (L v) y) := by
      let F := L.prodMap (ContinuousLinearMap.id ℝ ℝ²)
      have hm : MapsTo F ((J ×ˢ Icc 0 A) ×ˢ D) (J' ×ˢ D) := fun x hx ↦ ⟨hmap hx.1,hx.2⟩
      refine ⟨hf.smooth.comp F.contDiff.contDiffOn hm,?_⟩
      intro v hv y hy n hn
      have hF : ‖F‖ ≤ 1 := by
        apply opNorm_le_bound _ zero_le_one
        intro x
        rw [one_mul]
        exact max_le ((L.le_opNorm x.1).trans
          ((mul_le_of_le_one_left (norm_nonneg _) hL).trans (norm_fst_le x))) (norm_snd_le x)
      have H := affine_iterated_bound (n := n) F.toContinuousAffineMap
        (domain_uniqueDiff hu' hD y) (domain_uniqueDiff (hu.prod (uniqueDiffOn_Icc hA)) hD y)
        (fun x hx ↦ ⟨hmap hx.1,hx.2⟩) (center_mem hv hy) ((smooth_rescale hf.smooth y).of_le (by simp))
      exact H.trans ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hF)).trans
        (symbol_bound hf (hmap hv) hy hn))
    exact increment hu hD hA H
  let D : Set ℝ² := {y | 1 < ‖y‖ ∧ ‖y‖ < R}
  have hD : IsOpen D := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  refine ⟨?_,?_,?_⟩
  · rw [one_mul]
    exact symbol_congr (lift isOpen_ball hf.core) (fun _ _ ↦ rfl)
  · have H := lift hD hf.phase
    rw [one_mul]
    exact symbol_congr H (fun z hz ↦ by simp [GLSolvability.psi,sub_div,Complex.sub_re]; rfl)
  · have H := lift hD hf.amplitude
    rw [one_mul]
    exact symbol_congr H (fun z hz ↦ by simp [GLSolvability.psi,sub_div,Complex.sub_im]; rfl)

end GPFilament

end
