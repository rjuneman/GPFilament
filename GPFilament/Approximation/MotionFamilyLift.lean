/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.MotionFamilyOperator
public import GPFilament.Planar.InverseCompactCurry
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Topology.Algebra.Module.Multilinear.Topology

/-! # Lifting derivative estimates to continuous functions and operators -/

@[expose] public noncomputable section

open Set Filter Function Metric ContinuousLinearMap Asymptotics
open scoped ContDiff Topology

set_option maxSynthPendingDepth 8

namespace GPFilament.MotionFamily

open PhaseKernel

variable {P X E F W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup W] [Module ℝ W]

theorem compactCurry_bound {K : Set P} {V : Set X} [CompactSpace V]
    (hK : Convex ℝ K) (hKu : UniqueDiffOn ℝ K) (hV : IsCompact V) (hVu : UniqueDiffOn ℝ V)
    {G : P × X → F} {n : ℕ} {B : ℝ} (h : JetBound n (K ×ˢ V) G B) :
    JetBound n K (compactCurry h.smooth.continuousOn) B := by
  have hs := contDiffOn_compactCurry hK hKu hV hVu h.smooth
  refine ⟨h.nonneg,hs,?_⟩
  intro j hj a ha
  induction j generalizing F G n with
  | zero =>
    rw [norm_iteratedFDerivWithin_zero]
    apply (ContinuousMap.norm_le _ h.nonneg).mpr
    intro x
    rw [compactCurry_apply h.smooth.continuousOn ha]
    simpa only [norm_iteratedFDerivWithin_zero] using h.bound 0 (Nat.zero_le _) (a,x.val) ⟨ha,x.property⟩
  | succ j ih =>
    let L₁ : ((P × X) →L[ℝ] F) →L[ℝ] (P →L[ℝ] F) :=
      (ContinuousLinearMap.compL ℝ P (P × X) F).flip (ContinuousLinearMap.inl ℝ P X)
    have hL₁ : ‖L₁‖ ≤ 1 := L₁.opNorm_le_bound zero_le_one fun A ↦ by
      change ‖A.comp (inl ℝ P X)‖ ≤ _
      exact (A.opNorm_comp_le _).trans ((mul_le_of_le_one_right (norm_nonneg _) (norm_inl_le_one ℝ P X)).trans_eq (one_mul _).symm)
    let D (z : P × X) := L₁ (fderivWithin ℝ G (K ×ˢ V) z)
    have hD₀ : JetBound j (K ×ˢ V) (fderivWithin ℝ G (K ×ˢ V)) B := by
      refine ⟨h.nonneg,h.smooth.fderivWithin (hKu.prod hVu) (by simp),?_⟩
      intro i hi x hx
      rw [norm_iteratedFDerivWithin_fderivWithin (hKu.prod hVu) hx]
      exact h.bound (i+1) (by omega) x hx
    have hD : JetBound j (K ×ˢ V) D B :=
      (hD₀.clm L₁ (hKu.prod hVu)).mono (mul_le_of_le_one_left h.nonneg hL₁)
    have hd (p : P) (hp : p ∈ K) (x : X) (hx : x ∈ V) :
        HasFDerivWithinAt (fun b ↦ G (b,x)) (D (p,x)) K p := by
      have H := (h.smooth (p,x) ⟨hp,hx⟩).differentiableWithinAt (by simp) |>.hasFDerivWithinAt
      have hi : HasFDerivAt (fun b : P ↦ (b,x)) (inl ℝ P X) p :=
        (hasFDerivAt_id p).prodMk (hasFDerivAt_const x p)
      exact H.comp p hi.hasFDerivWithinAt (fun b hb ↦ show (b,x) ∈ K ×ˢ V from ⟨hb,hx⟩)
    have he : EqOn (fderivWithin ℝ (compactCurry h.smooth.continuousOn) K)
        (continuousMapApply ∘ compactCurry hD.smooth.continuousOn) K := fun p hp ↦
      (hasFDerivWithinAt_compactCurry hK hV h.smooth.continuousOn hD.smooth.continuousOn hd hp).fderivWithin (hKu p hp)
    let A : C(V,P →L[ℝ] F) →L[ℝ] P →L[ℝ] C(V,F) := continuousMapApply
    have hA : ‖A‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro g
      rw [one_mul]
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro v
      exact (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦
        ((g x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (g.norm_coe_le_norm x) (norm_nonneg _))
    rw [← norm_iteratedFDerivWithin_fderivWithin hKu ha,he.iteratedFDerivWithin j ha]
    have hSmooth := contDiffOn_compactCurry hK hKu hV hVu hD.smooth
    refine (A.norm_iteratedFDerivWithin_comp_left (hSmooth a ha) hKu ha (by simp)).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) hA).trans (ih (G := D) hD hSmooth le_rfl)

section DenseLift

variable [CompleteSpace F] {K : Set P} (e : W →ₗ[ℝ] E)

private def uncurryEvaluation (j : ℕ) :
    (E →L[ℝ] (P [×(j+1)]→L[ℝ] F)) →L[ℝ] (P →L[ℝ] E →L[ℝ] (P [×j]→L[ℝ] F)) :=
  (ContinuousLinearMap.flipₗᵢ ℝ E P (P [×j]→L[ℝ] F)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.compL ℝ E (P [×(j+1)]→L[ℝ] F) (P →L[ℝ] P [×j]→L[ℝ] F)
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) ↦ P) F).toContinuousLinearEquiv))

omit [CompleteSpace F] in
private theorem norm_uncurryEvaluation (j : ℕ) :
    ‖uncurryEvaluation (E := E) (P := P) (F := F) j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro J
  rw [one_mul]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro h
  change ‖(J h).curryLeft v‖ ≤ _
  calc
    _ ≤ ‖(J h).curryLeft‖*‖v‖ := (J h).curryLeft.le_opNorm v
    _ ≤ (‖J‖*‖h‖)*‖v‖ := by
      rw [ContinuousMultilinearMap.curryLeft_norm]
      exact mul_le_mul_of_nonneg_right (J.le_opNorm h) (norm_nonneg _)
    _ = _ := by ring

/-- Uniform Taylor bounds on a dense linear set give the same bounds in operator norm. -/
theorem lift_dense (he : DenseRange e) (hK : Convex ℝ K) (hu : UniqueDiffOn ℝ K)
    (u : P → W →ₗ[ℝ] F) (hs : ∀ w, ContDiffOn ℝ ∞ (fun x ↦ u x w) K)
    {n : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ j ≤ n+2, ∀ x ∈ K, ∀ w,
      ‖iteratedFDerivWithin ℝ j (fun x ↦ u x w) K x‖ ≤ C * ‖e w‖) :
    ∃ B : P → E →L[ℝ] F, FiniteBound n K B C ∧ ∀ x ∈ K, ∀ w, B x (e w) = u x w := by
  classical
  let L (j : ℕ) (x : P) : W →ₗ[ℝ] (P [×j]→L[ℝ] F) :=
    if hx : x ∈ K then
      { toFun := fun w ↦ iteratedFDerivWithin ℝ j (fun y ↦ u y w) K x
        map_add' := fun w v ↦ by
          have h₀ : (fun y ↦ u y (w+v)) = (fun y ↦ u y w) + (fun y ↦ u y v) :=
            funext fun y ↦ (u y).map_add w v
          rw [h₀,iteratedFDerivWithin_add_apply
            ((hs w x hx).of_le (by simp)) ((hs v x hx).of_le (by simp)) hu hx]
        map_smul' := fun c w ↦ by
          have h₀ : (fun y ↦ u y (c • w)) = c • (fun y ↦ u y w) :=
            funext fun y ↦ (u y).map_smul c w
          rw [h₀,iteratedFDerivWithin_const_smul_apply ((hs w x hx).of_le (by simp)) hu hx]
          rfl }
    else 0
  let J (j : ℕ) (x : P) := (L j x).extendOfNorm e
  have hL (j : ℕ) (x : P) (hx : x ∈ K) (w : W) :
      L j x w = iteratedFDerivWithin ℝ j (fun y ↦ u y w) K x := by dsimp only [L]; rw [dite_eq_left hx]; rfl
  have hLip (j : ℕ) (hj : j ≤ n+2) (x : P) (hx : x ∈ K) (w : W) :
      ‖L j x w‖ ≤ C*‖e w‖ := by rw [hL j x hx]; exact hb j hj x hx w
  have hJ (j : ℕ) (hj : j ≤ n+2) (x : P) (hx : x ∈ K) (w : W) :
      J j x (e w) = iteratedFDerivWithin ℝ j (fun y ↦ u y w) K x :=
    (LinearMap.extendOfNorm_eq he ⟨C,hLip j hj x hx⟩ w).trans (hL j x hx w)
  have hJn (j : ℕ) (hj : j ≤ n+2) (x : P) (hx : x ∈ K) : ‖J j x‖ ≤ C :=
    LinearMap.opNorm_extendOfNorm_le he hC (hLip j hj x hx)
  have hHas (w : W) (j : ℕ) (x : P) (hx : x ∈ K) :
      HasFDerivWithinAt (iteratedFDerivWithin ℝ j (fun y ↦ u y w) K)
        ((iteratedFDerivWithin ℝ (j+1) (fun y ↦ u y w) K x).curryLeft) K x := by
    have H := ((hs w).differentiableOn_iteratedFDerivWithin
      (show (j : ℕ∞ω) < ∞ by simp) hu x hx).hasFDerivWithinAt
    rw [fderivWithin_iteratedFDerivWithin,Function.comp_apply] at H
    exact H
  have hd (j : ℕ) (hj : j+2 ≤ n+2) (x : P) (hx : x ∈ K) :
      HasFDerivWithinAt (J j) (uncurryEvaluation (E := E) (P := P) (F := F) j (J (j+1) x)) K x := by
    rw [hasFDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
    intro ε hε
    let r := ε/(C+1)
    have hr : 0 < r := div_pos hε (by linarith)
    let V := K ∩ ball x r
    have hV : Convex ℝ V := hK.inter (convex_ball _ _)
    have hxV : x ∈ V := ⟨hx,mem_ball_self hr⟩
    filter_upwards [inter_mem_nhdsWithin K (ball_mem_nhds x hr)] with y hy
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
    apply isClosed_property he
      (isClosed_le (ContinuousLinearMap.continuous _ |>.norm) (continuous_const.mul continuous_norm))
    intro w
    change ‖J j y (e w) - J j x (e w) - (J (j+1) x (e w)).curryLeft (y-x)‖ ≤ _
    rw [hJ j (by omega) y hy.1,hJ j (by omega) x hx,hJ (j+1) (by omega) x hx]
    let F₀ := iteratedFDerivWithin ℝ j (fun p ↦ u p w) K
    let F₁ := iteratedFDerivWithin ℝ (j+1) (fun p ↦ u p w) K
    let d := (F₁ x).curryLeft
    have h₁ (z : P) (hz : z ∈ K) : ‖(iteratedFDerivWithin ℝ (j+2) (fun p ↦ u p w) K z).curryLeft‖ ≤ C*‖e w‖ := by
      rw [ContinuousMultilinearMap.curryLeft_norm]
      exact hb _ hj z hz w
    have hl (z : P) (hz : z ∈ V) :
        ‖(F₁ z).curryLeft - d‖ ≤ ε*‖e w‖ := by
      let A := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) ↦ P) F
      change ‖A (F₁ z) - A (F₁ x)‖ ≤ _
      rw [← map_sub,A.norm_map]
      have H := hK.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun p hp ↦ hHas w (j+1) p hp) h₁ hx hz.1
      have hδ : ‖z-x‖ ≤ r := by simpa only [dist_eq_norm] using (mem_ball.mp hz.2).le
      have hCr : C*r ≤ ε := by
        dsimp only [r]
        rw [← mul_div_assoc,div_le_iff₀ (by linarith : 0 < C+1)]
        nlinarith
      exact H.trans ((mul_le_mul_of_nonneg_left hδ (by positivity)).trans
        ((by ring : C*‖e w‖*r = C*r*‖e w‖).le.trans (mul_le_mul_of_nonneg_right hCr (norm_nonneg _))))
    have hR (z : P) (hz : z ∈ V) :
        HasFDerivWithinAt (fun p ↦ F₀ p - d p) ((F₁ z).curryLeft-d) V z :=
      ((hHas w j z hz.1).sub d.hasFDerivAt.hasFDerivWithinAt).mono inter_subset_left
    have H := hV.norm_image_sub_le_of_norm_hasFDerivWithin_le hR hl hxV hy
    have heq : F₀ y - d y - (F₀ x-d x) = F₀ y - F₀ x - d (y-x) := by rw [map_sub]; abel
    rw [heq] at H
    exact H.trans_eq (by simp only [Pi.mul_apply]; ring)
  have hB (k j : ℕ) (hkj : k+j ≤ n) : FiniteBound k K (J j) C := by
    induction k generalizing j with
    | zero =>
      refine ⟨hC,contDiffOn_zero.mpr (fun x hx ↦ (hd j (by omega) x hx).continuousWithinAt),?_⟩
      intro a ha x hx
      have ha' : a = 0 := Nat.eq_zero_of_le_zero ha
      subst a
      rw [norm_iteratedFDerivWithin_zero]
      exact hJn j (by omega) x hx
    | succ k ih =>
      have hG := ((ih (j+1) (by omega)).clm hu (uncurryEvaluation (E := E) (P := P) (F := F) j)).mono
        (mul_le_of_le_one_left hC (norm_uncurryEvaluation (E := E) (P := P) (F := F) j))
      refine ⟨hC,?_,?_⟩
      · rw [Nat.cast_succ,contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hu]
        exact ⟨by simp,_,hG.smooth,fun x hx ↦ hd j (by omega) x hx⟩
      · intro a ha x hx
        cases a with
        | zero => rw [norm_iteratedFDerivWithin_zero]; exact hJn j (by omega) x hx
        | succ a =>
          have heq : EqOn (fderivWithin ℝ (J j) K) (uncurryEvaluation (E := E) (P := P) (F := F) j ∘ J (j+1)) K :=
            fun y hy ↦ (hd j (by omega) y hy).fderivWithin (hu y hy)
          rw [← norm_iteratedFDerivWithin_fderivWithin hu hx,heq.iteratedFDerivWithin a hx]
          exact hG.bound a (by omega) x hx
  let A := (continuousMultilinearCurryFin0 ℝ P F).toContinuousLinearEquiv.toContinuousLinearMap
  let R := ContinuousLinearMap.compL ℝ E (P [×0]→L[ℝ] F) F A
  have hR : ‖R‖ ≤ 1 := R.opNorm_le_bound zero_le_one fun B ↦ by
    rw [one_mul]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro w
    change ‖A (B w)‖ ≤ _
    exact ((continuousMultilinearCurryFin0 ℝ P F).norm_map _).le.trans (B.le_opNorm _)
  refine ⟨R ∘ J 0,((hB n 0 (by omega)).clm hu R).mono (mul_le_of_le_one_left hC hR),fun x hx w ↦ ?_⟩
  change A (J 0 x (e w)) = _
  rw [hJ 0 (by omega) x hx]
  exact iteratedFDerivWithin_zero_apply (𝕜 := ℝ) (f := fun z ↦ u z w) (s := K) (x := x) (0 : Fin 0 → P)

end DenseLift

end GPFilament.MotionFamily

end
