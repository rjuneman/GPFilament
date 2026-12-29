/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.MotionFamilyBackground

/-! # Uniform constants for curve families -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff NNReal

set_option maxSynthPendingDepth 8

namespace GPFilament.MotionFamily

open PhaseKernel CurveMap MotionTaylor

variable {L T : ℝ} [Fact (0 < L)] {hT : 0 < T}

theorem uniform_gain (S : Setup (L := L) hT) (n k : ℕ) (N : ℝ) :
    ∃ C ≥ 0, ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
      {δ 𝔠 μ : ℝ} {K : Set P} {u : ℝ → ℝ × P → Value} {z : P → graphSpace L T}
      (hδ : δ ∈ Icc (0:ℝ) 1) (h𝔠 : |𝔠| ≤ S.c₀) (hμ : 1 ≤ μ)
      (_hK : Convex ℝ K) (_hu : UniqueDiffOn ℝ K)
      (hz : ∀ q ∈ K, graphSeminorm Fact.out hT 0 (z q) ≤ S.r),
      JetBound (gainLoss n k) (familyDomain T 1 K) (uncurry u) N →
      (∀ v ∈ Icc 0 T ×ˢ K, Periodic (u · v) L ∧ ∀ s, (u s v).2 = (u 0 v).2) →
      (∀ x ∈ familyDomain T 1 K, split (fastMixed 1 0 0 (z x.2.2) (x.1,x.2.1)) = u x.1 x.2) →
      let J := curveScale (L := L) hT (zero_lt_one.trans_le hμ)
      ∃ B : P → J.E (gainLoss n k) →L[ℝ] J.E k, FiniteBound n K B C ∧
        ∀ q ∈ K, J.Extends (gainFamily S hδ h𝔠 hz q) (B q) := by
  let m := n+k+2
  obtain ⟨B,hB,hBg⟩ := background_uniform (P := ℝ) S m
  let B₀ := max (max N B) 0
  have hB₀ : 0 ≤ B₀ := le_max_right _ _
  let M : ℝ≥0 := ⟨B₀,hB₀⟩
  let F := Classical.choose S.field.closed
  obtain ⟨hFU,hFc,hFt,hF⟩ := Classical.choose_spec S.field.closed
  let Z : Set (InputCircle L) := {u | (∀ x, ‖u x‖ ≤ M) ∧ LipschitzWith M u} ∩ F
  have hZ : IsCompact Z := (Coordinate.compact_lipschitz_circle M).inter_right hFc
  have hZU : Z ⊆ S.U := inter_subset_right.trans hFU
  obtain ⟨D,hD,hDb⟩ := compact_model_bound S.field.isOpen hZ hZU
    (fderiv_smoothOn S.field.isOpen S.field.smooth) m
  let d := max B₀ 1
  let E := m.factorial*D*d^m
  let C := ‖split.symm.toContinuousLinearMap‖*(2:ℝ)^m*E*
      (‖split.toContinuousLinearMap‖*(2:ℝ)^gainLoss n k)
  refine ⟨C,by dsimp only [C,E,d]; positivity,?_⟩
  intro P _ _ δ 𝔠 μ K u z hδ h𝔠 hμ hK hu hz hU hshape he
  have hμ₀ : 0 < μ := zero_lt_one.trans_le hμ
  let B₁ (x : ℝ × (ℝ × P)) := backgroundJet (S.b (x.2.1/μ)) δ 𝔠 x.1
  have hBg₁ : JetBound m (familyDomain T μ K) B₁ B := by
    -- The background depends only on the point and the time.
    have H := hBg hδ h𝔠 hμ (K := univ) uniqueDiffOn_univ
    let A : (ℝ × (ℝ × P)) →L[ℝ] (ℝ × (ℝ × ℝ)) :=
      (fst ℝ ℝ (ℝ × P)).prod ((fst ℝ ℝ P ∘L snd ℝ ℝ (ℝ × P)).prod 0)
    have hA : ‖A‖ ≤ 1 := A.opNorm_le_bound zero_le_one fun x ↦ by
      change max ‖x.1‖ (max ‖x.2.1‖ ‖(0:ℝ)‖) ≤ 1*max ‖x.1‖ (max ‖x.2.1‖ ‖x.2.2‖)
      rw [norm_zero,one_mul,max_eq_left (norm_nonneg _)]
      exact max_le_max le_rfl (le_max_left _ _)
    exact (H.affine A.toContinuousAffineMap (family_unique hT hμ₀ uniqueDiffOn_univ)
      (family_unique hT hμ₀ hu) (fun x hx ↦ ⟨mem_univ _,hx.2.1,mem_univ _⟩) hA).congr (fun _ _ ↦ rfl)
  let U (s : ℝ) (v : ℝ × P) := u s (v.1/μ,v.2)
  have hsh (v : ℝ × P) (hv : v ∈ Icc 0 (μ*T) ×ˢ K) : Periodic (U · v) L ∧ ∀ s, (U s v).2 = (U 0 v).2 := by
    have H : v.1/μ ∈ Icc 0 T := by
      simpa only [slow_apply] using (slow_maps hμ₀ (x := (0,v.1)) ⟨mem_univ _,hv.1⟩).2
    exact hshape _ ⟨H,hv.2⟩
  have he' (x : ℝ × (ℝ × P)) (hx : x ∈ familyDomain T μ K) :
      split (fastMixed μ 0 0 (z x.2.2) (x.1,x.2.1)) = U x.1 x.2 := by
    have H := he (timeMap μ x) (timeMap_maps hμ₀ hx)
    simpa only [timeMap_apply,fastMixed,pow_zero,one_smul,mixedDeriv_zero_zero,div_one] using H
  obtain ⟨hP,hPa,hPb⟩ := translatedBase_bound S hδ h𝔠 hμ₀ hK hu
    (slow_family_jet hT hμ hu hU) hBg₁ hsh he'
  have hm : MapsTo (translatedBase S δ 𝔠 μ z) (familyDomain T μ K) Z := by
    intro x hx
    refine ⟨⟨fun a ↦ (hPa (by omega) x hx a).trans ?_,(hPb (by omega) x hx).weaken ?_⟩,?_⟩
    · exact le_max_left _ _
    · exact le_max_left _ _
    · exact translatedBase_closed S hδ h𝔠 hμ₀ hz hx
  have hmU : MapsTo (translatedBase S δ 𝔠 μ z) (familyDomain T μ K) S.U :=
    fun x hx ↦ hZU (hm hx)
  have hUq := family_unique hT hμ₀ hu
  have hCq : JetBound m (familyDomain T μ K)
      (fun x ↦ fderiv ℝ S.G (translatedBase S δ 𝔠 μ z x)) E := by
    refine ⟨by dsimp [E,d]; positivity,(fderiv_smoothOn S.field.isOpen S.field.smooth).comp hP.smooth hmU,?_⟩
    intro j hj x hx
    refine (norm_iteratedFDerivWithin_comp_le (fderiv_smoothOn S.field.isOpen S.field.smooth) hP.smooth
      (by simp : (j:ℕ∞ω) ≤ ∞) S.field.isOpen.uniqueDiffOn hUq hmU hx
      (C := D) (D := d) (fun i hi ↦ hDb i (hi.trans hj) _ (hm hx)) ?_).trans ?_
    · intro i hi hi'
      exact (hP.bound i (hi'.trans hj) x hx).trans ((le_max_left _ _).trans ((le_max_left _ _).trans
        (by simpa only [pow_one] using pow_le_pow_right₀ (le_max_right B₀ 1) hi)))
    · dsimp [E,d]
      gcongr
      exact le_max_right _ _
  exact gain_operators_at S hμ₀ hK hu hδ h𝔠 hz n k hCq

theorem graph_small_slice {u : ℝ → ℝ → Value} {B : ℝ}
    (hu : JetBound 60 (univ ×ˢ Icc 0 T) (uncurry u) B)
    (huS : ∀ t ∈ Icc 0 T, Periodic (u · t) L ∧ ∀ s, (u s t).2 = (u 0 t).2) :
    graphSeminorm Fact.out hT 0 (ofPath u hu.smooth huS) ≤
      ((pathIndices 40).card*√L)*‖split.symm.toContinuousLinearMap‖*B := by
  let w := ofPath u hu.smooth huS
  have he : EqOn (fastMixed 1 0 0 w) (split.symm ∘ uncurry u) (slab T 1) := by
    intro x hx
    rw [fastMixed,pow_zero,one_smul,mixedDeriv_zero_zero,div_one,ofPath_apply _ (by simpa only [one_mul] using hx.2)]
    rfl
  have H₀ : JetBound 40 (slab T 1) (split.symm.toContinuousLinearMap ∘ uncurry u)
      (‖split.symm.toContinuousLinearMap‖*B) := by
    rw [show slab T 1 = univ ×ˢ Icc 0 T by simp only [slab,one_mul]]
    exact (hu.of_le_order (by decide : 40 ≤ 60)).clm split.symm.toContinuousLinearMap
      (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT))
  have H := H₀.congr he
  have hb : ‖jetMap hT zero_lt_one 40 w‖ ≤ ‖split.symm.toContinuousLinearMap‖*B :=
    norm_jetMap_le hT zero_lt_one H.nonneg (fun j hj x hx ↦ H.bound j hj x ⟨mem_univ _,hx.2⟩)
  have X := (jetMap_bounds hT zero_lt_one 40 w).mono zero_le_one hb
  exact (X.graph (n := 0) hT).trans_eq (by simp only [Nat.mul_zero,Nat.add_zero]; ring)

end GPFilament.MotionFamily

end
