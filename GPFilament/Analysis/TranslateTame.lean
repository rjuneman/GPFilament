/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.TranslateComposition
public import GPFilament.Analysis.TranslateInterpolation
public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial

/-! # The tame estimate for normalised directions -/

@[expose] public section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff BigOperators

noncomputable section

namespace GPFilament

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {L T : ℝ} [Fact (0 < L)]

omit [Fact (0 < L)] in
theorem translatedPath_smul (a : ℝ) (z : pathSpace L T E) (x : ℝ × ℝ) :
    translatedPath (a • z) x = a • translatedPath z x := by
  ext u
  induction u using QuotientAddGroup.induction_on with
  | H s => rw [translatedPath_apply, smul_apply, translatedPath_apply]; rfl

omit [Fact (0 < L)] in
theorem translatedPath_zero (x : ℝ × ℝ) :
    translatedPath (0 : pathSpace L T E) x = 0 := by
  ext u
  induction u using QuotientAddGroup.induction_on with
  | H s => rw [translatedPath_apply, zero_apply]; rfl

/-- The translate of a mixed jet, as a function taking values in the sup norm. -/
def translatedMixed (hT : 0 < T) (z : pathSpace L T E) (j p : ℕ) :
    ℝ × ℝ → C(AddCircle L, E) :=
  translatedPath (⟨_, mixedDeriv_path hT j p z⟩ : pathSpace L T E)

omit [Fact (0 < L)] in
private theorem translatedMixed_apply (hT : 0 < T) (z : pathSpace L T E) (j p : ℕ)
    (x : ℝ × ℝ) (s : ℝ) :
    translatedMixed hT z j p x (s : AddCircle L) =
      mixedDeriv T j p (z : ℝ → ℝ → E) (s + x.1) x.2 :=
  translatedPath_apply _ _ _

omit [Fact (0 < L)] in
private theorem translatedMixed_eq_base (hT : 0 < T) (z : pathSpace L T E) :
    translatedMixed hT z 0 0 = translatedPath z := by
  funext x
  ext u
  induction u using QuotientAddGroup.induction_on with
  | H s => simp only [translatedMixed_apply, translatedPath_apply, mixedDeriv_zero_zero]

private theorem hasFDerivWithinAt_translatedMixed (hT : 0 < T) (z : pathSpace L T E)
    (j p : ℕ) {x : ℝ × ℝ} (hx : x ∈ timeSlab T) :
    HasFDerivWithinAt (translatedMixed hT z j p)
      (translateDifferential (translatedMixed hT z j (p + 1) x, translatedMixed hT z (j + 1) p x))
      (timeSlab T) x := by
  refine (hasFDerivWithinAt_translatedPath hT (⟨_, mixedDeriv_path hT j p z⟩ : pathSpace L T E) hx.2).congr_fderiv ?_
  congr 2
  · ext u
    induction u using QuotientAddGroup.induction_on with
    | H s =>
      simp only [translatedMixed_apply, translatedPath_apply, pathSpace.derivSpace_apply]
      exact (mixedDeriv_succ_space hT j p z _ _).symm
  · ext u
    induction u using QuotientAddGroup.induction_on with
    | H s =>
      simp only [translatedMixed_apply, translatedPath_apply, pathSpace.derivTime_apply]
      exact (mixedDeriv_succ_time j p (z : ℝ → ℝ → E) _ _).symm

/-- Smoothness of evaluation of a varying multilinear map on a varying tuple. -/
private theorem contDiff_multilinearEvaluation {q : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] :
    ContDiff ℝ ∞ (fun x : (X [×q]→L[ℝ] Y) × (Fin q → X) => x.1 x.2) :=
  ContinuousMultilinearMap.analyticOnNhd_apply.contDiff

theorem contDiffOn_translateEvaluation {U : Set C(AddCircle L, E)} (hU : IsOpen U)
    {H : C(AddCircle L, E) → Y} (hH : ContDiffOn ℝ ∞ H U) (q : ℕ) :
    ContDiffOn ℝ ∞
      (fun x : C(AddCircle L, E) × (Fin q → C(AddCircle L, E)) => iteratedFDeriv ℝ q H x.1 x.2)
      (U ×ˢ univ) := by
  have hd : ContDiffOn ℝ ∞ (iteratedFDeriv ℝ q H) U := fun _ hx =>
    (hH.contDiffAt (hU.mem_nhds hx) |>.iteratedFDeriv_right (by simp)).contDiffWithinAt
  have hfst : MapsTo (Prod.fst : C(AddCircle L, E) × (Fin q → C(AddCircle L, E)) → C(AddCircle L, E))
      (U ×ˢ univ) U := fun _ hx => hx.1
  exact contDiff_multilinearEvaluation.comp_contDiffOn
    ((hd.comp contDiff_fst.contDiffOn hfst).prodMk contDiff_snd.contDiffOn)

theorem contDiffOn_evaluatedTranslates (hT : 0 < T) {U : Set C(AddCircle L, E)} (hU : IsOpen U)
    {H : C(AddCircle L, E) → Y} (hH : ContDiffOn ℝ ∞ H U) {q : ℕ}
    (z : pathSpace L T E) (v : Fin q → pathSpace L T E)
    (hz : MapsTo (translatedPath z) (timeSlab T) U) :
    ContDiffOn ℝ ∞ (fun x => iteratedFDeriv ℝ q H (translatedPath z x) (fun i => translatedPath (v i) x))
      (timeSlab T) := by
  exact (contDiffOn_translateEvaluation hU hH q).comp
    ((contDiffOn_translatedPath hT z).prodMk (contDiffOn_pi.mpr fun i => contDiffOn_translatedPath hT (v i)))
    (fun _ hx => ⟨hz hx, mem_univ _⟩)

omit [Fact (0 < L)] in
private theorem translates_in_lipschitz_ball (hL : 0 < L) (hT : 0 < T) [CompleteSpace E] :
    ∃ R : NNReal, ∀ z : pathSpace L T E, pathSeminorm hL hT 2 z = 1 →
      ∀ x ∈ timeSlab T, (∀ a, ‖translatedPath z x a‖ ≤ R) ∧ LipschitzWith R (translatedPath z x) := by
  obtain ⟨C, hC, hsup⟩ := norm_mixedDeriv_le_pathNorm (E := E) hL hT
  refine ⟨⟨C, hC.le⟩, fun z hz x _ => ?_⟩
  have hlow (p : ℕ) (hp : p ≤ 1) (s : ℝ) :
      ‖iteratedDeriv p (fun a => (z : ℝ → ℝ → E) a x.2) s‖ ≤ C := by
    have h := hsup 0 p z s x.2
    rw [mul_zero, zero_add, ← pathSeminorm_apply hL hT] at h
    change ‖iteratedDeriv p (fun a => (z : ℝ → ℝ → E) a x.2) s‖ ≤ _ at h
    calc
      _ ≤ C * pathSeminorm hL hT (p + 1) z := h
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left
        (((isGraded_path hL hT).mono (show p + 1 ≤ 2 by omega) z).trans_eq hz) hC.le
      _ = _ := mul_one _
  refine ⟨?_, ?_⟩
  · intro a
    induction a using QuotientAddGroup.induction_on with
    | H s =>
      change ‖translatedPath z x (s : AddCircle L)‖ ≤ C
      simpa only [translatedPath_apply, iteratedDeriv_zero] using hlow 0 (by decide) (s + x.1)
  · let f := fun a => (z : ℝ → ℝ → E) a x.2
    have hs := pathSpace.smooth_space z x.2
    have hLip : LipschitzWith ⟨C, hC.le⟩ f :=
      lipschitzWith_of_nnNorm_deriv_le (hs.smooth.differentiable (by simp)) fun a => by
        change ‖deriv f a‖ ≤ C
        simpa only [iteratedDeriv_one] using hlow 1 le_rfl a
    apply LipschitzWith.of_dist_le_mul
    intro a b
    induction a using QuotientAddGroup.induction_on with
    | H s =>
      induction b using QuotientAddGroup.induction_on with
      | H r =>
        let k := round (L⁻¹ * (s - r))
        have hdist := hLip.dist_le_mul (s + x.1 - (k : ℝ) * L) (r + x.1)
        rw [show f (s + x.1 - (k : ℝ) * L) = f (s + x.1) from hs.periodic.sub_int_mul_eq k,
          Real.dist_eq, show s + x.1 - (k : ℝ) * L - (r + x.1) = s - r - (k : ℝ) * L by ring] at hdist
        simpa only [translatedPath_apply, dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq] using hdist

/-- The normalized estimate in which every direction has path grade two equal to one. -/
theorem translate_tame_normalized [FiniteDimensional ℝ E] (hL : 0 < L) (hT : 0 < T)
    {U K : Set C(AddCircle L, E)} (hU : IsOpen U) {H : C(AddCircle L, E) → Y}
    (hH : ContDiffOn ℝ ∞ H U) (hK : IsCompact K) (hKU : K ⊆ U) (q m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : pathSpace L T E) (v : Fin q → pathSpace L T E),
      MapsTo (translatedPath z) (timeSlab T) K →
      (∀ i, pathSeminorm hL hT 2 (v i) = 1) →
      let g := fun x => iteratedFDeriv ℝ q H (translatedPath z x) (fun i => translatedPath (v i) x)
      ContDiffOn ℝ ∞ g (timeSlab T) ∧
        ∀ j p, 2 * j + p ≤ m → ∀ x ∈ timeSlab T,
          ‖evalJet g (mixedWord j p) x T‖ ≤ C * (1 + pathSeminorm hL hT (m + 2) z +
            ∑ i, pathSeminorm hL hT (m + 2) (v i)) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨R, hR⟩ := translates_in_lipschitz_ball (E := E) hL hT
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (continuous_id.continuousOn)
  let B₀ := max (R : ℝ) B
  have hB₀ : 0 ≤ B₀ := R.coe_nonneg.trans (le_max_left _ _)
  obtain ⟨A, hA, hinterp⟩ := mixedDeriv_sup_of_scaled_norm (E := E) hL hT m B₀ hB₀
  let Ball : Set C(AddCircle L, E) := {u | (∀ a, ‖u a‖ ≤ R) ∧ LipschitzWith R u}
  let V := Set.univ.pi (fun _ : Fin q => Ball)
  let Hq := fun x : C(AddCircle L, E) × (Fin q → C(AddCircle L, E)) =>
    iteratedFDeriv ℝ q H x.1 x.2
  have hHV : ContDiffOn ℝ ∞ Hq (U ×ˢ univ) := contDiffOn_translateEvaluation hU hH q
  have hKV : IsCompact (K ×ˢ V) := hK.prod (isCompact_univ_pi fun _ => isCompact_lipschitz_ball R)
  obtain ⟨C, hC, hcomp⟩ := exists_weighted_composition_bound hT (hU.prod isOpen_univ) hHV hKV
    (fun _ hx => ⟨hKU hx.1, mem_univ _⟩) m (le_max_left 1 A)
  refine ⟨C, hC, fun z v hz hv => ?_⟩
  dsimp only
  let J j p x := (translatedMixed hT z j p x, fun i => translatedMixed hT (v i) j p x)
  have hJ j p : ContDiffOn ℝ ∞ (J j p) (timeSlab T) :=
    (contDiffOn_translatedPath hT _).prodMk (contDiffOn_pi.mpr fun _ => contDiffOn_translatedPath hT _)
  have hJ₀ : J 0 0 = (fun x => (translatedPath z x, fun i => translatedPath (v i) x)) := by
    simp only [J, translatedMixed_eq_base]
  have hJK : MapsTo (J 0 0) (timeSlab T) (K ×ˢ V) := by
    rw [hJ₀]
    exact fun _ hx => ⟨hz hx, fun i _ => hR (v i) (hv i) _ hx⟩
  have hd j p (x : ℝ × ℝ) (hx : x ∈ timeSlab T) :=
    ((hasFDerivWithinAt_translatedMixed hT z j p hx).prodMk
      (hasFDerivWithinAt_pi.mpr fun i => hasFDerivWithinAt_translatedMixed hT (v i) j p hx)).fderivWithin
        (timeSlab_uniqueDiffOn hT x hx)
  have hs j p x (hx : x ∈ timeSlab T) :
      fderivWithin ℝ (J j p) (timeSlab T) x (jetAxis false) = J j (p + 1) x := by
    unfold J
    rw [hd j p x hx]
    simp [jetAxis, translateDifferential_apply]
  have ht j p x (hx : x ∈ timeSlab T) :
      fderivWithin ℝ (J j p) (timeSlab T) x (jetAxis true) = J (j + 1) p x := by
    unfold J
    rw [hd j p x hx]
    simp [jetAxis, translateDifferential_apply]
  let S := 1 + pathSeminorm hL hT (m + 2) z + ∑ i, pathSeminorm hL hT (m + 2) (v i)
  have hSz : 0 ≤ pathSeminorm hL hT (m + 2) z := apply_nonneg _ _
  have hSv i : 0 ≤ pathSeminorm hL hT (m + 2) (v i) := apply_nonneg _ _
  have hsum : 0 ≤ ∑ i, pathSeminorm hL hT (m + 2) (v i) := Finset.sum_nonneg fun i _ => hSv i
  have hS : 1 ≤ S := by dsimp [S]; linarith
  let κ := S ^ (m : ℝ)⁻¹
  have hκ : 1 ≤ κ := Real.one_le_rpow hS (by positivity)
  have hκm (hm : m ≠ 0) : κ ^ m = S := by
    dsimp [κ]
    rw [← Real.rpow_mul_natCast (zero_le_one.trans hS), inv_mul_cancel₀ (by exact_mod_cast hm), Real.rpow_one]
  have hsupZ s t (ht : t ∈ Icc 0 T) : ‖(z : ℝ → ℝ → E) s t‖ ≤ B₀ := by
    have he := ContinuousMap.norm_coe_le_norm (translatedPath z (0, t)) (s : AddCircle L)
    rw [translatedPath_apply, add_zero] at he
    exact (he.trans (hB _ (hz (show (0, t) ∈ timeSlab T from ⟨mem_univ _, ht⟩)))).trans (le_max_right _ _)
  have hsupV i s t (ht : t ∈ Icc 0 T) : ‖(v i : ℝ → ℝ → E) s t‖ ≤ B₀ := by
    have he := (hR (v i) (hv i) (0, t) ⟨mem_univ _, ht⟩).1 (s : AddCircle L)
    rw [translatedPath_apply, add_zero] at he
    exact he.trans (le_max_left _ _)
  have hzJet := hinterp z κ hκ hsupZ fun hm => by
    rw [hκm hm]
    dsimp [S]
    linarith
  have hvJet i := hinterp (v i) κ hκ (hsupV i) fun hm => by
    rw [hκm hm]
    exact (Finset.single_le_sum (fun k _ => hSv k) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (by positivity : 0 ≤ 1 + pathSeminorm hL hT (m + 2) z))
  have hbound n (w : Fin n → Bool) (hw : jetWeight w ≤ m) x (hx : x ∈ timeSlab T) :
      ‖evalJet (J 0 0) w x T‖ ≤ max 1 A * κ ^ jetWeight w := by
    have hw' : 2 * timeOrder w + spaceOrder w ≤ m := (jetWeight_eq w).symm.le.trans hw
    rw [evalJet_of_family hT J hJ hs ht w 0 0 hx, zero_add, zero_add]
    change max ‖translatedMixed hT z (timeOrder w) (spaceOrder w) x‖
      ‖fun i => translatedMixed hT (v i) (timeOrder w) (spaceOrder w) x‖ ≤ _
    have hle : A * κ ^ (2 * timeOrder w + spaceOrder w) ≤ max 1 A * κ ^ jetWeight w := by
      rw [jetWeight_eq]
      gcongr
      exact le_max_right _ _
    have hnonneg : 0 ≤ A * κ ^ (2 * timeOrder w + spaceOrder w) :=
      mul_nonneg hA (pow_nonneg (zero_le_one.trans hκ) _)
    refine (max_le ?_ ?_).trans hle
    · exact translatedPath_norm_le _ _ hnonneg (fun a => hzJet _ _ hw' a x.2 hx.2)
    · exact (pi_norm_le_iff_of_nonneg hnonneg).mpr fun i =>
        translatedPath_norm_le _ _ hnonneg (fun a => hvJet i _ _ hw' a x.2 hx.2)
  have hmain := hcomp (J 0 0) (hJ 0 0) hJK κ hκ hbound
  have hg : Hq ∘ J 0 0 = (fun x =>
      iteratedFDeriv ℝ q H (translatedPath z x) (fun i => translatedPath (v i) x)) := by
    rw [hJ₀]
    rfl
  rw [hg] at hmain
  refine ⟨contDiffOn_evaluatedTranslates hT hU hH z v (fun _ hx => hKU (hz hx)),
    fun j p hjp x hx => (hmain _ _ ((jetWeight_mixedWord j p).le.trans hjp) _ hx).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hC
  change κ ^ jetWeight (mixedWord j p) ≤ S
  by_cases hm : m = 0
  · rw [show jetWeight (mixedWord j p) = 0 by rw [jetWeight_mixedWord]; omega, pow_zero]
    exact hS
  · rw [← hκm hm]
    exact pow_le_pow_right₀ hκ ((jetWeight_mixedWord j p).le.trans hjp)

end GPFilament
