/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.TranslateTame

/-! # Tame estimates for maps that commute with translations -/

@[expose] public section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff BigOperators

noncomputable section

namespace GPFilament

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L T : ℝ} [Fact (0 < L)]

omit [FiniteDimensional ℝ E] [Fact (0 < L)] in
private def tameFactor (hL : 0 < L) (hT : 0 < T) (m : ℕ) {q : ℕ}
    (z : pathSpace L T E) (v : Fin q → pathSpace L T E) : ℝ :=
  (1 + pathSeminorm hL hT (m + 2) z) * ∏ i, pathSeminorm hL hT 2 (v i)
    + ∑ i, pathSeminorm hL hT (m + 2) (v i) *
      ∏ j ∈ Finset.univ.erase i, pathSeminorm hL hT 2 (v j)

omit [FiniteDimensional ℝ E] [Fact (0 < L)] in
private theorem tameFactor_nonneg (hL : 0 < L) (hT : 0 < T) (m : ℕ) {q : ℕ}
    (z : pathSpace L T E) (v : Fin q → pathSpace L T E) :
    0 ≤ tameFactor hL hT m z v := by
  unfold tameFactor
  positivity

/-- A smooth map on continuous circle functions is tame when evaluated on translates
of a path. Derivatives in time have weight two. -/
theorem translate_tame {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (hL : 0 < L) (hT : 0 < T)
    {U K : Set C(AddCircle L, E)} (hU : IsOpen U) {𝔽 : C(AddCircle L, E) → Y}
    (h𝔽 : ContDiffOn ℝ ∞ 𝔽 U) (hK : IsCompact K) (hKU : K ⊆ U) (q : ℕ) {m : ℕ} (_hm : Even m) :
    ∃ C : ℝ, ∀ (z : pathSpace L T E) (v : Fin q → pathSpace L T E),
      (∀ t ∈ Icc 0 T, ∀ a, translateCircle a (toCircle L ((z : ℝ → ℝ → E) · t)) ∈ K) →
      let g : ℝ → ℝ → Y := fun s t ↦ iteratedFDeriv ℝ q 𝔽
        (translateCircle s (toCircle L ((z : ℝ → ℝ → E) · t)))
        fun i ↦ translateCircle s (toCircle L ((v i : ℝ → ℝ → E) · t))
      ContDiffOn ℝ ∞ (uncurry g) (univ ×ˢ Icc 0 T) ∧
        ∀ j p, 2 * j + p ≤ m → ∀ s, ∀ t ∈ Icc 0 T,
          ‖iteratedDerivWithin j (fun t ↦ iteratedDeriv p (g · t) s) (Icc 0 T) t‖ ≤
            C * ((1 + pathSeminorm hL hT (m + 2) z) * ∏ i, pathSeminorm hL hT 2 (v i)
              + ∑ i, pathSeminorm hL hT (m + 2) (v i) *
                ∏ j ∈ Finset.univ.erase i, pathSeminorm hL hT 2 (v j)) := by
  obtain ⟨C, hC, hnormalize⟩ := translate_tame_normalized hL hT hU h𝔽 hK hKU q m
  refine ⟨C, fun z v hz => ?_⟩
  let G := fun x => iteratedFDeriv ℝ q 𝔽 (translatedPath z x) (fun i => translatedPath (v i) x)
  change ContDiffOn ℝ ∞ G (timeSlab T) ∧ ∀ j p, 2 * j + p ≤ m → ∀ s t, t ∈ Icc 0 T →
    ‖iteratedDerivWithin j (fun t => iteratedDeriv p (fun a => G (a, t)) s) (Icc 0 T) t‖ ≤
      C * tameFactor hL hT m z v
  have hzK : MapsTo (translatedPath z) (timeSlab T) K := fun x hx => hz x.2 hx.2 x.1
  have hG := contDiffOn_evaluatedTranslates hT hU h𝔽 z v (fun _ hx => hKU (hzK hx))
  refine ⟨hG, fun j p hjp s t ht => ?_⟩
  rw [mixedDeriv_eq_evalJet hT hG j p s ht]
  change ‖evalJet G (mixedWord j p) (s, t) T‖ ≤ _
  by_cases hv : ∃ i, v i = 0
  · obtain ⟨i, hi⟩ := hv
    have hg0 : G = fun _ => 0 := by
      funext x
      exact (iteratedFDeriv ℝ q 𝔽 (translatedPath z x)).map_coord_zero i (by
        change translatedPath (v i) x = 0
        rw [hi, translatedPath_zero])
    rw [hg0]
    simpa [evalJet] using mul_nonneg hC (tameFactor_nonneg hL hT m z v)
  · let r := fun i => pathSeminorm hL hT 2 (v i)
    have hr i : 0 < r i := by
      refine lt_of_le_of_ne (apply_nonneg _ _) fun he => hv ⟨i, ?_⟩
      apply (isGraded_path hL hT).separated
      exact le_antisymm (((isGraded_path hL hT).mono (by decide : 0 ≤ 2) (v i)).trans_eq he.symm)
        (apply_nonneg _ _)
    let w := fun i => (r i)⁻¹ • v i
    have hw i : pathSeminorm hL hT 2 (w i) = 1 := by
      change pathSeminorm hL hT 2 ((r i)⁻¹ • v i) = 1
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hr i))]
      exact inv_mul_cancel₀ (hr i).ne'
    obtain ⟨hW, hWb⟩ := hnormalize z w hzK hw
    let W := fun x => iteratedFDeriv ℝ q 𝔽 (translatedPath z x) (fun i => translatedPath (w i) x)
    change ContDiffOn ℝ ∞ W (timeSlab T) at hW
    let P := ∏ i, r i
    have hP : 0 ≤ P := Finset.prod_nonneg fun i _ => (hr i).le
    have hGW : G = P • W := by
      funext x
      have hvw i : v i = r i • w i := by
        change v i = r i • ((r i)⁻¹ • v i)
        rw [smul_smul, mul_inv_cancel₀ (hr i).ne', one_smul]
      have htup : (fun i => translatedPath (v i) x) = fun i => r i • translatedPath (w i) x := by
        funext i
        rw [← translatedPath_smul, ← hvw]
      change iteratedFDeriv ℝ q 𝔽 (translatedPath z x) (fun i => translatedPath (v i) x) = P • W x
      rw [htup, ContinuousMultilinearMap.map_smul_univ]
    have hst : (s, t) ∈ timeSlab T := ⟨mem_univ _, ht⟩
    have hscale : evalJet G (mixedWord j p) (s, t) T = P • evalJet W (mixedWord j p) (s, t) T := by
      unfold evalJet
      rw [hGW, iteratedFDerivWithin_const_smul_apply ((hW _ hst).of_le (by simp))
        (timeSlab_uniqueDiffOn hT) hst]
      rfl
    have hfactor :
        P * (1 + pathSeminorm hL hT (m + 2) z + ∑ i, pathSeminorm hL hT (m + 2) (w i)) =
          tameFactor hL hT m z v := by
      unfold tameFactor
      rw [mul_add, Finset.mul_sum, mul_comm P]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      have hprod : r i * ∏ j ∈ Finset.univ.erase i, r j = P := Finset.mul_prod_erase Finset.univ r hi
      change P * pathSeminorm hL hT (m + 2) ((r i)⁻¹ • v i) =
        pathSeminorm hL hT (m + 2) (v i) * ∏ j ∈ Finset.univ.erase i, r j
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hr i)), ← hprod]
      calc
        _ = (r i * (r i)⁻¹) * (pathSeminorm hL hT (m + 2) (v i) *
          ∏ j ∈ Finset.univ.erase i, r j) := by ring
        _ = _ := by rw [mul_inv_cancel₀ (hr i).ne', one_mul]
    rw [hscale, norm_smul, Real.norm_eq_abs, abs_of_nonneg hP, ← hfactor]
    calc
      _ ≤ P * (C * (1 + pathSeminorm hL hT (m + 2) z + ∑ i, pathSeminorm hL hT (m + 2) (w i))) :=
        mul_le_mul_of_nonneg_left (hWb j p hjp (s, t) hst) hP
      _ = _ := by ring

/-- Translation as a continuous linear map on the sup norm. -/
private def translateCLM {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] (s : ℝ) :
    C(AddCircle L, A) →L[ℝ] C(AddCircle L, A) :=
  ContinuousMap.compCLM ℝ A ⟨fun a => a + (s : AddCircle L), by fun_prop⟩

omit [FiniteDimensional ℝ E] in
private theorem translationEquivariant_iteratedFDeriv {U : Set C(AddCircle L, E)}
    (hU : IsOpen U) {𝔽 : C(AddCircle L, E) → C(AddCircle L, F)}
    (h𝔽 : ContDiffOn ℝ ∞ 𝔽 U) (he : TranslationEquivariant U 𝔽) (s : ℝ)
    {z : C(AddCircle L, E)} (hz : z ∈ U) (q : ℕ) (v : Fin q → C(AddCircle L, E)) :
    iteratedFDeriv ℝ q 𝔽 (translateCircle s z) (fun i => translateCircle s (v i)) =
      translateCircle s (iteratedFDeriv ℝ q 𝔽 z v) := by
  let A := translateCLM (L := L) (A := E) s
  let B := translateCLM (L := L) (A := F) s
  change iteratedFDeriv ℝ q 𝔽 (A z) (fun i => A (v i)) = B (iteratedFDeriv ℝ q 𝔽 z v)
  have hAU : MapsTo A U U := fun _ hx => (he s _ hx).1
  have hpre : IsOpen (A ⁻¹' U) := hU.preimage A.continuous
  have heq : EqOn (𝔽 ∘ A) (B ∘ 𝔽) U := fun _ hx => (he s _ hx).2
  have h := iteratedFDerivWithin_congr (𝕜 := ℝ) heq hz q
  have hright := A.iteratedFDerivWithin_comp_right h𝔽 hU.uniqueDiffOn hpre.uniqueDiffOn (hAU hz)
    (i := q) (by simp)
  rw [iteratedFDerivWithin_of_isOpen _ hpre (hAU hz),
    iteratedFDerivWithin_of_isOpen _ hU (hAU hz)] at hright
  rw [iteratedFDerivWithin_of_isOpen _ hU hz, hright,
    B.iteratedFDerivWithin_comp_left (h𝔽 z hz) hU.uniqueDiffOn hz (by simp),
    iteratedFDerivWithin_of_isOpen _ hU hz] at h
  exact congrArg (fun f : (C(AddCircle L, E) [×q]→L[ℝ] C(AddCircle L, F)) => f v) h

/-- S5. A smooth translation-equivariant map on continuous circle functions is tame,
together with its derivatives, on the anisotropic path grading. -/
theorem equivariant_tame [CompleteSpace F] (hL : 0 < L) (hT : 0 < T)
    {U K : Set C(AddCircle L, E)} (hU : IsOpen U)
    {𝔽 : C(AddCircle L, E) → C(AddCircle L, F)} (h𝔽 : ContDiffOn ℝ ∞ 𝔽 U) (he : TranslationEquivariant U 𝔽)
    (hK : IsCompact K) (hKU : K ⊆ U) (q : ℕ) {m : ℕ} (hm : Even m) :
    ∃ C : ℝ, ∀ (z : pathSpace L T E) (v : Fin q → pathSpace L T E),
      (∀ t ∈ Icc 0 T, ∀ a, translateCircle a (toCircle L ((z : ℝ → ℝ → E) · t)) ∈ K) →
      ∃ y : pathSpace L T F,
        (∀ t ∈ Icc 0 T, toCircle L ((y : ℝ → ℝ → F) · t) =
          iteratedFDeriv ℝ q 𝔽 (toCircle L ((z : ℝ → ℝ → E) · t))
            fun i ↦ toCircle L ((v i : ℝ → ℝ → E) · t)) ∧
        pathSeminorm hL hT m y ≤
          C * ((1 + pathSeminorm hL hT (m + 2) z) * ∏ i, pathSeminorm hL hT 2 (v i)
            + ∑ i, pathSeminorm hL hT (m + 2) (v i) *
              ∏ j ∈ Finset.univ.erase i, pathSeminorm hL hT 2 (v j)) := by
  obtain ⟨C, htame⟩ := translate_tame hL hT hU h𝔽 hK hKU q hm
  refine ⟨(pathIndices m).card * √L * max 0 C, fun z v hz => ?_⟩
  let G := fun x => iteratedFDeriv ℝ q 𝔽 (translatedPath z x) (fun i => translatedPath (v i) x)
  obtain ⟨hG, hGb⟩ := htame z v hz
  change ContDiffOn ℝ ∞ G (timeSlab T) at hG
  let H := fun t => iteratedFDeriv ℝ q 𝔽 (toCircle L ((z : ℝ → ℝ → E) · t))
    (fun i => toCircle L ((v i : ℝ → ℝ → E) · t))
  have h0 t (ht : t ∈ Icc 0 T) : toCircle L ((z : ℝ → ℝ → E) · t) ∈ U := by
    have hzero : translateCircle 0 (toCircle L ((z : ℝ → ℝ → E) · t)) =
        toCircle L ((z : ℝ → ℝ → E) · t) := by
      ext x
      simp
    exact hKU (hzero ▸ hz t ht 0)
  let e : C(AddCircle L, F) →L[ℝ] F := ContinuousMap.evalCLM ℝ (0 : AddCircle L)
  have heval s t (ht : t ∈ Icc 0 T) : e (G (s, t)) = H t (s : AddCircle L) := by
    change iteratedFDeriv ℝ q 𝔽 (translateCircle s (toCircle L ((z : ℝ → ℝ → E) · t)))
      (fun i => translateCircle s (toCircle L ((v i : ℝ → ℝ → E) · t))) 0 = _
    rw [translationEquivariant_iteratedFDeriv hU h𝔽 he s (h0 t ht)]
    simp [H]
  let y₀ s t := if t ∈ Icc 0 T then e (G (s, t)) else 0
  have hy₀ : EqOn (uncurry y₀) (e ∘ G) (timeSlab T) := fun _ hx => ite_eq_left hx.2
  let y : pathSpace L T F := ⟨y₀, by
    refine ⟨(e.contDiff.comp_contDiffOn hG).congr hy₀, fun t s => ?_,
      fun _ ht _ => ite_eq_right ht⟩
    by_cases ht : t ∈ Icc 0 T
    · simp only [y₀, ite_eq_left ht, heval _ _ ht, AddCircle.coe_add_period]
    · simp only [y₀, ite_eq_right ht]⟩
  refine ⟨y, fun t ht => ?_, ?_⟩
  · change toCircle L (fun s => y₀ s t) = H t
    ext x
    induction x using QuotientAddGroup.induction_on with
    | H s =>
      rw [toCircle_apply (pathSpace.smooth_space y t).smooth.continuous (pathSpace.periodic y t)]
      exact (ite_eq_left ht : y₀ s t = e (G (s, t))).trans (heval s t ht)
  · let D := max 0 C * tameFactor hL hT m z v
    have hD : 0 ≤ D := mul_nonneg (le_max_left _ _) (tameFactor_nonneg hL hT m z v)
    change pathNorm L T m (y : ℝ → ℝ → F) ≤ (pathIndices m).card * √L * max 0 C * tameFactor hL hT m z v
    refine (pathNorm_le_of_mixed_bound hT _ (B := D * √L) fun j p hjp t ht => ?_).trans_eq (by dsimp [D]; ring)
    have hysp := (pathSpace.smooth_space (⟨_, mixedDeriv_path hT j p y⟩ : pathSpace L T F) t).smooth.continuous
    refine circleL2_le_const hL.le hysp hD fun s _ => ?_
    have hst : (s, t) ∈ timeSlab T := ⟨mem_univ _, ht⟩
    have hb := hGb j p hjp s t ht
    change ‖iteratedDerivWithin j (fun t => iteratedDeriv p (fun a => G (a, t)) s) (Icc 0 T) t‖ ≤
      C * tameFactor hL hT m z v at hb
    rw [mixedDeriv_eq_evalJet hT hG j p s ht] at hb
    have hey : mixedDeriv T j p (y : ℝ → ℝ → F) s t = e (evalJet G (mixedWord j p) (s, t) T) := by
      change iteratedDerivWithin j (fun t => iteratedDeriv p (fun a => uncurry y₀ (a, t)) s) (Icc 0 T) t = _
      rw [mixedDeriv_eq_evalJet hT (pathSpace.smooth y) j p s ht]
      unfold evalJet
      rw [iteratedFDerivWithin_congr hy₀ hst, e.iteratedFDerivWithin_comp_left (hG _ hst)
        (timeSlab_uniqueDiffOn hT) hst (by simp)]
      rfl
    change ‖mixedDeriv T j p (y : ℝ → ℝ → F) s t‖ ≤ D
    rw [hey]
    exact (ContinuousMap.norm_coe_le_norm _ _).trans (hb.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (tameFactor_nonneg hL hT m z v)))

end GPFilament
