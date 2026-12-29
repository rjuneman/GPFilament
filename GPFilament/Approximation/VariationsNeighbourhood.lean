/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.VariationsUniform
public import GPFilament.Approximation.VariationsNeighbourhoodData
import GPFilament.Approximation.VariationsScales

/-! # Approximation on a fixed neighbourhood with finite quantitative input bounds -/

@[expose] public noncomputable section

open Set Function MeasureTheory
open scoped ContDiff BigOperators

namespace GPFilament

open VariationsNeighbourhood

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private theorem common_family_bounds {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Mh : ℕ → ℝ} {V : ℕ → ℕ → Set P} {h : ℕ → ℕ → ℝ → P → ℝ³}
    (hPrefix : ∀ m s, IsBoundedFamily (max m s) Mh (V m s) (h m s))
    (hEach : ∀ m s n, ∃ C, IsBoundedFamily n (fun _ ↦ C) (V m s) (h m s)) :
    ∃ Mh', ∀ m s n, IsBoundedFamily n Mh' (V m s) (h m s) := by
  classical
  choose C hC using hEach
  let S (i : ℕ) := ∑ m ∈ Finset.range i, ∑ s ∈ Finset.range i, max 0 (C m s i)
  let Mh' (i : ℕ) := max (Mh i) (S i)
  refine ⟨Mh',fun m s n ↦ ⟨(hPrefix m s).smooth,?_⟩⟩
  intro i hi x hx
  by_cases hn : i ≤ max m s
  · exact ((hPrefix m s).bound i hn x hx).trans (le_max_left _ _)
  · have hm : m ∈ Finset.range i := Finset.mem_range.mpr (by omega)
    have hs : s ∈ Finset.range i := Finset.mem_range.mpr (by omega)
    have hCol : max 0 (C m s i) ≤ ∑ j ∈ Finset.range i, max 0 (C m j i) :=
      Finset.single_le_sum (fun j _ ↦ le_max_left 0 (C m j i)) hs
    have hRow : (∑ j ∈ Finset.range i, max 0 (C m j i)) ≤ S i :=
      Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun j _ ↦ le_max_left 0 (C k j i)) hm
    exact ((hC m s i).bound i le_rfl x hx).trans
      ((le_max_right _ _).trans (hCol.trans (hRow.trans (le_max_right _ _))))

private theorem shrinking_radius {r d c : ℝ} (hd : 0 < d) (hc : 0 < c) :
    ∃ m : ℕ, r / ((m : ℝ) + c) < d := by
  obtain ⟨m,hm⟩ := exists_nat_gt (r/d)
  refine ⟨m,(div_lt_iff₀ (by positivity)).mpr ?_⟩
  have H := (div_lt_iff₀ hd).mp (hm.trans_le (le_add_of_nonneg_right hc.le))
  simpa only [mul_comm d] using H

set_option maxHeartbeats 1300000 in
/-- A11 (Theorem 3 with the variations of the initial curve, along families). The initial curves are `γ₀(·, 0) + h(·, ε p)`, where `h` is small with `k₀` derivatives, in a size that does not depend on `ε`, `N` or `M`. The
constants use the bounds `Mh` of `s` derivatives of `h` only, where `s` depends on `Mh`, the order `N`, the accuracy `M` and `κ`; the higher derivatives of each family must be bounded, but these bounds do not enter. A
derivative of order `i` in `p` is `ε^i` times the derivative in the parameter `ε p` of `h`; for a family that is affine in a chart of initial curves these are the weights of the paper. Each family has its own
approximations. The conclusions are those of `stage_variations`, with the radius `δ / 5` for the profile. -/
theorem stage_variations_neighbourhood {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {L T : ℝ} {γ₀ : ℝ → ℝ → ℝ³} (hγ₀ : IsAdmissibleFlow L T γ₀) {w : ℝ → ℝ} (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r) :
    ∃ a > 0, ∃ k₀ : ℕ, ∀ (Mh : ℕ → ℝ) (N : ℕ) (M κ : ℝ), ∃ s : ℕ, ∃ δ ∈ Ioo 0 r, ∃ (K : ℕ) (B ε₀ : ℝ) (q : ℕ), 0 < K ∧ 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀,
          ∀ {V' : Set P} {h : ℝ → P → ℝ³}, IsOpen V' → Convex ℝ V' → V'.Nonempty →
            (∀ p ∈ V', Periodic (h · p) L) → IsBoundedFamily k₀ (fun _ ↦ a) V' h → IsBoundedFamily s Mh V' h →
            (∀ n, ∃ C, IsBoundedFamily n (fun _ ↦ C) V' h) →
            let V : Set P := {p | ε • p ∈ V'}
            ∃ (D : ℕ → P → TerminalStage) (a : P → ℝ → ℝ → ℝ), let H : ℝ := B * |Real.log ε| ^ q
              (∀ p ∈ V, SolvesRefinedLaw L T δ ε w (fun s _ ↦ (D 0 p).Γ s 0) (D 0 p).Γ (a p)) ∧
              (∀ k ≤ K, IsSmoothStageFamily V T (D k) ∧ HasPhysicalJets V T N ε H (fun p ↦ (D k p).U) ∧ HasProfileBound w V T (δ / 5) N ε (H * ε) (D k) ∧
                (∀ t ∈ Icc 0 T, IsBoundedFamily N (fun _ ↦ H * ε) V (fun s p ↦ (D k p).Γ s t - (D 0 p).Γ s t)) ∧
                ∀ p ∈ V, IsConstantSpeedFamily L T (D k p).Γ ∧ IsOrientedNormalFrame L T (D k p).Γ (D k p).e₁ (D k p).e₂ ∧ (∀ s, (D k p).Γ s 0 = (D 0 p).Γ s 0) ∧
                  IsReparametrisation L (fun s ↦ γ₀ s 0 + h s (ε • p)) ((D k p).Γ · 0) ∧ ∀ t ∈ Icc 0 T, ∀ s, (D k p).U ((D k p).Γ s t) t = 0) ∧
              HasPhysicalJets V T N ε (H * ε ^ 2) (fun p ↦ gpResidual ε T (D 0 p).U) ∧ (∀ p ∈ V, ∀ t ∈ Icc 0 T, ∀ x, (D K p).U x t = 0 ↔ x ∈ range ((D K p).Γ · t)) ∧
              ∀ Y : P → ℝ³ → ℝ → ℝ³, ContDiffOn ℝ ∞ (fun z : P × ℝ³ × ℝ ↦ Y z.1 z.2.1 z.2.2) (V ×ˢ univ ×ˢ Icc 0 T) →
                (∀ i ≤ N, ∀ p ∈ V, ∀ v : Fin i → P, (∀ l, ‖v l‖ ≤ 1) → ∀ t ∈ Icc 0 T, ∀ l ≤ N + 1, ∀ x, ‖iteratedFDeriv ℝ l (fun x ↦ iteratedFDerivWithin ℝ i (fun q ↦ Y q x t) V p v) x‖ ≤ κ ∧
                  ‖iteratedFDeriv ℝ l (fun x ↦ iteratedFDerivWithin ℝ i (fun q ↦ derivWithin (Y q x) (Icc 0 T) t) V p v) x‖ ≤ κ) →
                ∀ i ≤ N, ∀ p ∈ V, ∀ v : Fin i → P, (∀ l, ‖v l‖ ≤ 1) → ∀ t ∈ Icc 0 T, ∀ j ≤ 2,
                  let F : ℝ³ → ℂ := fun x ↦ iteratedFDerivWithin ℝ i (fun q ↦ (fun f : ℝ³ → ℝ → ℂ ↦ backgroundDefect T f (Y q) 0)^[j] (gpResidual ε T (D K q).U) x t) V p v
                  ContDiff ℝ ∞ F ∧ (∀ l ≤ N, Integrable fun x ↦ ‖iteratedFDeriv ℝ l F x‖ ^ 2) ∧ hNorm N F ≤ ε ^ M := by
  classical
  obtain ⟨a,ha,k₀,hUniform⟩ :=
    stage_variations_uniform (P := P) hγ₀ hw hr
  refine ⟨a,ha,k₀,?_⟩
  intro Mh N M κ
  let K := max 1 ⌈4 * (M + (N : ℝ) + 8)⌉₊
  have hK : 0 < K := (Nat.zero_lt_succ 0).trans_le (le_max_left _ _)
  have hDepth : 4 * (M + (N : ℝ) + 8) ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 ⌈4 * (M + (N : ℝ) + 8)⌉₊))
  let Good (s : ℕ) (δ B ε₀ : ℝ) (q : ℕ) :=
    ∀ ε ∈ Ioo 0 ε₀, ∀ {V' : Set P} {h : ℝ → P → ℝ³}, IsOpen V' → Convex ℝ V' → V'.Nonempty →
      (∀ p ∈ V', Periodic (h · p) L) → IsBoundedFamily k₀ (fun _ ↦ a) V' h →
      IsBoundedFamily s Mh V' h → (∀ n, ∃ C, IsBoundedFamily n (fun _ ↦ C) V' h) →
      Conclusion L T γ₀ w N M κ K δ ε (B * |Real.log ε| ^ q) V' h
  suffices H : ∃ s : ℕ, ∃ δ ∈ Ioo 0 r, ∃ (B ε₀ : ℝ) (q : ℕ), 0 < ε₀ ∧ Good s δ B ε₀ q by
    obtain ⟨s,δ,hδ,B,ε₀,q,hε₀,hs⟩ := H
    exact ⟨s,δ,hδ,K,B,ε₀,q,hK,hε₀,hs⟩
  by_contra hNo
  let δ (m : ℕ) := r / ((m : ℝ) + 2)
  let e (s : ℕ) : ℝ := 1 / ((s : ℝ) + 3)
  have hδ (m : ℕ) : δ m ∈ Ioo 0 r :=
    ⟨div_pos hr (by positivity),div_lt_self hr (by linarith [Nat.cast_nonneg (α := ℝ) m])⟩
  have he (s : ℕ) : 0 < e s := by dsimp [e]; positivity
  have counter (m s : ℕ) :
      ∃ (ε : ℝ) (V : Set P) (h : ℝ → P → ℝ³),
        ε ∈ Ioo 0 (e s) ∧ IsOpen V ∧ Convex ℝ V ∧ V.Nonempty ∧
        (∀ p ∈ V, Periodic (h · p) L) ∧ IsBoundedFamily k₀ (fun _ ↦ a) V h ∧
        IsBoundedFamily (max m s) Mh V h ∧ (∀ n, ∃ C, IsBoundedFamily n (fun _ ↦ C) V h) ∧
        ¬ Conclusion L T γ₀ w N M κ K (δ m) ε ((s : ℝ) * |Real.log ε| ^ s) V h := by
    have H : ¬ Good (max m s) (δ m) (s : ℝ) (e s) s :=
      fun hGood ↦ hNo ⟨max m s,δ m,hδ m,s,e s,s,he s,hGood⟩
    unfold Good at H
    push Not at H
    obtain ⟨ε,hε,V,h,hOpen,hConv,hNe,hPeriodic,hSmall,hFinite,hBound,hFail⟩ := H
    exact ⟨ε,V,h,hε,hOpen,hConv,hNe,hPeriodic,hSmall,hFinite,hBound,hFail⟩
  choose ε V h heps ho hv hn hPer hLow hPrefix hEach hBad using counter
  obtain ⟨Mh',hAll⟩ := common_family_bounds hPrefix hEach
  obtain ⟨d,hd,hUniform⟩ := hUniform Mh'
  obtain ⟨m,hm⟩ := shrinking_radius (r := r) (c := 2) hd.1 (by norm_num)
  obtain ⟨B',ε₀',q',he',hBuild⟩ :=
    hUniform (δ m) ⟨(hδ m).1,hm⟩ N M κ K hK hDepth
  obtain ⟨η,hη,hLog⟩ := Variations.small_log_radius
  obtain ⟨t,ht⟩ := shrinking_radius (r := 1) (c := 3) (lt_min he' hη) (by norm_num)
  obtain ⟨b,hb⟩ := exists_nat_gt B'
  let s := max (max m q') (max b t)
  have hts : t ≤ s := (le_max_right _ _).trans (le_max_right _ _)
  have hbs : b ≤ s := (le_max_left _ _).trans (le_max_right _ _)
  have hqs : q' ≤ s := (le_max_right _ _).trans (le_max_left _ _)
  have het : e s ≤ e t := div_le_div_of_nonneg_left zero_le_one (by positivity)
    (add_le_add (show (t : ℝ) ≤ (s : ℝ) by exact_mod_cast hts) le_rfl)
  have hE := heps m s
  have hEmin := (hE.2.trans_le het).trans ht
  have hε₀ : ε m s ∈ Ioo 0 ε₀' := ⟨hE.1,hEmin.trans_le (min_le_left _ _)⟩
  have hlog := (hLog _ ⟨hE.1,hEmin.trans_le (min_le_right _ _)⟩).2
  have hBH : B' ≤ (s : ℝ) := hb.le.trans (by exact_mod_cast hbs)
  have hBudget := Variations.log_term_le (ε := ε m s) hBH (Nat.cast_nonneg s) hqs hlog
  have hResult : Conclusion L T γ₀ w N M κ K (δ m) (ε m s)
      (B' * |Real.log (ε m s)| ^ q') (V m s) (h m s) :=
    hBuild (ε m s) hε₀ (ho m s) (hv m s) (hn m s) (hPer m s) (hLow m s) (hAll m s)
  exact hBad m s (hResult.mono hE.1.le hBudget)

end GPFilament

end
