/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.SeedCurveFamilySolve
import GPFilament.Approximation.InitialGraphFamilyScale
import GPFilament.Phase.Geometry

/-! # Slow graph estimates after dilating the parameter -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff Matrix

namespace GPFilament.SeedCurve

open PhaseKernel ModulationTime CurveStep

local notation "State" => EuclideanSpace ℝ (Fin 2) × ℝ
local notation:74 v:74 " ×ₑ " v':75 => WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp v')

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

set_option maxHeartbeats 1300000 in
/-- Slow graphs with a fixed low bound, with variations recovered by dilating the parameter. -/
theorem seed_solve_chart_family_scaled {L T R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T)
    {U : Set C(AddCircle L,StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,State)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0:ℝ) 1, ∀ c, |c| ≤ c₀ → IsBackgroundPath L T R 𝔞 δ c b)
    (hflow : ∀ t ∈ Icc 0 T, ∀ s, (b t).c' s = deriv (b t).c s ×ₑ deriv (deriv (b t).c) s) :
    ∃ d > 0, ∃ a₀ > 0, ∃ l : ℕ → ℕ, ∀ r₀ > 0, ∃ k_g : ℕ, ∃ a_g > 0,
      ∀ Mg : ℕ → ℝ, ∃ (D N : ℕ → ℝ), (∀ j, 0 ≤ D j ∧ 1 ≤ N j) ∧
        ∀ {V' : Set P} {g' : ℝ → P → State} {δ c ε σ a : ℝ}, IsOpen V' → Convex ℝ V' →
          0 < δ → δ ≤ min d 1 → δ ≤ a_g → |c| ≤ c₀ → 0 < ε →
          σ ∈ Ioc 0 1 → a ∈ Ioc 0 1 → σ*a ≤ ε → IsSmallInitialGraph L k_g a_g σ Mg V' g' →
          let V : Set P := {p | a • p ∈ V'}
          let g (s : ℝ) (p : P) := g' s (a • p)
          let K := Icc 0 T ×ˢ V
          ∃ u₀ : ℝ → ℝ × P → State,
            (∀ q ∈ V, SolvedStateFrom T δ c 𝔾 b (g · q) (fun s t ↦ u₀ s (t,q)) 0) ∧
            (∀ j, IsBoundedFamily j N K u₀ ∧ HasSlowVariation V T j (ε * N j) u₀) ∧
            IsBoundedFamily 60 (fun _ ↦ r₀/2) K u₀ ∧
            ∀ {F : ℝ → ℝ × P → State}, (∀ q ∈ V, PeriodicState L T fun s t ↦ F s (t,q)) →
              (∀ j, ∃ B, IsBoundedFamily j (fun _ ↦ B) K F) →
              (∀ q ∈ V, JetBound 520 (Slab T) (uncurry fun s t ↦ F s (t,q)) a₀) →
              ∃ u : ℝ → ℝ × P → State,
                (∀ q ∈ V, SolvedStateFrom T δ c 𝔾 b (g · q) (fun s t ↦ u s (t,q)) (fun s t ↦ F s (t,q))) ∧
                (∀ B, 0 ≤ B → B ≤ a_g → IsBoundedFamily (l 60) (fun _ ↦ B) K F →
                  IsBoundedFamily 60 (fun _ ↦ r₀/2) K u) ∧
                ∀ j B, 0 ≤ B → B ≤ 1 → IsBoundedFamily (l j) (fun _ ↦ B) K F →
                  IsBoundedFamily j (fun _ ↦ N j) K u ∧
                    IsBoundedFamily j (fun _ ↦ D j * B) K (u - u₀) := by
  obtain ⟨d,hd,a₀,ha₀,l,C,hC,hSolve⟩ := solve_slow_family_pull hT h𝔾 hb hflow
  refine ⟨d,hd,a₀,ha₀,l,?_⟩
  intro r₀ hr₀
  -- The pointwise solver and the order-60 estimate give the two low-order tests.
  let k_g := max 520 (l 60)
  let a_g := min a₀ (min 1 (r₀/(8*(1+C 60 1))))
  have hC₆₀ := (hC 60).2 1
  have ha_g : 0 < a_g := lt_min ha₀ (lt_min one_pos (div_pos hr₀ (by positivity)))
  have haS : a_g ≤ a₀ := min_le_left _ _
  have ha₁ : a_g ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hlow : C 60 a_g * (3*a_g) ≤ r₀/2 := by
    have hag : a_g ≤ r₀/(8*(1+C 60 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h := (le_div_iff₀ (show 0 < 8*(1+C 60 1) by positivity)).mp
      hag
    exact (mul_le_mul_of_nonneg_right ((hC 60).1 ha₁) (by positivity)).trans (by
      nlinarith only [h,ha_g.le,mul_nonneg hC₆₀ ha_g.le])
  refine ⟨k_g,a_g,ha_g,?_⟩
  intro Mg
  let A (j : ℕ) := max 0 (Mg (l j))
  let D (j : ℕ) := C j (A j)
  let N₀ (j : ℕ) := 1 + D j*(1+A j) + D (j+1)*A (j+1)
  let N (j : ℕ) := N₀ j + D j
  have hA (j : ℕ) : 0 ≤ A j := le_max_left _ _
  have hD (j : ℕ) : 0 ≤ D j := (hC j).2 _
  have hN₀ (j : ℕ) : 1 ≤ N₀ j := by
    dsimp only [N₀]
    linarith [mul_nonneg (hD j) (show 0 ≤ 1+A j by positivity [hA j]),
      mul_nonneg (hD (j+1)) (hA (j+1))]
  have hNN (j : ℕ) : N₀ j ≤ N j := le_add_of_nonneg_right (hD j)
  refine ⟨D,N,fun j ↦ ⟨hD j,(hN₀ j).trans (hNN j)⟩,?_⟩
  intro V' g' δ c ε σ a hVo hVc hδ hδd hδg hc hε hσ ha hσε hg V g K
  have hV : IsOpen V := isOpen_parameter_dilation hVo a
  have hVc' : Convex ℝ V := convex_parameter_dilation hVc a
  have hKu : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc hT).prod hV.uniqueDiffOn
  have ha' : a ∈ Icc (0:ℝ) 1 := ⟨ha.1.le,ha.2⟩
  have hG (j : ℕ) : IsBoundedFamily (l j) (fun _ ↦ A j*σ) V' g' :=
    familyBound_mono (hg.bound _) le_rfl (mul_le_mul_of_nonneg_right (le_max_right _ _) hσ.1.le)
  have hC' (j : ℕ) : C j (A j*σ) ≤ D j := (hC j).1 (mul_le_of_le_one_right (hA j) hσ.2)
  have hG₆₀ := familyBound_mono hg.small (show l 60 ≤ k_g from le_max_right _ _) le_rfl
  obtain ⟨v,hv,_,hU,⟨v₀,hΔ⟩,hForced⟩ :=
    hSolve hδ (hδd.trans (min_le_left _ _)) hc hVo hVc hg.shape
      (fun j ↦ ⟨Mg j*σ,hg.bound j⟩)
      (fun q hq k hk s ↦ (slice_bound hVo.uniqueDiffOn
        (familyBound_mono hg.small (show 520 ≤ k_g from le_max_left _ _) le_rfl)
        hq hk s).trans haS)
  let u₀ (s : ℝ) (q : ℝ × P) := v s (q.1,a • q.2)
  have hU₀ (j : ℕ) (G : ℝ) (hG₀ : 0 ≤ G)
      (hG' : IsBoundedFamily (l j) (fun _ ↦ G) V' g') :=
    (hU j G hG₀ hG').slab_parameter_dilation hVo hT ha'
  have hPull (n : ℕ) : IsBoundedFamily n N K u₀ := by
    refine ⟨(hU₀ n _ (mul_nonneg (hA n) hσ.1.le) (hG n)).smooth,?_⟩
    intro j _ q hq
    have hSmall := mul_le_of_le_one_right (hA j) hσ.2
    refine ((hU₀ j _ (mul_nonneg (hA j) hσ.1.le) (hG j)).bound j le_rfl q hq).trans ?_
    refine (mul_le_mul (hC' j) (add_le_add (hδd.trans (min_le_right _ _)) hSmall)
      (add_nonneg hδ.le (mul_nonneg (hA j) hσ.1.le)) (hD j)).trans ?_
    apply le_trans _ (hNN j)
    dsimp only [N₀]
    linarith [mul_nonneg (hD (j+1)) (hA (j+1))]
  have hSlow (j : ℕ) : HasSlowVariation V T j (ε*N j) u₀ := by
    -- Dilation supplies one factor of `a` on top of the gap of size `σ`.
    have hGap : IsBoundedFamily (j+1) (fun _ ↦ σ*N₀ j) (Icc 0 T ×ˢ V')
        (v - fun s q ↦ v₀ s q.1) := by
      refine familyBound_mono (hΔ (j+1) _ (mul_nonneg (hA (j+1)) hσ.1.le) (hG (j+1))) le_rfl ?_
      calc
        _ ≤ D (j+1) * (A (j+1) * σ) :=
          mul_le_mul_of_nonneg_right (hC' (j+1)) (mul_nonneg (hA (j+1)) hσ.1.le)
        _ = σ * (D (j+1) * A (j+1)) := by ring
        _ ≤ σ * N₀ j := mul_le_mul_of_nonneg_left (by
          dsimp only [N₀]
          linarith [mul_nonneg (hD j) (show 0 ≤ 1+A j by positivity [hA j])]) hσ.1.le
    have H := slowVariation_parameter_dilation_of_gap hT hVo
      (mul_nonneg hσ.1.le (zero_le_one.trans (hN₀ j))) ha' hGap
    intro e he
    apply familyBound_mono (H e he) le_rfl
    rw [← mul_assoc,mul_comm a σ]
    exact mul_le_mul hσε (hNN j) (zero_le_one.trans (hN₀ j)) hε.le
  refine ⟨u₀,fun q hq ↦ hv (a • q) hq,fun j ↦ ⟨hPull j,hSlow j⟩,?_,?_⟩
  · exact familyBound_mono (hU₀ 60 a_g ha_g.le hG₆₀) le_rfl
      ((mul_le_mul_of_nonneg_left (by linarith only [hδg,ha_g.le]) ((hC 60).2 a_g)).trans hlow)
  · intro F hFp hFb hFs
    obtain ⟨u,hu,_,hB⟩ := hForced (A := fun q : P ↦ a • q) hV hVc'
      (fun _ hp ↦ hp) (fun j ↦ ⟨Mg j*σ,(hg.bound j).parameter_dilation hVo ha'⟩)
      hFp hFb hFs
    have hEst (j : ℕ) (G B : ℝ) (hG₀ : 0 ≤ G) (hB₀ : 0 ≤ B) (hB₁ : B ≤ 1)
        (hG' : IsBoundedFamily (l j) (fun _ ↦ G) V' g')
        (hF : IsBoundedFamily (l j) (fun _ ↦ B) K F) :
        IsBoundedFamily j (fun _ ↦ C j G*(δ+G+B)) K u ∧
          IsBoundedFamily j (fun _ ↦ C j G*B) K (u-u₀) := by
      have hh := hB j G B hG₀ hB₀ hB₁ (hG'.parameter_dilation hVo ha') hF
      have h := familyBound_add hKu
        (mul_nonneg ((hC j).2 G) (add_nonneg hδ.le hG₀))
        (mul_nonneg ((hC j).2 G) hB₀) (hU₀ j G hG₀ hG') hh
      rw [← mul_add] at h
      exact ⟨familyBound_congr h (fun s q _ ↦ by
        change u s q = u₀ s q + (u s q-u₀ s q)
        abel),hh⟩
    refine ⟨u,hu,?_,?_⟩
    · intro B hB₀ hBg hF
      have H := (hEst 60 a_g B ha_g.le hB₀ (hBg.trans ha₁) hG₆₀ hF).1
      exact familyBound_mono H le_rfl
        ((mul_le_mul_of_nonneg_left (by linarith only [hδg,hBg]) ((hC 60).2 a_g)).trans hlow)
    · intro j B hB₀ hB₁ hF
      obtain ⟨hval,hdiff⟩ := hEst j (A j*σ) B (mul_nonneg (hA j) hσ.1.le) hB₀ hB₁ (hG j) hF
      refine ⟨familyBound_mono hval le_rfl ?_,familyBound_mono hdiff le_rfl
        (mul_le_mul_of_nonneg_right (hC' j) hB₀)⟩
      have hsmall := mul_le_of_le_one_right (hA j) hσ.2
      refine (mul_le_mul (hC' j) (add_le_add (add_le_add (hδd.trans (min_le_right _ _)) hsmall) hB₁)
        (by positivity [hδ.le,hA j,hσ.1.le,hB₀]) (hD j)).trans ?_
      dsimp only [N,N₀]
      nlinarith only [mul_nonneg (hD (j+1)) (hA (j+1))]

end GPFilament.SeedCurve
