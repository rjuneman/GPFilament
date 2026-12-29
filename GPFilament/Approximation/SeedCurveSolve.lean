/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.SeedCurvePath
import GPFilament.Curve.Corrected
import GPFilament.Approximation.ModulationBounds

/-! # The unforced and forced slow states -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff Matrix

namespace GPFilament.SeedCurve

open CurveMap CurveStep PhaseKernel ModulationTime MotionFamily

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation:74 v:74 " ×ₑ " v':75 => WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp v')
local notation "State" => ℝ² × ℝ

theorem seed_background_bounds {L T R 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T) (hc₀ : 0 ≤ c₀)
    {b : ℝ → Background} (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ c, |c| ≤ c₀ → IsBackgroundPath L T R 𝔞 δ c b)
    (k f : ℕ) :
    ∃ N ≥ 1, ∀ {δ c : ℝ}, δ ∈ Icc (0 : ℝ) 1 → |c| ≤ c₀ →
      IsBackgroundFamily L R 𝔞 δ c k N (Icc 0 T) b ∧
        IsBackgroundFamily L R 𝔞 δ c f N (Icc 0 T) b := by
  obtain ⟨B,_,hB⟩ := backgrounds_rescaled hT hc₀ hb k
  obtain ⟨F,_,hF⟩ := backgrounds_rescaled hT hc₀ hb f
  let N := max 1 (max B F)
  refine ⟨N,le_max_left _ _,fun hδ hc ↦ ?_⟩
  have enlarge {j : ℕ} {D : ℝ} {δ c : ℝ}
      (h : IsBackgroundFamily L R 𝔞 δ c j D (Icc 0 T) (fun t ↦ b (1*t))) (hD : D ≤ N) :
      IsBackgroundFamily L R 𝔞 δ c j N (Icc 0 T) b := by
    refine ⟨?_,?_,?_⟩
    · simpa only [one_mul] using h.slice
    · simpa only [one_mul] using finite_family_mono h.jet le_rfl (fun _ _ ↦ hD)
    · simpa only [one_mul] using finite_family_mono h.curve le_rfl (fun _ _ ↦ hD)
  exact ⟨enlarge (hB hδ hc zero_lt_one le_rfl (one_mul T)) ((le_max_left _ _).trans (le_max_right _ _)),
    enlarge (hF hδ hc zero_lt_one le_rfl (one_mul T)) ((le_max_right _ _).trans (le_max_right _ _))⟩

structure SolvedState {L : ℝ} [Fact (0 < L)] (T δ c : ℝ)
    (𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,State))
    (b : ℝ → Background) (u F : ℝ → ℝ → State) : Prop where
  shape : SmoothState L T u
  initial : ∀ s, u s 0 = 0
  defect : ∀ g lam s, ∀ t ∈ Icc 0 T, chartDefect L 1 δ c T 𝔾 b u g lam 0 s t = F s t

theorem solve_slow_states {L T R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T)
    {U : Set C(AddCircle L,StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,State)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0:ℝ) 1, ∀ c, |c| ≤ c₀ → IsBackgroundPath L T R 𝔞 δ c b)
    (hflow : ∀ t ∈ Icc 0 T, ∀ s, (b t).c' s = deriv (b t).c s ×ₑ deriv (deriv (b t).c) s) :
    ∃ d > 0, ∃ a₀ > 0, ∃ (l : ℕ → ℕ) (C : ℕ → ℝ), (∀ n, 0 ≤ C n) ∧
      ∀ {δ c : ℝ}, 0 < δ → δ ≤ d → |c| ≤ c₀ →
        ∃ u₀ : ℝ → ℝ → State, SolvedState T δ c 𝔾 b u₀ 0 ∧
          (∀ n, JetBound n (Slab T) (uncurry u₀) (C n*δ)) ∧
          ∀ {F : ℝ → ℝ → State}, SmoothState L T F →
            JetBound 520 (Slab T) (uncurry F) a₀ →
            ∃ u : ℝ → ℝ → State, SolvedState T δ c 𝔾 b u F ∧
              ∀ n {B : ℝ}, B ≤ 1 → JetBound (l n) (Slab T) (uncurry F) B →
                JetBound n (Slab T) (uncurry u) (C n*(δ+B)) ∧
                JetBound n (Slab T) (uncurry (u-u₀)) (C n*B) := by
  obtain ⟨M,hM,r,hr,η,hη,hηr,κ,hκ,d,hd,C,hSolve⟩ := forced_family hT h𝔾 hb hflow
  obtain ⟨A,hA,hJet⟩ := state_jet_bound (L := L) hT
  choose D hD hData using fun n ↦ packed_seminorm_bound (L := L) hT n
  let a₀ := κ/(D 24+1)
  have ha₀ : 0 < a₀ := div_pos hκ (by linarith [hD 24])
  let l (n : ℕ) := 40+20*(n+24)
  let K (n : ℕ) := A n * max 0 (C n) *
    (1 + D (n+12) + (1+D (n+12))*D 1)
  have hK (n : ℕ) : 0 ≤ K n := by
    unfold K
    have := hA n
    have := hD (n+12)
    have := hD 1
    positivity
  refine ⟨d,hd,a₀,ha₀,l,K,hK,?_⟩
  intro δ c hδ hδd hc
  obtain ⟨Φ,J,hΦ,_,_,hS,hDiff,_⟩ := hSolve hδ hδd hc
  have hMzero (k : ℕ) : M k (0 : graphSpace L T × initialSpace L) = 0 := map_zero (M k)
  obtain ⟨z₀,hz₀,hz₀η,_,hz₀J⟩ := hS 0 (by rw [hMzero]; exact hκ.le)
  have low {z : graphSpace L T} (h : graphSeminorm Fact.out hT 2 z ≤ η) :
      graphSeminorm Fact.out hT 0 z ≤ r :=
    (((graph_graded Fact.out hT).mono (by decide : 0 ≤ (2:ℕ)) z).trans h).trans hηr
  have solved {z : graphSpace L T} (hz : graphSeminorm Fact.out hT 2 z ≤ η) {F : ℝ → ℝ → State}
      (hF : SmoothState L T F) (he : Φ z = (hF.packed,0)) : SolvedState T δ c 𝔾 b (state z) F := by
    refine ⟨state_smooth z,fun s ↦ ?_,fun g lam s t ht ↦ ?_⟩
    · have h := (hΦ z (low hz)).1 s
      rw [he] at h
      change 0 = ((z.1 : ℝ → ℝ → StateValue) s 0) at h
      exact (congrArg split h).symm.trans (map_zero split)
    · rw [chartDefect_slow_eq hΦ (low hz) g lam s ht,he,state_split]
      exact packed_at hF ht s
  have h0 : SmoothState L T (0 : ℝ → ℝ → State) :=
    ⟨contDiffOn_const,fun _ _ ↦ ⟨fun _ ↦ rfl,fun _ ↦ rfl⟩⟩
  have hpack0 : h0.packed = 0 := by
    apply Subtype.ext
    apply Subtype.ext
    funext s t
    by_cases ht : t ∈ Icc 0 T
    · rw [ofPath_apply (hs := h0.smooth) (hf := h0.periodic) s ht]
      change split.symm 0 = 0
      exact map_zero split.symm
    · exact pathSpace.zero_outside h0.packed.1 ht s
  have h0K (n : ℕ) : A n * max 0 (C n) ≤ K n := by
    have hKn : 1 ≤ 1+D (n+12)+(1+D (n+12))*D 1 := by
      have h := hD (n+12)
      have hd' := hD 1
      linarith [mul_nonneg (by linarith : 0 ≤ 1+D (n+12)) hd']
    exact le_mul_of_one_le_right (mul_nonneg (hA n) (le_max_left _ _)) hKn
  refine ⟨state z₀,solved hz₀η h0 (by simpa only [hpack0,Prod.mk_zero_zero] using hz₀),?_ ,?_⟩
  · intro n
    have h := hz₀J n
    rw [hMzero,add_zero] at h
    refine (hJet n z₀).mono ?_
    calc
      _ ≤ A n * (C n*δ) := mul_le_mul_of_nonneg_left h (hA n)
      _ ≤ A n * (max 0 (C n)*δ) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.le) (hA n)
      _ ≤ K n * δ := by rw [← mul_assoc]; gcongr; exact h0K n
  intro F hF hF₀
  let data : graphSpace L T × initialSpace L := (hF.packed,0)
  have h_data (n : ℕ) : M n data = graphSeminorm Fact.out hT n hF.packed := by
    rw [hM]
    simp [data,circleNorm]
  have h_low : M 24 data ≤ κ := by
    rw [h_data]
    have h := hData 24 hF (show JetBound (40+20*24) (Slab T) (uncurry F) a₀ from hF₀)
    calc
      _ ≤ D 24 * a₀ := h
      _ ≤ (D 24+1)*a₀ := by gcongr; linarith
      _ = κ := by dsimp [a₀]; field_simp [show D 24+1 ≠ 0 by linarith [hD 24]]
  obtain ⟨z,hz,hzη,_,hzJ⟩ := hS data h_low
  refine ⟨state z,solved hzη hF hz,?_⟩
  intro n B hB₁ hFJ
  have hB := hFJ.nonneg
  have hdB (k : ℕ) (hk : k ≤ n+24) : M k data ≤ D k*B := by
    rw [h_data]
    exact hData k hF (hFJ.of_le_order (by unfold l; omega))
  let Cn := max 0 (C n)
  let Dn := D (n+12)
  have hCn : 0 ≤ Cn := le_max_left _ _
  have hDn : 0 ≤ Dn := hD _
  have hD₁ := hD 1
  have hzN : graphSeminorm Fact.out hT n z ≤ Cn*(δ+Dn*B) := by
    have H := hzJ n
    refine H.trans (mul_le_mul (le_max_right _ _) ?_ (by positivity [apply_nonneg (M (n+12)) data]) hCn)
    gcongr
    exact hdB (n+12) (by omega)
  have heB : A n * (Cn*(δ+Dn*B)) ≤ K n*(δ+B) := by
    unfold K
    change _ ≤ A n * Cn * (1+Dn+(1+Dn)*D 1) * (δ+B)
    have H : δ+Dn*B ≤ (1+Dn+(1+Dn)*D 1)*(δ+B) := by
      nlinarith [mul_nonneg hDn hδ.le,mul_nonneg (mul_nonneg (by linarith : 0 ≤ 1+Dn) hD₁)
        (add_nonneg hδ.le hB)]
    rw [← mul_assoc, mul_assoc (A n * Cn)]
    exact mul_le_mul_of_nonneg_left H (mul_nonneg (hA n) hCn)
  refine ⟨(hJet n z).mono ((mul_le_mul_of_nonneg_left hzN (hA n)).trans heB),?_⟩
  have hΔ := hDiff z z₀ hzη hz₀η (by rw [hz]; exact h_low)
    (by rw [hz₀,hMzero]; exact hκ.le) n
  rw [hz,hz₀] at hΔ
  have he : data - (0 : graphSpace L T × initialSpace L) = data := sub_zero data
  simp only [he,hMzero,add_zero] at hΔ
  have hΔ' : graphSeminorm Fact.out hT n (z-z₀) ≤ Cn*((Dn+(1+Dn)*D 1)*B) := by
    refine hΔ.trans (mul_le_mul (le_max_right _ _) ?_ (by
      have h₁ : 0 ≤ M (n+12) data := apply_nonneg _ _
      have h₂ : 0 ≤ M 1 data := apply_nonneg _ _
      positivity) hCn)
    calc
      _ ≤ Dn*B+(1+Dn*B)*(D 1*B) := by
        have hN := hdB (n+12) (by omega)
        have hM₁ := hdB 1 (by omega)
        gcongr
      _ ≤ Dn*B+(1+Dn)*(D 1*B) := by gcongr; exact mul_le_of_le_one_right hDn hB₁
      _ = _ := by ring
  rw [← state_sub]
  refine (hJet n (z-z₀)).mono ((mul_le_mul_of_nonneg_left hΔ' (hA n)).trans ?_)
  unfold K
  calc
    _ = (A n * Cn) * ((Dn+(1+Dn)*D 1)*B) := by ring
    _ ≤ _ := by
      change _ ≤ A n * Cn * (1+Dn+(1+Dn)*D 1)*B
      rw [mul_assoc (A n * Cn)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by linarith) hB) (mul_nonneg (hA n) hCn)

end GPFilament.SeedCurve
