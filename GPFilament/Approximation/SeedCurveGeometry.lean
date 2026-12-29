/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CurveStepFamily
public import GPFilament.Approximation.CurveStepRotation
import GPFilament.Inner.RelativePhase

/-! # The uniform interpolation chart and relative phase in slow time -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament.SeedCurve

open CurveStep ModulationTime PhaseKernel RelativePhase

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "State" => ℝ² × ℝ

theorem seed_interpolating_chart {L T R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T)
    {U : Set C(AddCircle L,StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,State)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0:ℝ) 1, ∀ c, |c| ≤ c₀ → IsBackgroundPath L T R 𝔞 δ c b)
    (hc₀ : 0 ≤ c₀) :
    ∃ r > 0, ∃ m₀ > 0, ∃ M₁ : ℕ → ℝ, (∀ n, 0 ≤ M₁ n) ∧
      ∀ {δ c A : ℝ} {k : ℕ} {u h : ℝ → ℝ → State}, δ ∈ Icc (0:ℝ) 1 → |c| ≤ c₀ →
        0 < A → A ≤ 1 → IsGraphFamily L r (Icc 0 T) u → IsGraphFamily L r (Icc 0 T) (u+h) →
        JetBound (k+10) (Slab T) (uncurry u) 1 → JetBound (k+10) (Slab T) (uncurry h) A →
        let B (v : Parameter) := b v.1
        let z := interpolate A u h
        ∃ (g : ℝ → Parameter → ℝ) (lam : Parameter → ℝ), IsChartFamily L ρ₁ (params T A) B z g lam ∧
          let Γ := chartGeometry L B z g lam
          let γ : ℝ → Parameter → ℝ³ := fun s v ↦ (Γ s v).1
          let e₁ : ℝ → Parameter → ℝ³ := fun s v ↦ (Γ s v).2.1.1
          let e₂ : ℝ → Parameter → ℝ³ := fun s v ↦ (Γ s v).2.1.2
          IsTubeFamily L k M₁ m₀ (params T A) lam γ e₁ e₂ ∧
            IsBoundedFamily k M₁ (params T A) (timeRate T A 1 γ) ∧
            IsBoundedFamily k M₁ (params T A) (timeRate T A 1 e₁) ∧
            IsBoundedFamily k M₁ (params T A) (timeRate T A 1 e₂) := by
  obtain ⟨r,hr,m₀,hm₀,hChart⟩ := chart_all_orders (𝔞 := 𝔞) (c₀ := c₀) h𝔾
  choose D hD hBg using fun i ↦ stage_time_background hT hb hc₀ (i+1)
  let N (i : ℕ) := D i + interpolationBound (i+9) 1 1
  obtain ⟨M,hM,H⟩ := hChart N
  refine ⟨r,hr,m₀,hm₀,M,hM,?_⟩
  intro δ c A k u h hδ hc hA hA₁ hu hh hU hH B z
  have hn (i : ℕ) : 0 ≤ interpolationBound (i+9) 1 1 := by unfold interpolationBound; positivity
  have hN (i : ℕ) : interpolationBound (i+9) 1 1 ≤ N i :=
    le_add_of_nonneg_left (hD i)
  have hNB (i : ℕ) : D i ≤ N i := le_add_of_nonneg_right (hn i)
  have hB (i : ℕ) := hBg i hA zero_lt_one le_rfl (one_mul T) hδ hc
  have hB' (i : ℕ) : IsBackgroundFamily L R 𝔞 δ c (i+1) (N i) (params T A) B :=
    ⟨by simpa only [one_mul] using (hB i).1.slice,
      by simpa only [one_mul] using finite_family_mono (hB i).1.jet le_rfl (fun _ _ ↦ hNB i),
      by simpa only [one_mul] using finite_family_mono (hB i).1.curve le_rfl (fun _ _ ↦ hNB i)⟩
  have hRw (i : ℕ) : IsBoundedFamily (i+1) (fun _ ↦ N i) (params T A)
      (timeRate T A 1 fun s v ↦ (backgroundJet (B v) δ c s,(B v).c s)) := by
    simpa only [one_mul] using finite_family_mono (hB i).2 le_rfl (fun _ _ ↦ hNB i)
  have hZ (i : ℕ) (hi : i ≤ k) :
      IsBoundedFamily (i+9) (fun _ ↦ N i) (params T A) z :=
    family_of_jet (((interpolate_bound hT hA hA₁ (hU.of_le_order (by omega))
      (by simpa only [one_mul] using hH.of_le_order (show i+9 ≤ k+10 by omega))).mono (hN i)))
  have hRate (i : ℕ) (hi : i ≤ k) :
      IsBoundedFamily (i+9) (fun _ ↦ N i) (params T A) (timeRate T A 1 z) := by
    have huR := family_rate hT (hU.of_le_order (show i+9+1 ≤ k+10 by omega))
    have hhR := family_rate hT (hH.of_le_order (show i+9+1 ≤ k+10 by omega))
    have h := interpolate_bound (C := 1) hT hA hA₁ huR (by simpa only [one_mul] using hhR)
    refine family_of_jet ((h.mono (hN i)).congr (fun p hp ↦ ?_))
    simpa only [z,uncurry,inv_one,one_smul] using (interpolate_rate (c := 1) hT hA hU.smooth hH.smooth p.1 hp.2)
  exact H hT hA hδ hc (interpolate_graph hA hu hh hU.smooth hH.smooth)
    (fun i _ ↦ hB' i) hZ (fun i _ ↦ hRw i) hRate

theorem seed_phase_bounds {L T m₀ : ℝ} (hL : 0 < L) (hT : 0 < T) (hm₀ : 0 < m₀)
    (M₁ : ℕ → ℝ) :
    ∃ M : ℕ → ℝ, ∃ ρₘ > 0, ∃ C₁ : ℕ → ℝ, ∀ {A ρ₀ : ℝ} {k : ℕ} {C₀ : ℕ → ℝ},
      0 < A → ρ₀ ∈ Ioc 0 ρₘ → (∀ n, C₁ n ≤ C₀ n) →
      ∀ {lam : Parameter → ℝ} {γ u₁ u₂ : ℝ → Parameter → ℝ³},
        IsTubeFamily L (k+7) M₁ m₀ (params T A) lam γ u₁ u₂ →
        IsBoundedFamily k M₁ (params T A) (timeRate T A 1 γ) →
        IsBoundedFamily k M₁ (params T A) (timeRate T A 1 u₁) →
        IsBoundedFamily k M₁ (params T A) (timeRate T A 1 u₂) →
        ∃ (n : ℤ) (Φ : ℝ → Parameter → ℝ² → ℝ) (β : ℝ → Parameter → ℝ),
          let e₁ (s : ℝ) (v : Parameter) := (turnFrame L n (u₁ · v) (u₂ · v)).1 s
          let e₂ (s : ℝ) (v : Parameter) := (turnFrame L n (u₁ · v) (u₂ · v)).2 s
          IsTubeFamily L k M m₀ (params T A) lam γ e₁ e₂ ∧
          IsRelativePhase L ρ₀ (params T A) γ e₁ e₂ Φ β ∧
          (∀ j ≤ k, IsPhaseBounded L ρ₀ j (C₀ j) (params T A) lam γ e₁ e₂ Φ β) ∧
          (∀ f ∈ ({γ,e₁,e₂} : Set (ℝ → Parameter → ℝ³)),
            IsBoundedFamily k M (params T A) (timeRate T A 1 f)) := by
  obtain ⟨ρₘ,hρₘ,M₂,C₁,hPhase⟩ := relative_phase (P := Parameter) hL hm₀ M₁
  let D := max 1 (M₁ 1 + M₂ 1)
  let M (k : ℕ) := max (M₂ k) (max (M₁ k) (rotationBound k D ℝ³ * orderBound M₁ k))
  have hD : 1 ≤ D := le_max_left _ _
  refine ⟨M,ρₘ,hρₘ,C₁,?_⟩
  intro A ρ₀ k C₀ hA hρ₀ hC lam γ u₁ u₂ hTube hγ h₁ h₂
  let K := params T A
  have hKn : K.Nonempty := ⟨0,params_origin hT.le hA.le⟩
  have hu := params_unique hT hA
  obtain ⟨n,Φ,β,hΦ,hΦB⟩ := hPhase hKn (params_convex T A) hu
    (IsTubeFamily.of_le hTube (by omega : 7 ≤ k+7))
  let e₁ (s : ℝ) (v : Parameter) := (turnFrame L n (u₁ · v) (u₂ · v)).1 s
  let e₂ (s : ℝ) (v : Parameter) := (turnFrame L n (u₁ · v) (u₂ · v)).2 s
  have hTurn := (hΦB k hTube).1
  have hn : |turnFrequency L n| ≤ D :=
    (turn_bound_of_families hu hKn (IsTubeFamily.of_le hTube (by omega : 1 ≤ k+7))
      (IsTubeFamily.of_le hTurn (by omega : 1 ≤ k+7))).trans (le_max_right _ _)
  have hM₂ (i : ℕ) : M₂ i ≤ M i := le_max_left _ _
  have hM₁ (i : ℕ) : M₁ i ≤ M i := (le_max_left _ _).trans (le_max_right _ _)
  have hMR (i : ℕ) : rotationBound i D ℝ³ * orderBound M₁ i ≤ M i :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨n,Φ,β,⟨hTurn.framed,hTurn.periodic,hTurn.chord,
    finite_family_mono hTurn.curve (by omega : k ≤ k+7) (fun i _ ↦ hM₂ i),
    finite_family_mono hTurn.fst (by omega : k ≤ k+7) (fun i _ ↦ hM₂ i),
    finite_family_mono hTurn.snd (by omega : k ≤ k+7) (fun i _ ↦ hM₂ i)⟩,
    (phase_restrict hΦ (hΦB k hTube).2 hρ₀.2 (hC k)).1,?_ ,?_⟩
  · intro j hj
    exact (phase_restrict hΦ (hΦB j (IsTubeFamily.of_le hTube (by omega : j+7 ≤ k+7))).2
      hρ₀.2 (hC j)).2
  · have hRates := turned_rate_bounds hT hA hD hn hTube.fst.smooth hTube.snd.smooth h₁ h₂
    intro f hf
    rcases (by simpa only [mem_insert_iff,mem_singleton_iff] using hf : f = γ ∨ f = e₁ ∨ f = e₂)
      with rfl | rfl | rfl
    · exact finite_family_mono hγ le_rfl (fun i _ ↦ hM₁ i)
    · exact finite_family_mono hRates.1 le_rfl (fun i _ ↦ hMR i)
    · exact finite_family_mono hRates.2 le_rfl (fun i _ ↦ hMR i)

end GPFilament.SeedCurve
