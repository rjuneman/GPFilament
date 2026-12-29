/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.SeedCurveGeometry
public import GPFilament.Approximation.CurveStepFamilyPath
public import GPFilament.Approximation.CurveStepFamilyRotation
import GPFilament.Approximation.ChartForcingInputs
import GPFilament.Approximation.CurveStepFamilyRates
import GPFilament.Approximation.ModulationBounds
import GPFilament.Approximation.SeedCurveSolve
public import GPFilament.Approximation.SeedCurveInner
import GPFilament.Approximation.CurveStepRotation
import GPFilament.Approximation.TubeStepPhase

/-! # Joint chart interpolation and relative phase for the slow seed -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament.SeedCurve

open CurveStep ChartForcing ModulationTime MotionTaylor PhaseKernel RelativePhase

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "State" => EuclideanSpace ℝ (Fin 2) × ℝ

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem seed_interpolating_family_chart_uniform {L T R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T)
    {U : Set C(AddCircle L,StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,State)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0:ℝ) 1, ∀ c, |c| ≤ c₀ → IsBackgroundPath L T R 𝔞 δ c b)
    (hc₀ : 0 ≤ c₀) :
    ∃ r > 0, ∃ m₀ > 0, ∀ (Nᵤ : ℕ → ℝ), (∀ i, 0 ≤ Nᵤ i) → ∃ M₁ : ℕ → ℝ, (∀ n, 0 ≤ M₁ n) ∧
      ∀ {V : Set P} {δ c A : ℝ} {k : ℕ} {u h : ℝ → ℝ × P → State},
        IsOpen V → Convex ℝ V → V.Nonempty → δ ∈ Icc (0:ℝ) 1 → |c| ≤ c₀ →
        0 < A → A ≤ 1 → IsGraphFamily L r (Icc 0 T ×ˢ V) u → IsGraphFamily L r (Icc 0 T ×ˢ V) (u+h) →
        (∀ j ≤ k, JetBound (j+10) (Domain (Icc 0 T ×ˢ V)) (uncurry u) (Nᵤ j)) →
        JetBound (k+10) (Domain (Icc 0 T ×ˢ V)) (uncurry h) A →
        let B (v : ℝ × (P × ℝ)) := b v.1
        let z := familyInterpolate A u h
        ∃ (g : ℝ → ℝ × (P × ℝ) → ℝ) (lam : ℝ × (P × ℝ) → ℝ),
          IsChartFamily L ρ₁ (familyParams V T A) B z g lam ∧
          let Γ := chartGeometry L B z g lam
          let γ : ℝ → ℝ × (P × ℝ) → ℝ³ := fun s v ↦ (Γ s v).1
          let e₁ : ℝ → ℝ × (P × ℝ) → ℝ³ := fun s v ↦ (Γ s v).2.1.1
          let e₂ : ℝ → ℝ × (P × ℝ) → ℝ³ := fun s v ↦ (Γ s v).2.1.2
          IsTubeFamily L k M₁ m₀ (familyParams V T A) lam γ e₁ e₂ ∧
            IsBoundedFamily k M₁ (familyParams V T A) (familyTimeRate V T A 1 γ) ∧
            IsBoundedFamily k M₁ (familyParams V T A) (familyTimeRate V T A 1 e₁) ∧
            IsBoundedFamily k M₁ (familyParams V T A) (familyTimeRate V T A 1 e₂) := by
  obtain ⟨r,hr,m₀,hm₀,hChart⟩ := family_chart_orders (P := ℝ × (P × ℝ)) (𝔞 := 𝔞) (c₀ := c₀) h𝔾
  refine ⟨r,hr,m₀,hm₀,?_⟩
  intro Nᵤ hNᵤ
  choose D hD hBg using fun i ↦ stage_time_background_family (P := P) hT hb hc₀ (i+1)
  let N (i : ℕ) := D i + interpolationBound (i+9) (Nᵤ i) 1
  obtain ⟨M,hM,H⟩ := hChart N
  refine ⟨M,hM,?_⟩
  intro V δ c A k u h hVo hVc hVne hδ hc hA hA₁ hu hh hU hH B z
  let K := familyParams V T A
  have hV := hVo.uniqueDiffOn (𝕜 := ℝ)
  have hK : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc hT).prod (hV.prod (uniqueDiffOn_Icc hA))
  have hKc : Convex ℝ K := (convex_Icc 0 T).prod (hVc.prod (convex_Icc 0 A))
  obtain ⟨q,hq⟩ := hVne
  have hKne : K.Nonempty := ⟨(0,q,0),⟨le_rfl,hT.le⟩,hq,⟨le_rfl,hA.le⟩⟩
  have hn (i : ℕ) : 0 ≤ interpolationBound (i+9) (Nᵤ i) 1 := by
    unfold interpolationBound
    exact add_nonneg (hNᵤ i) (by positivity)
  have hN (i : ℕ) : interpolationBound (i+9) (Nᵤ i) 1 ≤ N i :=
    le_add_of_nonneg_left (hD i)
  have hNB (i : ℕ) : D i ≤ N i := le_add_of_nonneg_right (hn i)
  have hB (i : ℕ) := hBg i hV hA zero_lt_one le_rfl (one_mul T) hδ hc
  have hB' (i : ℕ) : IsBackgroundFamily L R 𝔞 δ c (i+1) (N i) K B :=
    ⟨by simpa only [one_mul] using (hB i).1.slice,
      by simpa only [one_mul] using finite_family_mono (hB i).1.jet le_rfl (fun _ _ ↦ hNB i),
      by simpa only [one_mul] using finite_family_mono (hB i).1.curve le_rfl (fun _ _ ↦ hNB i)⟩
  have hRw (i : ℕ) : IsBoundedFamily (i+1) (fun _ ↦ N i) K
      (familyTimeRate V T A 1 fun s v ↦ (backgroundJet (B v) δ c s,(B v).c s)) := by
    simpa only [one_mul] using finite_family_mono (hB i).2 le_rfl (fun _ _ ↦ hNB i)
  have hZ (i : ℕ) (hi : i ≤ k) :
      IsBoundedFamily (i+9) (fun _ ↦ N i) K z :=
    family_of_jet ((family_interpolate_bound hT hV hA hA₁ ((hU i hi).of_le_order (by omega))
      (by simpa only [one_mul] using hH.of_le_order (show i+9 ≤ k+10 by omega))).mono (hN i))
  have hRate (i : ℕ) (hi : i ≤ k) :
      IsBoundedFamily (i+9) (fun _ ↦ N i) K (familyTimeRate V T A 1 z) := by
    have huR := family_time_jet hT hV (hU i hi)
    have hhR := family_time_jet hT hV (hH.of_le_order (show i+9+1 ≤ k+10 by omega))
    have h := family_interpolate_bound (C := 1) hT hV hA hA₁ huR (by simpa only [one_mul] using hhR)
    refine family_of_jet ((h.mono (hN i)).congr (fun p hp ↦ ?_))
    simpa only [z,uncurry,inv_one,one_smul] using
      (family_interpolate_rate (c := 1) hT hV hA (hU i hi).smooth hH.smooth p.1 hp.2)
  exact H hKc hK hKne hδ hc (family_interpolate_graph hA hu hh (hU 0 (Nat.zero_le _)).smooth hH.smooth)
    (fun i _ ↦ hB' i) hZ (fun i _ ↦ hRw i) hRate

theorem seed_family_phase_bounds {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {L m₀ : ℝ} (hL : 0 < L) (hm₀ : 0 < m₀) (M₁ : ℕ → ℝ) :
    ∃ M : ℕ → ℝ, ∃ ρₘ > 0, ∃ C₁ : ℕ → ℝ,
      ∀ {K : Set Q} {ρ₀ : ℝ} {k : ℕ} {C₀ : ℕ → ℝ} {d : Q},
        K.Nonempty → Convex ℝ K → UniqueDiffOn ℝ K → ρ₀ ∈ Ioc 0 ρₘ → (∀ n, C₁ n ≤ C₀ n) →
      ∀ {lam : Q → ℝ} {γ u₁ u₂ : ℝ → Q → ℝ³},
        IsTubeFamily L (k+7) M₁ m₀ K lam γ u₁ u₂ →
        IsBoundedFamily k M₁ K (familyDirectionalRate K 1 d γ) →
        IsBoundedFamily k M₁ K (familyDirectionalRate K 1 d u₁) →
        IsBoundedFamily k M₁ K (familyDirectionalRate K 1 d u₂) →
        ∃ (n : ℤ) (Φ : ℝ → Q → EuclideanSpace ℝ (Fin 2) → ℝ) (β : ℝ → Q → ℝ),
          let e₁ (s : ℝ) (v : Q) := (turnFrame L n (u₁ · v) (u₂ · v)).1 s
          let e₂ (s : ℝ) (v : Q) := (turnFrame L n (u₁ · v) (u₂ · v)).2 s
          IsTubeFamily L k M m₀ K lam γ e₁ e₂ ∧
          IsRelativePhase L ρ₀ K γ e₁ e₂ Φ β ∧
          (∀ j ≤ k, IsPhaseBounded L ρ₀ j (C₀ j) K lam γ e₁ e₂ Φ β) ∧
          (∀ f ∈ ({γ,e₁,e₂} : Set (ℝ → Q → ℝ³)),
            IsBoundedFamily k M K (familyDirectionalRate K 1 d f)) := by
  obtain ⟨ρₘ,hρₘ,M₂,C₁,hPhase⟩ := relative_phase (P := Q) hL hm₀ M₁
  let D := max 1 (M₁ 1 + M₂ 1)
  let M (k : ℕ) := max (M₂ k) (max (M₁ k) (rotationBound k D ℝ³ * orderBound M₁ k))
  have hD : 1 ≤ D := le_max_left _ _
  refine ⟨M,ρₘ,hρₘ,C₁,?_⟩
  intro K ρ₀ k C₀ d hKn hKc hu hρ₀ hC lam γ u₁ u₂ hTube hγ h₁ h₂
  obtain ⟨n,Φ,β,hΦ,hΦB⟩ := hPhase hKn hKc hu (IsTubeFamily.of_le hTube (by omega : 7 ≤ k+7))
  let e₁ (s : ℝ) (v : Q) := (turnFrame L n (u₁ · v) (u₂ · v)).1 s
  let e₂ (s : ℝ) (v : Q) := (turnFrame L n (u₁ · v) (u₂ · v)).2 s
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
  · have hRates := family_turned_rate_bounds hu hD hn hTube.fst.smooth hTube.snd.smooth h₁ h₂
    intro f hf
    rcases (by simpa only [mem_insert_iff,mem_singleton_iff] using hf : f = γ ∨ f = e₁ ∨ f = e₂)
      with rfl | rfl | rfl
    · exact finite_family_mono hγ le_rfl (fun i _ ↦ hM₁ i)
    · exact finite_family_mono hRates.1 le_rfl (fun i _ ↦ hMR i)
    · exact finite_family_mono hRates.2 le_rfl (fun i _ ↦ hMR i)

theorem seed_family_phase_all_orders {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {L m₀ : ℝ} (hL : 0 < L) (hm₀ : 0 < m₀) (M₁ : ℕ → ℝ) :
    ∃ M : ℕ → ℝ, ∃ ρₘ > 0, ∃ C₁ : ℕ → ℝ,
      ∀ {K : Set Q} {ρ₀ : ℝ} {C₀ : ℕ → ℝ} {d : Q},
        K.Nonempty → Convex ℝ K → UniqueDiffOn ℝ K → ρ₀ ∈ Ioc 0 ρₘ → (∀ n, C₁ n ≤ C₀ n) →
      ∀ {lam : Q → ℝ} {γ u₁ u₂ : ℝ → Q → ℝ³},
        (∀ k, IsTubeFamily L k M₁ m₀ K lam γ u₁ u₂ ∧
          ∀ f ∈ ({γ,u₁,u₂} : Set (ℝ → Q → ℝ³)),
            IsBoundedFamily k M₁ K (familyDirectionalRate K 1 d f)) →
        ∃ (n : ℤ) (Φ : ℝ → Q → EuclideanSpace ℝ (Fin 2) → ℝ) (β : ℝ → Q → ℝ),
          let e₁ (s : ℝ) (v : Q) := (turnFrame L n (u₁ · v) (u₂ · v)).1 s
          let e₂ (s : ℝ) (v : Q) := (turnFrame L n (u₁ · v) (u₂ · v)).2 s
          IsRelativePhase L ρ₀ K γ e₁ e₂ Φ β ∧
          (∀ k, IsTubeFamily L k M m₀ K lam γ e₁ e₂ ∧
          IsPhaseBounded L ρ₀ k (C₀ k) K lam γ e₁ e₂ Φ β ∧
          ∀ f ∈ ({γ,e₁,e₂} : Set (ℝ → Q → ℝ³)),
            IsBoundedFamily k M K (familyDirectionalRate K 1 d f)) := by
  obtain ⟨ρₘ,hρₘ,M₂,C₁,hPhase⟩ := relative_phase (P := Q) hL hm₀ M₁
  let D := max 1 (M₁ 1 + M₂ 1)
  let M (k : ℕ) := max (M₂ k) (max (M₁ k) (rotationBound k D ℝ³ * orderBound M₁ k))
  have hD : 1 ≤ D := le_max_left _ _
  refine ⟨M,ρₘ,hρₘ,C₁,?_⟩
  intro K ρ₀ C₀ d hKn hKc hu hρ₀ hC lam γ u₁ u₂ hTubes
  obtain ⟨n,Φ,β,hΦ,hΦB⟩ := hPhase hKn hKc hu (hTubes 7).1
  let e₁ (s : ℝ) (v : Q) := (turnFrame L n (u₁ · v) (u₂ · v)).1 s
  let e₂ (s : ℝ) (v : Q) := (turnFrame L n (u₁ · v) (u₂ · v)).2 s
  refine ⟨n,Φ,β,(phase_restrict hΦ (hΦB 0 (hTubes 7).1).2 hρ₀.2 (hC 0)).1,?_⟩
  intro k
  have hTube := (hTubes (k+7)).1
  have hRate := (hTubes k).2
  have h₁ := hRate u₁ (by simp)
  have h₂ := hRate u₂ (by simp)
  have hTurn := (hΦB k hTube).1
  have hn : |turnFrequency L n| ≤ D :=
    (turn_bound_of_families hu hKn (IsTubeFamily.of_le hTube (by omega : 1 ≤ k+7))
      (IsTubeFamily.of_le hTurn (by omega : 1 ≤ k+7))).trans (le_max_right _ _)
  have hM₂ (i : ℕ) : M₂ i ≤ M i := le_max_left _ _
  have hM₁ (i : ℕ) : M₁ i ≤ M i := (le_max_left _ _).trans (le_max_right _ _)
  have hMR (i : ℕ) : rotationBound i D ℝ³ * orderBound M₁ i ≤ M i :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨⟨hTurn.framed,hTurn.periodic,hTurn.chord,
    finite_family_mono hTurn.curve (by omega : k ≤ k+7) (fun i _ ↦ hM₂ i),
    finite_family_mono hTurn.fst (by omega : k ≤ k+7) (fun i _ ↦ hM₂ i),
    finite_family_mono hTurn.snd (by omega : k ≤ k+7) (fun i _ ↦ hM₂ i)⟩,
    (phase_restrict hΦ (hΦB k hTube).2 hρ₀.2 (hC k)).2,?_⟩
  · have hRates := family_turned_rate_bounds hu hD hn hTube.fst.smooth hTube.snd.smooth h₁ h₂
    intro f hf
    rcases (by simpa only [mem_insert_iff,mem_singleton_iff] using hf : f = γ ∨ f = e₁ ∨ f = e₂)
      with rfl | rfl | rfl
    · exact finite_family_mono (hRate f (by simp)) le_rfl (fun i _ ↦ hM₁ i)
    · exact finite_family_mono hRates.1 le_rfl (fun i _ ↦ hMR i)
    · exact finite_family_mono hRates.2 le_rfl (fun i _ ↦ hMR i)

/-- If the data have bounds at every order, the slice uniqueness of the chart
allows the chart witnesses to be fixed before the derivative order. -/
theorem seed_chart_fix_order {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {L R ρ ρ₁ 𝔞 δ c r : ℝ} [Fact (0 < L)] {U : Set C(AddCircle L,StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,State)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {K : Set Q} {B : Q → Background}
    {u : ℝ → Q → State} {m₀ : ℝ} {M : ℕ → ℝ} {d : Q}
    (hr : r ≤ ρ)
    (hu : IsGraphFamily L r K u) (hus : ContDiffOn ℝ ∞ (uncurry u) (Domain K))
    {k₀ : ℕ} {N : ℝ} (hb : IsBackgroundFamily L R 𝔞 δ c k₀ N K B)
    (hCharts : ∀ k, ∃ (g : ℝ → Q → ℝ) (lam : Q → ℝ), IsChartFamily L ρ₁ K B u g lam ∧
      let Γ := chartGeometry L B u g lam
      let γ (s : ℝ) (v : Q) := (Γ s v).1
      let e₁ (s : ℝ) (v : Q) := (Γ s v).2.1.1
      let e₂ (s : ℝ) (v : Q) := (Γ s v).2.1.2
      IsTubeFamily L k M m₀ K lam γ e₁ e₂ ∧
        ∀ f ∈ ({γ,e₁,e₂} : Set (ℝ → Q → ℝ³)),
          IsBoundedFamily k M K (familyDirectionalRate K 1 d f)) :
    ∃ (g : ℝ → Q → ℝ) (lam : Q → ℝ), IsChartFamily L ρ₁ K B u g lam ∧
      let Γ := chartGeometry L B u g lam
      let γ (s : ℝ) (v : Q) := (Γ s v).1
      let e₁ (s : ℝ) (v : Q) := (Γ s v).2.1.1
      let e₂ (s : ℝ) (v : Q) := (Γ s v).2.1.2
      ∀ k, IsTubeFamily L k M m₀ K lam γ e₁ e₂ ∧
        ∀ f ∈ ({γ,e₁,e₂} : Set (ℝ → Q → ℝ³)),
          IsBoundedFamily k M K (familyDirectionalRate K 1 d f) := by
  obtain ⟨g,lam,hChart,_⟩ := hCharts 0
  refine ⟨g,lam,hChart,?_⟩
  intro Γ γ e₁ e₂ k
  obtain ⟨g',lam',hChart',hTube,hRate⟩ := hCharts k
  let Γ' := chartGeometry L B u g' lam'
  let γ' (s : ℝ) (v : Q) := (Γ' s v).1
  let e₁' (s : ℝ) (v : Q) := (Γ' s v).2.1.1
  let e₂' (s : ℝ) (v : Q) := (Γ' s v).2.1.2
  change ∀ f ∈ ({γ',e₁',e₂'} : Set (ℝ → Q → ℝ³)),
    IsBoundedFamily k M K (familyDirectionalRate K 1 d f) at hRate
  have hEq (v : Q) (hv : v ∈ K) : ((g · v),lam v) = ((g' · v),lam' v) :=
    (chart_slice_unique h𝔾 hb hr hu hus hv).unique (hChart v hv) (hChart' v hv)
  have hΓ (s : ℝ) (v : Q) (hv : v ∈ K) : Γ s v = Γ' s v := by
    change chartGeometry L B u g lam s v = chartGeometry L B u g' lam' s v
    unfold chartGeometry
    have hg : (g · v) = (g' · v) := congrArg Prod.fst (hEq v hv)
    have hl : lam v = lam' v := congrArg Prod.snd (hEq v hv)
    rw [hg,hl]
  have he (v : Q) (hv : v ∈ K) : (γ · v) = (γ' · v) ∧ (e₁ · v) = (e₁' · v) ∧ (e₂ · v) = (e₂' · v) :=
    ⟨funext fun s ↦ congrArg Prod.fst (hΓ s v hv),
      funext fun s ↦ congrArg (fun z ↦ z.2.1.1) (hΓ s v hv),
      funext fun s ↦ congrArg (fun z ↦ z.2.1.2) (hΓ s v hv)⟩
  have hBound {f f' : ℝ → Q → ℝ³} (hf : ∀ v ∈ K, (f · v) = (f' · v))
      (h : IsBoundedFamily k M K f') : IsBoundedFamily k M K f :=
    family_congr h (fun x hx ↦ congrFun (hf x.2 hx.2) x.1)
  have hDR {f f' : ℝ → Q → ℝ³} (hf : ∀ v ∈ K, (f · v) = (f' · v))
      (h : IsBoundedFamily k M K (familyDirectionalRate K 1 d f')) :
      IsBoundedFamily k M K (familyDirectionalRate K 1 d f) := by
    refine family_congr h (fun x hx ↦ ?_)
    change 1⁻¹ • fderivWithin ℝ (f x.1) K x.2 d = 1⁻¹ • fderivWithin ℝ (f' x.1) K x.2 d
    have H : EqOn (f x.1) (f' x.1) K := fun p hp ↦ congrFun (hf p hp) x.1
    rw [fderivWithin_congr H (H hx.2)]
  refine ⟨⟨?_,?_,?_,hBound (fun v hv ↦ (he v hv).1) hTube.curve,
    hBound (fun v hv ↦ (he v hv).2.1) hTube.fst,hBound (fun v hv ↦ (he v hv).2.2) hTube.snd⟩,?_⟩
  · intro v hv
    have hl : lam v = lam' v := congrArg Prod.snd (hEq v hv)
    rw [(he v hv).1,(he v hv).2.1,(he v hv).2.2,hl]
    exact hTube.framed v hv
  · intro v hv
    rw [(he v hv).1,(he v hv).2.1,(he v hv).2.2]
    exact hTube.periodic v hv
  · intro v hv s h hh
    simpa only [congrFun (he v hv).1] using hTube.chord v hv s h hh
  · intro f hf
    rcases (by simpa only [mem_insert_iff,mem_singleton_iff] using hf : f = γ ∨ f = e₁ ∨ f = e₂)
      with rfl | rfl | rfl
    · exact hDR (fun v hv ↦ (he v hv).1) (hRate γ' (by simp))
    · exact hDR (fun v hv ↦ (he v hv).2.1) (hRate e₁' (by simp))
    · exact hDR (fun v hv ↦ (he v hv).2.2) (hRate e₂' (by simp))

/-- The unforced chart uses the full sequence of state estimates supplied by the slow solver. -/
theorem seed_unforced_family_chart_uniform {L T R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T)
    {U : Set C(AddCircle L,StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,State)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0:ℝ) 1, ∀ c, |c| ≤ c₀ → IsBackgroundPath L T R 𝔞 δ c b)
    (hc₀ : 0 ≤ c₀) :
    ∃ r > 0, ∃ m₀ > 0, ∀ (Nᵤ : ℕ → ℝ), ∃ M₁ : ℕ → ℝ, (∀ n, 0 ≤ M₁ n) ∧
      ∀ {V : Set P} {δ c : ℝ} {u : ℝ → ℝ × P → State},
      IsOpen V → Convex ℝ V → V.Nonempty → δ ∈ Icc (0:ℝ) 1 → |c| ≤ c₀ →
      IsGraphFamily L r (Icc 0 T ×ˢ V) u → (∀ j, IsBoundedFamily j Nᵤ (Icc 0 T ×ˢ V) u) →
      let B (v : ℝ × P) := b v.1
      ∃ (g : ℝ → ℝ × P → ℝ) (lam : ℝ × P → ℝ), IsChartFamily L ρ₁ (Icc 0 T ×ˢ V) B u g lam ∧
        let Γ := chartGeometry L B u g lam
        let γ (s : ℝ) (v : ℝ × P) := (Γ s v).1
        let e₁ (s : ℝ) (v : ℝ × P) := (Γ s v).2.1.1
        let e₂ (s : ℝ) (v : ℝ × P) := (Γ s v).2.1.2
        ∀ k, IsTubeFamily L k M₁ m₀ (Icc 0 T ×ˢ V) lam γ e₁ e₂ ∧
          ∀ f ∈ ({γ,e₁,e₂} : Set (ℝ → ℝ × P → ℝ³)),
            IsBoundedFamily k M₁ (Icc 0 T ×ˢ V)
              (familyDirectionalRate (Icc 0 T ×ˢ V) 1 (1,0) f) := by
  obtain ⟨r,hr,m₀,hm₀,hChart⟩ := family_chart_orders (P := ℝ × P) (𝔞 := 𝔞) (c₀ := c₀) h𝔾
  refine ⟨min r ρ,lt_min hr h𝔾.pos.1,m₀,hm₀,?_⟩
  intro Nᵤ
  choose D hD hBg using fun i ↦ backgrounds_rescaled hT hc₀ hb (i+2)
  let N (i : ℕ) := D i + orderBound Nᵤ (i+10)
  obtain ⟨M,hM,H⟩ := hChart N
  refine ⟨M,hM,?_⟩
  intro V δ c u hVo hVc hVne hδ hc hu hU B
  let K := Icc 0 T ×ˢ V
  have hV : UniqueDiffOn ℝ V := hVo.uniqueDiffOn
  have hK : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc hT).prod hV
  have hKc : Convex ℝ K := (convex_Icc 0 T).prod hVc
  have hKne : K.Nonempty := (show (Icc 0 T).Nonempty from ⟨0,le_rfl,hT.le⟩).prod hVne
  have hDle (i : ℕ) : D i ≤ N i := le_add_of_nonneg_right (orderBound_nonneg _ _)
  have hUle (i : ℕ) : orderBound Nᵤ (i+10) ≤ N i := le_add_of_nonneg_left (hD i)
  have hb₀ (i : ℕ) : IsBackgroundFamily L R 𝔞 δ c (i+2) (D i) (Icc 0 T) b := by
    simpa only [one_mul] using hBg i hδ hc zero_lt_one le_rfl (one_mul T)
  have hb₁ (i : ℕ) : IsBackgroundFamily L R 𝔞 δ c (i+1) (N i) K B := by
    have H := background_family_adjoin hT hV (hD i) (hb₀ i)
    exact ⟨H.slice,finite_family_mono H.jet (by omega) (fun _ _ ↦ hDle i),
      finite_family_mono H.curve (by omega) (fun _ _ ↦ hDle i)⟩
  have huJ (i : ℕ) : JetBound (i+10) (Domain K) (uncurry u) (N i) :=
    jet_of_family ((hD i).trans (hDle i))
      (finite_family_mono (hU (i+10)) le_rfl (fun _ hj ↦ (le_orderBound Nᵤ hj).trans (hUle i)))
  have time_rate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : ℝ → ℝ × P → E} {k : ℕ} {A : ℝ}
      (hf : JetBound (k+1) (Domain K) (uncurry f) A) :
      IsBoundedFamily k (fun _ ↦ A) K (familyDirectionalRate K 1 (1,0) f) := by
    refine family_congr (family_of_jet (family_time_jet hT hV hf)) (fun x hx ↦ ?_)
    simpa only [familyDirectionalRate,uncurry,inv_one,one_smul] using
      (family_time_deriv_eq hT hV hf.smooth x.1 hx.2.1 hx.2.2).symm
  have hbR (i : ℕ) :
      IsBoundedFamily (i+1) (fun _ ↦ N i) K
        (familyDirectionalRate K 1 (1,0) (fun s v ↦ (backgroundJet (B v) δ c s,(B v).c s))) := by
    have H := background_family_adjoin hT hV (hD i) (hb₀ i)
    have h := (jet_of_family (hD i) H.jet).pair (jet_of_family (hD i) H.curve)
      (uniqueDiffOn_univ.prod hK)
    exact time_rate ((h.mono ((max_le le_rfl le_rfl).trans (hDle i))).congr (by intro x _; rfl))
  apply seed_chart_fix_order h𝔾 (min_le_right _ _) hu (hU 0).smooth (hb₁ 0)
  intro k
  obtain ⟨g,lam,hc,hTube,hγ,h₁,h₂⟩ := H (c := 1) (e := (1,0)) hKc hK hKne hδ hc
    (graph_small_mono hu (min_le_left _ _)) (fun i _ ↦ hb₁ i)
    (fun i _ ↦ family_of_jet ((huJ i).of_le_order (by omega)))
    (fun i _ ↦ hbR i) (fun i _ ↦ time_rate (huJ i))
  refine ⟨g,lam,hc,hTube,?_⟩
  intro f hf
  rcases (by simpa only [mem_insert_iff,mem_singleton_iff] using hf :
    f = (fun s v ↦ (chartGeometry L B u g lam s v).1) ∨
    f = (fun s v ↦ (chartGeometry L B u g lam s v).2.1.1) ∨
    f = (fun s v ↦ (chartGeometry L B u g lam s v).2.1.2))
    with rfl | rfl | rfl
  · exact hγ
  · exact h₁
  · exact h₂

/-- A common chart forcing bound for both the background and the unforced state. -/
theorem seed_family_background_bounds {L T R 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T) (hc₀ : 0 ≤ c₀)
    {b : ℝ → Background} (hb : ∀ δ ∈ Icc (0:ℝ) 1, ∀ c, |c| ≤ c₀ → IsBackgroundPath L T R 𝔞 δ c b)
    (N : ℕ → ℝ) :
    ∃ B : ℕ → ℝ, (∀ i, orderBound N (i+9) ≤ B i) ∧
      ∀ {V : Set P} {δ c : ℝ}, UniqueDiffOn ℝ V → δ ∈ Icc (0:ℝ) 1 → |c| ≤ c₀ →
        ∀ i, IsBackgroundFamily L R 𝔞 δ c (i+1) (B i) (Icc 0 T ×ˢ V) (fun v ↦ b v.1) := by
  choose D hD hBg using fun i ↦ seed_background_bounds hT hc₀ hb (i+1) (i+1)
  let B (i : ℕ) := D i + orderBound N (i+9)
  refine ⟨B,fun i ↦ le_add_of_nonneg_left (zero_le_one.trans (hD i)),?_⟩
  intro V δ c hV hδ hc i
  have H := background_family_adjoin hT hV (zero_le_one.trans (hD i)) (hBg i hδ hc).1
  exact ⟨H.slice,finite_family_mono H.jet le_rfl (fun _ _ ↦ le_add_of_nonneg_right (orderBound_nonneg _ _)),
    finite_family_mono H.curve le_rfl (fun _ _ ↦ le_add_of_nonneg_right (orderBound_nonneg _ _))⟩

/-- A unit-speed time direction is the physical time velocity of the seed. -/
theorem seed_time_velocity {T : ℝ} {V : Set P} {k : ℕ} {M : ℕ → ℝ}
    {f : ℝ → ℝ × P → ℝ³}
    (h : IsBoundedFamily k M (Icc 0 T ×ˢ V) (familyDirectionalRate (Icc 0 T ×ˢ V) 1 (1,0) f)) :
    IsBoundedFamily k M (Icc 0 T ×ˢ V) (SeedCurve.timeVelocity T V f) := by
  refine family_congr h (fun x _ ↦ ?_)
  change fderivWithin ℝ (f x.1) (Icc 0 T ×ˢ V) x.2 (1,0) =
    (1:ℝ)⁻¹ • fderivWithin ℝ (f x.1) (Icc 0 T ×ˢ V) x.2 (1,0)
  rw [inv_one,one_smul]

/-- Read the tangential coordinate and speed on an endpoint of the interpolation. -/
theorem seed_chart_at_endpoint {L ρ₁ T A σ : ℝ} {V : Set P} {b : ℝ → Background}
    {u h z : ℝ → ℝ × P → State} {g : ℝ → ℝ × (P × ℝ) → ℝ} {lam : ℝ × (P × ℝ) → ℝ}
    (hσ : σ ∈ Icc 0 A)
    (hChart : IsChartFamily L ρ₁ (familyParams V T A) (fun v ↦ b v.1)
      (familyInterpolate A u h) g lam)
    (hz : ∀ s v, familyInterpolate A u h s (TubeComparison.endpointParam σ v) = z s v) :
    IsChartFamily L ρ₁ (Icc 0 T ×ˢ V) (fun v ↦ b v.1) z
      (fun s v ↦ g s (TubeComparison.endpointParam σ v)) (lam ∘ TubeComparison.endpointParam σ) := by
  intro v hv
  have ht : (TubeComparison.endpointParam σ v).1 = v.1 := rfl
  simpa only [hz,ht,Function.comp_apply] using hChart (TubeComparison.endpointParam σ v) ⟨hv.1,hv.2,hσ⟩

theorem seed_interpolating_family_chart {L T R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T)
    {U : Set C(AddCircle L,StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,State)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0:ℝ) 1, ∀ c, |c| ≤ c₀ → IsBackgroundPath L T R 𝔞 δ c b)
    (hc₀ : 0 ≤ c₀) (Nᵤ : ℕ → ℝ) (hNᵤ : ∀ i, 0 ≤ Nᵤ i) :
    ∃ r > 0, ∃ m₀ > 0, ∃ M₁ : ℕ → ℝ, (∀ n, 0 ≤ M₁ n) ∧
      ∀ {V : Set P} {δ c A : ℝ} {k : ℕ} {u h : ℝ → ℝ × P → State},
        IsOpen V → Convex ℝ V → V.Nonempty → δ ∈ Icc (0:ℝ) 1 → |c| ≤ c₀ →
        0 < A → A ≤ 1 → IsGraphFamily L r (Icc 0 T ×ˢ V) u → IsGraphFamily L r (Icc 0 T ×ˢ V) (u+h) →
        (∀ j ≤ k, JetBound (j+10) (Domain (Icc 0 T ×ˢ V)) (uncurry u) (Nᵤ j)) →
        JetBound (k+10) (Domain (Icc 0 T ×ˢ V)) (uncurry h) A →
        let B (v : ℝ × (P × ℝ)) := b v.1
        let z := familyInterpolate A u h
        ∃ (g : ℝ → ℝ × (P × ℝ) → ℝ) (lam : ℝ × (P × ℝ) → ℝ),
          IsChartFamily L ρ₁ (familyParams V T A) B z g lam ∧
          let Γ := chartGeometry L B z g lam
          let γ : ℝ → ℝ × (P × ℝ) → ℝ³ := fun s v ↦ (Γ s v).1
          let e₁ : ℝ → ℝ × (P × ℝ) → ℝ³ := fun s v ↦ (Γ s v).2.1.1
          let e₂ : ℝ → ℝ × (P × ℝ) → ℝ³ := fun s v ↦ (Γ s v).2.1.2
          IsTubeFamily L k M₁ m₀ (familyParams V T A) lam γ e₁ e₂ ∧
            IsBoundedFamily k M₁ (familyParams V T A) (familyTimeRate V T A 1 γ) ∧
            IsBoundedFamily k M₁ (familyParams V T A) (familyTimeRate V T A 1 e₁) ∧
            IsBoundedFamily k M₁ (familyParams V T A) (familyTimeRate V T A 1 e₂) := by
  obtain ⟨r,hr,m₀,hm₀,hChart⟩ := seed_interpolating_family_chart_uniform (P := P) hT h𝔾 hb hc₀
  obtain ⟨M,hM,h⟩ := hChart Nᵤ hNᵤ
  exact ⟨r,hr,m₀,hm₀,M,hM,h⟩

/-- The unforced chart uses the full sequence of state estimates supplied by the slow solver. -/
theorem seed_unforced_family_chart {L T R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T)
    {U : Set C(AddCircle L,StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,State)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0:ℝ) 1, ∀ c, |c| ≤ c₀ → IsBackgroundPath L T R 𝔞 δ c b)
    (hc₀ : 0 ≤ c₀) (Nᵤ : ℕ → ℝ) :
    ∃ r > 0, ∃ m₀ > 0, ∃ M₁ : ℕ → ℝ, (∀ n, 0 ≤ M₁ n) ∧
      ∀ {V : Set P} {δ c : ℝ} {u : ℝ → ℝ × P → State},
      IsOpen V → Convex ℝ V → V.Nonempty → δ ∈ Icc (0:ℝ) 1 → |c| ≤ c₀ →
      IsGraphFamily L r (Icc 0 T ×ˢ V) u → (∀ j, IsBoundedFamily j Nᵤ (Icc 0 T ×ˢ V) u) →
      let B (v : ℝ × P) := b v.1
      ∃ (g : ℝ → ℝ × P → ℝ) (lam : ℝ × P → ℝ), IsChartFamily L ρ₁ (Icc 0 T ×ˢ V) B u g lam ∧
        let Γ := chartGeometry L B u g lam
        let γ (s : ℝ) (v : ℝ × P) := (Γ s v).1
        let e₁ (s : ℝ) (v : ℝ × P) := (Γ s v).2.1.1
        let e₂ (s : ℝ) (v : ℝ × P) := (Γ s v).2.1.2
        ∀ k, IsTubeFamily L k M₁ m₀ (Icc 0 T ×ˢ V) lam γ e₁ e₂ ∧
          ∀ f ∈ ({γ,e₁,e₂} : Set (ℝ → ℝ × P → ℝ³)),
            IsBoundedFamily k M₁ (Icc 0 T ×ˢ V)
              (familyDirectionalRate (Icc 0 T ×ˢ V) 1 (1,0) f) := by
  obtain ⟨r,hr,m₀,hm₀,hChart⟩ := seed_unforced_family_chart_uniform (P := P) hT h𝔾 hb hc₀
  obtain ⟨M,hM,h⟩ := hChart Nᵤ
  exact ⟨r,hr,m₀,hm₀,M,hM,h⟩

end GPFilament.SeedCurve

end
