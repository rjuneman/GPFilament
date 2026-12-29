/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.SeedCurveFamilyPullback
public import GPFilament.Approximation.SeedCurveFamilyGeometry
public import GPFilament.Approximation.SeedCurveFamilyInitial
public import GPFilament.Approximation.SeedCurveFamilyCompare
public import GPFilament.Approximation.SeedCurveFamilyFinish
import GPFilament.Approximation.SeedCurveScales
import GPFilament.Approximation.CurveStepFamilyTransport
import GPFilament.Approximation.TubeStepFamilyEndpoints
import GPFilament.Approximation.TubeStepPhase
import GPFilament.Approximation.ChartForcingInputs
import GPFilament.Approximation.DefectIncrementBounds
import GPFilament.Approximation.InnerResidualUpdate
import GPFilament.Inner.RelativePhaseTurn
import GPFilament.Approximation.InitialGraphFamilyScale

/-! # The prepared curves and slow tube fields for a family of initial graphs -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped Matrix ContDiff Topology InnerProductSpace

namespace GPFilament
open SeedCurve CurveStep ModulationTime PhaseKernel ProfileUpdate WaveResidual
open TubeStep TubeComparison InnerField SymbolCalculus RelativePhase MotionTaylor ChartForcing TubeOperator
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation:74 v:74 " ×ₑ " v':75 => WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp v')
set_option maxHeartbeats 6000000 in
/-- A11: `seed_curve_family` for a family of initial graphs in a neighbourhood of fixed size. The graphs are `g' s (paramScale • p)`; with `σ * paramScale ≤ ε` a derivative in `p` has the size `ε`, while the
graphs themselves are only small with `k_g` derivatives. -/
theorem seed_curve_family_scaled {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀) {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T₀ R 𝔞 δ 𝔠 b) (hflow : ∀ t ∈ Icc 0 T₀, ∀ s, (b t).c' s = deriv (b t).c s ×ₑ deriv (deriv (b t).c) s)
    (hc₀ : ∀ r ≥ 1, |coreConstant w r| ≤ c₀) :
    ∃ r₁ > 0, ∀ r₀ ∈ Ioc 0 r₁, ∃ (k_g : ℕ) (a_g : ℝ), 0 < a_g ∧
      ∀ Mg : ℕ → ℝ, ∃ N : ℕ → ℝ, ∃ m₀ > 0, ∃ M : ℕ → ℝ, ∃ ρₘ > 0, ∀ ρ₀ ∈ Ioc 0 ρₘ, ∃ C₁ : ℕ → ℝ, ∀ C₀ : ℕ → ℝ, (∀ n, C₁ n ≤ C₀ n) →
      ∃ d > 0, ∀ δ ∈ Ioc 0 d, ∀ ϱ ∈ Ioc 0 (4 / 5 * δ), ∀ (J m : ℕ), 2 ≤ J → ∃ (k : ℕ) (C : ℝ), ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
        ∀ {V' : Set P} {g' : ℝ → P → ℝ² × ℝ} {σ paramScale : ℝ},
          IsOpen V' → Convex ℝ V' → V'.Nonempty → σ ∈ Ioc 0 1 → paramScale ∈ Ioc 0 1 → σ * paramScale ≤ ε →
          IsSmallInitialGraph L k_g a_g σ Mg V' g' →
          let V : Set P := {p | paramScale • p ∈ V'}
          let g : ℝ → P → ℝ² × ℝ := fun s p ↦ g' s (paramScale • p)
          ∃ (u u₀ r : ℝ → ℝ × P → ℝ² × ℝ) (gᵤ g₀ : ℝ → ℝ × P → ℝ) (lamᵤ lam₀ : ℝ × P → ℝ) (n : ℤ) (Φ : ℝ → ℝ × P → ℝ² → ℝ) (βₐ : ℝ → ℝ × P → ℝ) (Θ : ℝ × (ℝ × P) → ℝ² → ℂ),
            let S : SettingFamily P := ⟨ε, T₀ / (ε * |Real.log ε| / √2), ϱ, δ, u, r, gᵤ, lamᵤ, n⟩
            let G : ℝ := C * |Real.log ε| ^ k
            let K : Set (ℝ × P) := Icc 0 T₀ ×ˢ V
            let 𝒢 := turnedGeometry L n (fun v : ℝ × P ↦ b v.1) u gᵤ lamᵤ
            let γ : ℝ → ℝ × P → ℝ³ := fun s v ↦ (𝒢 s v).1
            let e₁ : ℝ → ℝ × P → ℝ³ := fun s v ↦ (𝒢 s v).2.1
            let e₂ : ℝ → ℝ × P → ℝ³ := fun s v ↦ (𝒢 s v).2.2
            let Y : ℝ × (ℝ × P) → ℝ² → ℝ³ := fun v y ↦ tubePoint (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 (ε • y)
            let κ : ℝ × (ℝ × P) → ℝ² → ℂ := innerExponent w ε S.R Φ βₐ
            let Ξ : ℝ × (ℝ × P) → ℝ² → ℂ := fun v y ↦ cutProfile S.R (innerCorrection hw L ε (δ / ε) lamᵤ γ e₁ e₂) v y + Θ v y
            IsSettingFamily V L T₀ r₀ ρ₁ N b m G S ∧ HasSlowVariation V T₀ m (ε * G) u ∧ (∀ p ∈ V, ∀ s, u₀ s (0, p) = g s p ∧ u s (0, p) = g s p) ∧
            (∀ p ∈ V, ∀ s, ∀ t ∈ Icc 0 T₀, chartDefect L 1 |Real.log ε|⁻¹ (coreConstant w (δ / ε)) T₀ 𝔾 b (fun s t ↦ u s (t, p)) (fun s t ↦ gᵤ s (t, p)) (fun t ↦ lamᵤ (t, p)) 0 s t = r s (t, p) ∧
              chartDefect L 1 |Real.log ε|⁻¹ (coreConstant w (δ / ε)) T₀ 𝔾 b (fun s t ↦ u₀ s (t, p)) (fun s t ↦ g₀ s (t, p)) (fun t ↦ lam₀ (t, p)) 0 s t = 0) ∧
            IsGraphFamily L r₀ K u₀ ∧ IsChartFamily L ρ₁ K (fun v ↦ b v.1) u₀ g₀ lam₀ ∧ (∀ j, IsBoundedFamily j N K u₀ ∧ HasSlowVariation V T₀ j (ε * N j) u₀) ∧ IsBoundedFamily m (fun _ ↦ G * ε) K (u - u₀) ∧
            IsTubeFamily L m M m₀ K lamᵤ γ e₁ e₂ ∧ IsRelativePhase L ρ₀ K γ e₁ e₂ Φ βₐ ∧ (∀ k ≤ m, IsPhaseBounded L ρ₀ k (C₀ k) K lamᵤ γ e₁ e₂ Φ βₐ) ∧
            (∀ v, Θ v 0 = 0) ∧ (∀ s v y, Θ (s + L, v) y = Θ (s, v) y) ∧ (∀ v y, 15 / 32 * S.R ≤ ‖y‖ → Θ v y = 0) ∧ IsFieldSymbol w m (ε ^ 2 * G) 0 0 (univ ×ˢ K) S.R Θ ∧ IsSmallBackground w m G ε K S.R κ Ξ ∧
            ∀ W : P → ℝ³ → ℝ → ℂ, ContDiffOn ℝ ∞ (fun z : P × ℝ³ × ℝ ↦ W z.1 z.2.1 z.2.2) (V ×ˢ univ ×ˢ Icc 0 T₀) →
              (∀ v ∈ (univ : Set ℝ) ×ˢ K, ∀ y ∈ Metric.ball 0 S.R, W v.2.2 (Y v y) v.2.1 = Complex.exp (κ v y) * innerFactor w (Ξ v) y) →
              IsFieldSymbol w m (G * ε ^ (J + 1)) (J - 3) (J - 1) (univ ×ˢ K) S.R (fun v y ↦ gpResidual ε T₀ (W v.2.2) (Y v y) v.2.1 / Complex.exp (κ v y + logPart w (Ξ v) y)) := by
  classical
  have hL : 0 < L := Fact.out
  have hc : 0 ≤ c₀ := (abs_nonneg _).trans (hc₀ 1 le_rfl)
  have hR : 0 < R := by
    have H := (hb 0 ⟨le_rfl,zero_le_one⟩ 0 (by simpa using hc)).slice 0 ⟨le_rfl,hT₀.le⟩
    exact zero_lt_one.trans (Coordinate.background_bound_one H.1 H.2)
  obtain ⟨dS,hdS,aS,haS,l,hSolve⟩ := seed_solve_chart_family_scaled (P := P) hT₀ h𝔾 hb hflow
  obtain ⟨rI,hrI,m₁,hm₁,hInterp⟩ := seed_interpolating_family_chart_uniform (P := P) hT₀ h𝔾 hb hc
  obtain ⟨rO,hrO,m₂,hm₂,hOldChart⟩ := seed_unforced_family_chart_uniform (P := P) hT₀ h𝔾 hb hc
  let m₀ := min m₁ m₂
  have hm₀ : 0 < m₀ := lt_min hm₁ hm₂
  obtain ⟨rZ,hrZ,hZero⟩ := seed_unforced_family_defect (Q := P) h𝔾 hR
  obtain ⟨rF,hrF,hForcing⟩ := seed_family_moment_forcing (P := P) (𝔞 := 𝔞) (m₀ := m₀) hw hR h𝔾
  obtain ⟨rV,hrV,_,hVelocity⟩ := slow_chart_velocity_from h𝔾
  obtain ⟨rD,hrD,_,hDelta⟩ := slow_normal_family_increment (Q := ℝ × P) (𝔞 := 𝔞) (c₀ := c₀) h𝔾
  have hrρ := h𝔾.pos.1
  let r₁ := min rO (min rI (min rZ (min rF (min rV (min rD ρ)))))
  have hr₁ : 0 < r₁ := by dsimp [r₁]; positivity
  refine ⟨r₁,hr₁,?_⟩
  intro r₀ hr₀
  obtain ⟨k_g,a_g,ha_g,hSolve⟩ := hSolve r₀ hr₀.1
  refine ⟨k_g,a_g,ha_g,?_⟩
  intro Mg
  obtain ⟨Ds,N,hN,hSolve⟩ := hSolve Mg
  let Nu (i : ℕ) := orderBound N (i+10)
  obtain ⟨M₁,_,hInterp⟩ := hInterp Nu (fun _ ↦ orderBound_nonneg _ _)
  obtain ⟨M₂,_,hOldChart⟩ := hOldChart N
  obtain ⟨Mnew,ρnew,hρnew,Cnew,hNewPhase⟩ := seed_family_phase_bounds (Q := ℝ × (P × ℝ)) hL hm₁ M₁
  obtain ⟨Mold,ρold,hρold,Cold,hOldPhase⟩ := seed_family_phase_all_orders (Q := ℝ × P) hL hm₂ M₂
  let M (i : ℕ) := max (Mnew i) (Mold i)
  let ρₘ := min ρnew ρold
  let C₁ (i : ℕ) := max (Cnew i) (Cold i)
  have hrSmall : r₀ ≤ rO ∧ r₀ ≤ rI ∧ r₀ ≤ rZ ∧ r₀ ≤ rF ∧ r₀ ≤ rV ∧ r₀ ≤ rD ∧ r₀ ≤ ρ := by
    simpa only [r₁,le_min_iff] using hr₀.2
  obtain ⟨hrO',hrI',hrZ',hrF',hrV',hrD',hrρ'⟩ := hrSmall
  refine ⟨N,m₀,hm₀,M,ρₘ,lt_min hρnew hρold,?_⟩
  intro ρ₀ hρ
  have hρ' : ρ₀ ≤ ρnew ∧ ρ₀ ≤ ρold := by simpa only [ρₘ,le_min_iff] using hρ.2
  refine ⟨C₁,?_⟩
  intro C₀ hC₀
  obtain ⟨d₀,hd₀,hd₀R,hInner₀⟩ := slow_inner_data (P := P) hw hL hm₀ hρ.1 M C₀
  obtain ⟨d₁,hd₁,_,hInner₁⟩ := slow_inner_data (P := P × ℝ) hw hL hm₀ hρ.1 M C₀
  obtain ⟨dE,hdE,Co,po,hCo,hOldE⟩ := seed_unforced_family_inner (P := P) hw hL hm₀ hρ.1 M C₀
  let d := min 1 (min ρ₀ (min d₀ (min d₁ dE)))
  have hd : 0 < d := lt_min zero_lt_one (lt_min hρ.1 (lt_min hd₀ (lt_min hd₁ hdE)))
  refine ⟨d,hd,?_⟩
  intro δ hδ ϱ hϱ J m hJ
  have hδAll : δ ≤ 1 ∧ δ ≤ ρ₀ ∧ δ ≤ d₀ ∧ δ ≤ d₁ ∧ δ ≤ dE := by
    simpa only [d,le_min_iff] using hδ.2
  obtain ⟨hδ₁,hδρ,hδ₀,hδ₁',hδE⟩ := hδAll
  obtain ⟨Lₛ,hLₛ,hScales⟩ := base_scales hT₀ hδ.1 hδ₁ hϱ.1 hϱ.2
  obtain ⟨m',pB,qB,CB,DB,hm',hCB,hDB,hBatch⟩ := seed_batch (P := ℝ × P) hw hJ m
  let j := m'+3
  obtain ⟨k₁,p₁,C₁',hk₁,hC₁',hIn₁⟩ := hInner₁ (j+1)
  obtain ⟨k₂,p₂,C₂',hk₂,hC₂',hIn₂⟩ := hInner₀ j
  let k := max k₁ k₂
  let s := max 60 (k+17)
  let f := max 520 (max (m'+9) (∑ i ∈ Finset.range (s+1), l i))
  have hlF {i : ℕ} (hi : i ≤ s) : l i ≤ f :=
    (Finset.single_le_sum (f := l) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨Nbg,hNbg,hBackground⟩ := seed_family_background_bounds (P := P) hT₀ hc hb N
  obtain ⟨Bf,Do,hBf,hDo,hMomentForce⟩ := hForcing M Nbg Co po (fun i ↦ (hCo i).le)
  let E₀ := Co f * Lₛ^po f
  let E₁ := C₁' * Lₛ^p₁
  let E₂ := C₂' * Lₛ^p₂
  let BF₀ := Bf f * Lₛ^po f
  let Bη := (1+orderBound Ds s)*BF₀
  let Dturn := max 1 (M₁ 1 + Mnew 1)
  obtain ⟨CD,hCD,hDelta'⟩ := hDelta m' (Nbg m') Dturn (le_max_left _ _)
  let BD := CD*BF₀*Bη
  obtain ⟨CM,hCM,hMoment⟩ := prepare_family_log_source (P := P) hw m'
  obtain ⟨CI,hCI⟩ := family_slow_increment (P := P) hw m'
  let q := max 1 (max p₂ (max (p₁+po f) (2*po f+1)))
  let Bₛ := 1+Lₛ+E₂+CM*(E₂+Do*E₀+BD)+CM*(|CI| * Bη*E₁+BD)+CM*E₂
  let p := max 1 (max q (max (po f) (q*qB)))
  let C := 1+Lₛ+Bη+BF₀+DB*Bₛ^qB+Bₛ+N m
  obtain ⟨ε₀,hε₀,hε₀'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hScales.and (seed_budgets (C_old := 0) (C_graph := 0) (C_new := 0)
      (Bη := Bη) (BF₀ := BF₀) (CB := CB) (Bₛ := Bₛ) (C := C) (p₀ := po f)
      (pB := pB) (q := q) (p := p) (lt_min (lt_min hdS zero_lt_one) ha_g)
      hr₀.1 (lt_min haS ha_g)))
  refine ⟨p,C,ε₀,hε₀,?_⟩
  intro ε hε V' g' σ paramScale hV'o hV'c hV'ne hσ hParam hσε hg V g
  have hVo : IsOpen V := isOpen_parameter_dilation hV'o paramScale
  have hVc : Convex ℝ V := convex_parameter_dilation hV'c paramScale
  have hVne : V.Nonempty := nonempty_parameter_dilation hV'ne hParam.1.ne'
  have ⟨hs₀,hl,hδSolve,_,_,hFsmall,hGate,hGsmall,hHsmall⟩ := hε₀' hε
  let ℓ := |Real.log ε|
  let Rₜ := 5 * ϱ / (4 * ε)
  let R₁ := δ/ε
  let c := coreConstant w R₁
  let G₀ := Lₛ*ℓ
  let G := C*ℓ^p
  let F := BF₀*ℓ^po f*ε
  let η := Bη*ℓ^po f*ε
  let H := Bₛ*ℓ^q
  let K := Icc 0 T₀ ×ˢ V
  have hV := hVo.uniqueDiffOn (𝕜 := ℝ)
  have hKu : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc hT₀).prod hV
  have hKc : Convex ℝ K := (convex_Icc 0 T₀).prod hVc
  have hKn : K.Nonempty := (show (Icc 0 T₀).Nonempty from ⟨0,le_rfl,hT₀.le⟩).prod hVne
  obtain ⟨hεp,hε₁,ha,ht,htc,_,hϱδ,hRR₁,hRₜ,hR₁,hℓ,hG₀,hGlog,hεT,hlogT,hlogR,hϱG,
    hGε,hεR,hGR⟩ := hs₀
  change 20 ≤ Rₜ at hRₜ
  have hεone : ε < 1 := hε₁.trans_lt (by norm_num)
  have hCore := hc₀ _ hR₁
  have hℓI : ℓ⁻¹ ∈ Icc (0:ℝ) 1 := ⟨hℓ.1.le,hℓ.2⟩
  have hRadius : ε*R₁ = δ := by dsimp [R₁]; field_simp [hεp.ne']
  have hs : IsStageScale G₀ ε Rₜ K := ⟨hKc,hKu,hG₀,hεp,hGε,hRₜ,hεR,hGR,hlogR⟩
  obtain ⟨u₀,hu₀,hu₀All,hu₀Small,hForceSolve⟩ :=
    hSolve hV'o hV'c (inv_pos.mpr (zero_lt_one.trans_le hl)) (hδSolve.trans (min_le_left _ _))
      (hδSolve.trans (min_le_right _ _)) hCore hεp hσ hParam hσε hg
  have hBack := hBackground hV hℓI hCore
  have hF₀ : 0 ≤ F := by dsimp [F,BF₀]; positivity [hBf f]
  have hFsmall' : F ≤ min (min aS a_g) 1 := hFsmall.1
  have hu₀lo := familyBound_mono hu₀Small (by omega : 3 ≤ 60) le_rfl
  have hu₀Graph := seed_graph_from_family hT₀ hV hr₀.1 (fun p hp ↦ (hu₀ p hp).shape) hu₀lo
  obtain ⟨g₀,lam₀,hChart₀,hUnturned⟩ :=
    hOldChart hVo hVc hVne hℓI hCore (graph_small_mono hu₀Graph hrO') (fun i ↦ (hu₀All i).1)
  obtain ⟨n₀,Φ₀,β₀,hPhase₀,hOldTub⟩ := hOldPhase hKn hKc hKu ⟨hρ.1,hρ'.2⟩
    (fun i ↦ (le_max_right _ _).trans (hC₀ i)) hUnturned
  let Γ₀ := turnedGeometry L n₀ (fun v : ℝ × P ↦ b v.1) u₀ g₀ lam₀
  let γ₀ (s : ℝ) (v : ℝ × P) := (Γ₀ s v).1
  let e₁₀ (s : ℝ) (v : ℝ × P) := (Γ₀ s v).2.1
  let e₂₀ (s : ℝ) (v : ℝ × P) := (Γ₀ s v).2.2
  have hOldTube (i : ℕ) : IsTubeFamily L i M m₀ K lam₀ γ₀ e₁₀ e₂₀ := by
    have h := (hOldTub i).1
    exact ⟨h.framed,h.periodic,fun v hv s t ht ↦
      (mul_le_mul_of_nonneg_right (min_le_right m₁ m₂) (abs_nonneg _)).trans (h.chord v hv s t ht),
      finite_family_mono h.curve le_rfl (fun _ _ ↦ le_max_right _ _),
      finite_family_mono h.fst le_rfl (fun _ _ ↦ le_max_right _ _),
      finite_family_mono h.snd le_rfl (fun _ _ ↦ le_max_right _ _)⟩
  have hOldRate (i : ℕ) (f : ℝ → ℝ × P → ℝ³) (hf : f ∈ ({γ₀,e₁₀,e₂₀} : Set _)) :=
    seed_time_velocity (finite_family_mono (N := M) ((hOldTub i).2.2 f hf) le_rfl (fun _ _ ↦ le_max_right _ _))
  have hεhalf : ε ≤ 1/2 := hε₁.trans (by norm_num)
  have hbε := hb ℓ⁻¹ hℓI c hCore
  have hz₀ := hZero (n := n₀) hT₀ hεp hεone hV hbε hu₀
    (graph_small_mono hu₀Graph hrZ') hChart₀ (hOldTube 0).curve.smooth
  obtain ⟨hOp₀,hEs,hEp,hEsym⟩ :=
    hOldE (G := G₀) (R := Rₜ) hT₀ hVc hV hεhalf hGlog hRR₁ (by rw [hRadius]; exact hδE) hs
      (fun i ↦ ⟨hOldTube i,(hOldTub i).2.1,hOldRate i⟩) hPhase₀ hz₀
  let op₀ := coefficients ε 1 (sample 1 K γ₀ e₁₀ e₂₀)
  let κ₀ := innerExponent w ε Rₜ Φ₀ β₀
  let Ξ₀ := cutProfile Rₜ (innerCorrection hw L ε R₁ lam₀ γ₀ e₁₀ e₂₀)
  let E := stageResidual w op₀ K κ₀ Ξ₀
  have hu₀Bg (i : ℕ) : IsBoundedFamily (i+9) (fun _ ↦ Nbg i) K u₀ :=
    finite_family_mono (hu₀All (i+9)).1 le_rfl (fun j hj ↦
      (le_orderBound N hj).trans (hNbg i))
  obtain ⟨hrPer,hForceBounds,hNormal,θ₀,hθ₀⟩ :=
    hMomentForce (E := E) (Rₜ := Rₜ) hKn hKc hKu hl hs hBack (graph_small_mono hu₀Graph hrF') hu₀Bg hChart₀
      hOldTube hEs hEp hEsym
  let drift₀ (v : ℝ × (ℝ × P)) := cancelDrift w ε Rₜ (E v)
  let Y (s : ℝ) (v : ℝ × P) := (-ℓ⁻¹) • frameField (e₁₀ · v) (e₂₀ · v) (fun s ↦ drift₀ (s,v)) s
  let r (s : ℝ) (v : ℝ × P) := chartForcing L (lam₀ v) (b v.1) (γ₀ · v) (Y · v) s
  have hrBound : IsBoundedFamily f (fun _ ↦ F) K r := by
    simpa only [F,G₀,BF₀,mul_pow,mul_assoc] using (hForceBounds f).2
  have hFa : F ≤ a_g := hFsmall'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hF₁' : F ≤ 1 := hFsmall'.trans (min_le_right _ _)
  obtain ⟨u,hu,hULow,hU⟩ := hForceSolve (F := r) (fun q hq t ht ↦ hrPer (t,q) ⟨ht,hq⟩)
    (fun j ↦ ⟨_,(hForceBounds j).2⟩)
    (fun q hq ↦ (slabFamily_point hT₀ hV hF₀ (familyBound_mono hrBound (le_max_left _ _) le_rfl) hq).mono
      (hFsmall'.trans ((min_le_left _ _).trans (min_le_left _ _))))
  have hU' (i : ℕ) (hi : i ≤ s) := hU i F hF₀ hF₁'
    (familyBound_mono hrBound (hlF hi) le_rfl)
  have huLo := hULow F hF₀ hFa (familyBound_mono hrBound (hlF (le_max_left _ _)) le_rfl)
  have huGraph := seed_graph_from_family hT₀ hV hr₀.1 (fun p hp ↦ (hu p hp).shape)
    (familyBound_mono huLo (by omega) le_rfl)
  have hηB : IsBoundedFamily s (fun _ ↦ η) K (u-u₀) := by
    refine familyBound_mono (hU' s le_rfl).2 le_rfl ?_
    have h : Ds s ≤ 1+orderBound Ds s := (le_orderBound Ds (show s ≤ s from le_rfl)).trans (by linarith)
    exact (mul_le_mul_of_nonneg_right h hF₀).trans_eq (by dsimp only [η,Bη,F]; ring)
  have hηp : 0 < η := by dsimp [η,Bη,BF₀]; positivity [orderBound_nonneg Ds s,hBf f]
  have huEq : u₀+(u-u₀) = u := by abel
  have hUoldJ (i : ℕ) :
      JetBound (i+10) (Domain K) (uncurry u₀) (Nu i) :=
    jet_of_family (orderBound_nonneg _ _)
      (finite_family_mono (hu₀All _).1 le_rfl (fun _ hi ↦ le_orderBound N hi))
  obtain ⟨gg,ll,hChart,hTube,hrγ,hr₁,hr₂⟩ :=
    hInterp (k := k+7) hVo hVc hVne hℓI hCore hηp hFsmall.2
      (graph_small_mono hu₀Graph hrI') (huEq.symm ▸ graph_small_mono huGraph hrI')
      (fun i _ ↦ hUoldJ i) (jet_of_family hηp.le (familyBound_mono hηB (by omega) le_rfl))
  let Kη := familyParams V T₀ η
  have hKηc : Convex ℝ Kη := (convex_Icc 0 T₀).prod (hVc.prod (convex_Icc 0 η))
  have hKηu : UniqueDiffOn ℝ Kη := (uniqueDiffOn_Icc hT₀).prod (hV.prod (uniqueDiffOn_Icc hηp))
  have hKηne : Kη.Nonempty := by
    obtain ⟨q,hq⟩ := hVne
    exact ⟨(0,q,0),⟨le_rfl,hT₀.le⟩,hq,⟨le_rfl,hηp.le⟩⟩
  let Z := chartGeometry L (fun v : ℝ × (P × ℝ) ↦ b v.1) (familyInterpolate η u₀ (u-u₀)) gg ll
  let γ (s : ℝ) (v : ℝ × (P × ℝ)) := (Z s v).1
  let v₁ (s : ℝ) (v : ℝ × (P × ℝ)) := (Z s v).2.1.1
  let v₂ (s : ℝ) (v : ℝ × (P × ℝ)) := (Z s v).2.1.2
  obtain ⟨n,Φ,β,hTube',hPhase,hPhaseB,hRates⟩ := hNewPhase hKηne hKηc hKηu ⟨hρ.1,hρ'.1⟩
    (fun i ↦ (le_max_left _ _).trans (hC₀ i)) hTube
    (boundedFamily_order hrγ (by omega)) (boundedFamily_order hr₁ (by omega))
    (boundedFamily_order hr₂ (by omega))
  let e₁ (s : ℝ) (v : ℝ × (P × ℝ)) := (turnFrame L n (v₁ · v) (v₂ · v)).1 s
  let e₂ (s : ℝ) (v : ℝ × (P × ℝ)) := (turnFrame L n (v₁ · v) (v₂ · v)).2 s
  have hn : |turnFrequency L n| ≤ Dturn :=
    (turn_bound_of_families hKηu hKηne (IsTubeFamily.of_le hTube (by omega))
      (IsTubeFamily.of_le hTube' (by omega))).trans (le_max_right _ _)
  have hTubeη : IsTubeFamily L k M m₀ Kη ll γ e₁ e₂ :=
    ⟨hTube'.framed,hTube'.periodic,fun v hv s h hh ↦
      (mul_le_mul_of_nonneg_right (min_le_left m₁ m₂) (abs_nonneg _)).trans (hTube'.chord v hv s h hh),
      finite_family_mono hTube'.curve le_rfl (fun _ _ ↦ le_max_left _ _),
      finite_family_mono hTube'.fst le_rfl (fun _ _ ↦ le_max_left _ _),
      finite_family_mono hTube'.snd le_rfl (fun _ _ ↦ le_max_left _ _)⟩
  have hRatesη (f : ℝ → ℝ × (P × ℝ) → ℝ³) (hf : f ∈ ({γ,e₁,e₂} : Set _)) :
    IsBoundedFamily k M Kη (familyTimeRate V T₀ η 1 f) :=
    finite_family_mono (hRates f hf) le_rfl (fun _ _ ↦ le_max_left _ _)
  let A (σ : ℝ) := endpointParam (P := P) σ
  have ha₁ : η ∈ Icc 0 η := ⟨hηp.le,le_rfl⟩
  have ha₀ : (0:ℝ) ∈ Icc 0 η := ⟨le_rfl,hηp.le⟩
  let gᵤ (s : ℝ) (v : ℝ × P) := gg s (A η v)
  let lamᵤ := ll ∘ A η
  have hzη (s : ℝ) (v : ℝ × P) : familyInterpolate η u₀ (u-u₀) s (A η v) = u s v := by
    change u₀ s v + (η/η) • (u-u₀) s v = u s v
    rw [div_self hηp.ne',one_smul]
    exact congrFun (congrFun huEq s) v
  have hz₀' (s : ℝ) (v : ℝ × P) : familyInterpolate η u₀ (u-u₀) s (A 0 v) = u₀ s v := by
    change u₀ s v + (0/η) • (u-u₀) s v = u₀ s v
    rw [zero_div,zero_smul,add_zero]
  have hgᵤ : IsChartFamily L ρ₁ K (fun v ↦ b v.1) u gᵤ lamᵤ :=
    seed_chart_at_endpoint ha₁ hChart hzη
  have hChartAt0 := seed_chart_at_endpoint ha₀ hChart hz₀'
  have hGeom₀ (v : ℝ × P) (hv : v ∈ K) :
      ((gg · (A 0 v)),ll (A 0 v)) = ((g₀ · v),lam₀ v) :=
    (chart_slice_unique h𝔾 (hBack 0) hrρ' hu₀Graph (hu₀All 0).1.smooth hv).unique
      (hChartAt0 v hv) (hChart₀ v hv)
  have hZη (s : ℝ) (v : ℝ × P) :
      Z s (A η v) = chartGeometry L (fun v : ℝ × P ↦ b v.1) u gᵤ lamᵤ s v := by
    simp only [Z,chartGeometry,hzη,gᵤ,lamᵤ,Function.comp_apply]; rfl
  have hZ0 (s : ℝ) (v : ℝ × P) (hv : v ∈ K) :
      Z s (A 0 v) = chartGeometry L (fun v : ℝ × P ↦ b v.1) u₀ g₀ lam₀ s v := by
    have hg : (gg · (A 0 v)) = (g₀ · v) := congrArg Prod.fst (hGeom₀ v hv)
    have hl : ll (A 0 v) = lam₀ v := congrArg Prod.snd (hGeom₀ v hv)
    simp only [Z,chartGeometry,hz₀',hg,hl]; rfl
  let γ₁ (s : ℝ) (v : ℝ × P) := γ s (A η v)
  let e₁₁ (s : ℝ) (v : ℝ × P) := e₁ s (A η v)
  let e₂₁ (s : ℝ) (v : ℝ × P) := e₂ s (A η v)
  let Φ₁ (s : ℝ) (v : ℝ × P) := Φ s (A η v)
  let β₁ (s : ℝ) (v : ℝ × P) := β s (A η v)
  let κ := innerExponent w ε Rₜ Φ β
  let Ξ := cutProfile Rₜ (innerCorrection hw L ε R₁ ll γ e₁ e₂)
  let κ₁ := innerExponent w ε Rₜ Φ₁ β₁
  let Ξ₁ := cutProfile Rₜ (innerCorrection hw L ε R₁ lamᵤ γ₁ e₁₁ e₂₁)
  have hK₁ : IsStageScale G₀ ε Rₜ Kη := ⟨hKηc,hKηu,hs.scales⟩
  obtain ⟨op,_,hOp,_,_,hBg,_,hRem⟩ :=
    hIn₁ (K := V ×ˢ Icc 0 η) hT₀ (hVc.prod (convex_Icc 0 η)) (hV.prod (uniqueDiffOn_Icc hηp))
      hεhalf hGlog hRR₁ (by rw [hRadius]; exact hδ₁') hK₁ (IsTubeFamily.of_le hTubeη (le_max_left _ _))
      (fun f hf ↦ seed_time_velocity (boundedFamily_order (hRatesη f hf) (le_max_left _ _))) hPhase
      (fun i hi ↦ hPhaseB i (hi.trans (le_max_left _ _)))
  have hTubeEnd {σ : ℝ} (hσ : σ ∈ Icc 0 η) := family_tube_endpoint hKu hKηu hσ hTubeη
  have hPhaseEnd {σ : ℝ} (hσ : σ ∈ Icc 0 η) (i : ℕ) (hi : i ≤ k) :=
    phase_affine (V := K) (K := Kη) (A σ) (family_endpoint_norm σ)
      (fun v hv ↦ show A σ v ∈ Kη from ⟨hv.1,hv.2,hσ⟩) hKηu hKu hPhase (hPhaseB i hi)
  have hRateEnd {σ : ℝ} (hσ : σ ∈ Icc 0 η) :
      ∀ f ∈ ({(fun s v ↦ γ s (A σ v)),(fun s v ↦ e₁ s (A σ v)),(fun s v ↦ e₂ s (A σ v))} : Set _),
        IsBoundedFamily k₂ M K (timeVelocity T₀ V f) := by
    simpa only [inv_one,one_smul] using family_endpoint_velocities
      (c := 1) hKu hKηu hσ (show k₂ ≤ k from le_max_right _ _)
      hTubeη.curve.smooth hTubeη.fst.smooth hTubeη.snd.smooth hRatesη
  obtain ⟨op₁,_,hOp₁,hZeroOp₁,hSmall₁,hBg₁,hPer₁,hRem₁⟩ :=
    hIn₂ hT₀ hVc hV hεhalf hGlog hRR₁ (by rw [hRadius]; exact hδ₀) hs
      (IsTubeFamily.of_le (hTubeEnd ha₁) (le_max_right _ _)) (hRateEnd ha₁)
      (hPhaseEnd ha₁ 0 (Nat.zero_le _)).1 (fun i hi ↦ (hPhaseEnd ha₁ i (hi.trans (le_max_right _ _))).2)
  obtain ⟨opOld,hEqOpOld,hOpOld,_,_,_,_,_⟩ :=
    hIn₂ hT₀ hVc hV hεhalf hGlog hRR₁ (by rw [hRadius]; exact hδ₀) hs
      (IsTubeFamily.of_le (hTubeEnd ha₀) (le_max_right _ _)) (hRateEnd ha₀)
      (hPhaseEnd ha₀ 0 (Nat.zero_le _)).1 (fun i hi ↦ (hPhaseEnd ha₀ i (hi.trans (le_max_right _ _))).2)
  let eNew := slowRemainder w ε R₁ L T₀ V op₁ lamᵤ γ₁ e₁₁ e₂₁ κ₁ Ξ₁
  let eOld := slowRemainder w ε R₁ L T₀ V opOld (ll ∘ A 0)
    (fun s v ↦ γ s (A 0 v)) (fun s v ↦ e₁ s (A 0 v)) (fun s v ↦ e₂ s (A 0 v))
    (fun v y ↦ κ (TubeComparison.endpoint 0 v) y)
    (fun v y ↦ Ξ (TubeComparison.endpoint 0 v) y)
  have hChange : IsFieldSymbol w m' (CI*η*(C₁'*G₀^p₁*ε^2)) (-2) 0 (uSet K) Rₜ (eNew-eOld) :=
    hCI (ε := ε) (L := L) (R₁ := R₁) (κ := κ) (Ξ := Ξ) hT₀ hηp hVc hV (by linarith)
      hTubeη.curve.smooth hOp hOpOld hOp₁ hBg.smooth (background_smooth hw hBg)
      (field_mono hRem (by omega : m'+1 ≤ j+1) le_rfl)
  have hOldGeom (v : ℝ × P) (hv : v ∈ K) :
      lam₀ v = ll (A 0 v) ∧
        (fun s ↦ (chartGeometry L (fun v : ℝ × P ↦ b v.1) u₀ g₀ lam₀ s v).1) = (fun s ↦ γ s (A 0 v)) ∧
        (fun s ↦ (chartGeometry L (fun v : ℝ × P ↦ b v.1) u₀ g₀ lam₀ s v).2.1.1) = (fun s ↦ v₁ s (A 0 v)) ∧
        (fun s ↦ (chartGeometry L (fun v : ℝ × P ↦ b v.1) u₀ g₀ lam₀ s v).2.1.2) = (fun s ↦ v₂ s (A 0 v)) :=
    ⟨(congrArg Prod.snd (hGeom₀ v hv)).symm,
      funext fun s ↦ (congrArg Prod.fst (hZ0 s v hv)).symm,
      funext fun s ↦ (congrArg (fun z ↦ z.2.1.1) (hZ0 s v hv)).symm,
      funext fun s ↦ (congrArg (fun z ↦ z.2.1.2) (hZ0 s v hv)).symm⟩
  have hερ : ε*Rₜ ≤ ρ₀ := ((mul_le_mul_of_nonneg_left hRR₁ hεp.le).trans_eq hRadius).trans hδρ
  obtain ⟨hn₀,hOldCmp⟩ := family_old_slice_remainder hw hεp hL hT₀ hV hVc hVne hρ.1 hm₂ hερ
    (n := n₀) (n' := n) (R₁ := R₁) hOldGeom (hUnturned 7).1 hPhase₀
    (hPhaseEnd ha₀ 0 (Nat.zero_le _)).1 (hOldTub 0).2.1 (hPhaseEnd ha₀ 0 (Nat.zero_le _)).2 hz₀
  have hChange' : IsFieldSymbol w m' (CI*η*(C₁'*G₀^p₁*ε^2)) (-2) 0 (uSet K) Rₜ (eNew-E) := by
    refine field_congr hChange (by linarith) (fun v hv y hy ↦ ?_)
    change eNew v y - eOld v y = eNew v y - E v y
    have H := hOldCmp (x := (v,y)) ⟨hv,hy⟩
    rw [← hEqOpOld] at H
    exact congrArg (fun z : ℂ ↦ eNew v y-z) H
  have hVelocityFamily (p : P) (hp : p ∈ V) := hVelocity hT₀ hεp hεone hbε (hu p hp)
    (fun t ht ↦ graph_small_mono huGraph hrV' (t,p) ⟨ht,hp⟩) (fun t ht ↦ hgᵤ (t,p) ⟨ht,hp⟩)
  let θ (s : ℝ) (v : ℝ × P) := if hp : v.2 ∈ V then (hVelocityFamily v.2 hp).choose s v.1 else 0
  have hθ (v : ℝ × P) (hv : v ∈ K) :=
    (hVelocityFamily v.2 hv.2).choose_spec v.1 hv.1
  have hθ' (v : ℝ × P) (hv : v ∈ K) : (b v.1).IsChartVariation L (fun s ↦ (u s v).1)
      (gᵤ · v) (fun s ↦ (r s v).1) (r 0 v).2 (θ · v) := by
    simpa only [θ,dite_eq_left hv.2] using (hθ v hv).1
  have hDelta₁ := hDelta' (h := u-u₀) hKu hKc hKn hℓI hCore hηp.le hFsmall.2 hF₀ hn (hBack m')
    (graph_small_mono hu₀Graph hrD') (huEq.symm ▸ graph_small_mono huGraph hrD') (hu₀Bg m')
    (familyBound_mono hηB (by omega) le_rfl) hChart₀ (huEq.symm ▸ hgᵤ) hrPer
    (familyBound_mono hrBound ((le_max_left _ _).trans (le_max_right _ _)) le_rfl)
    (fun v hv ↦ (hθ₀ v hv).1) (fun v hv ↦ by simpa only [huEq] using hθ' v hv)
  let Γ₁ := turnedGeometry L n (fun v : ℝ × P ↦ b v.1) u gᵤ lamᵤ
  have hΓ₁ (s : ℝ) (v : ℝ × P) : (γ₁ s v,e₁₁ s v,e₂₁ s v) = Γ₁ s v :=
    turned_snapshot (n := n) (fun x ↦ hZη x v) s
  have heq₁ : γ₁ = (fun s v ↦ (Γ₁ s v).1) :=
    funext fun s ↦ funext fun v ↦ congrArg (fun z : ℝ³ × ℝ³ × ℝ³ ↦ z.1) (hΓ₁ s v)
  have heq₂ : e₁₁ = (fun s v ↦ (Γ₁ s v).2.1) :=
    funext fun s ↦ funext fun v ↦ congrArg (fun z ↦ z.2.1) (hΓ₁ s v)
  have heq₃ : e₂₁ = (fun s v ↦ (Γ₁ s v).2.2) :=
    funext fun s ↦ funext fun v ↦ congrArg (fun z ↦ z.2.2) (hΓ₁ s v)
  have hDriftError : JetBound m' (uSet K)
      (fun v ↦ tubeDefect w L ε R₁ T₀ V lamᵤ γ₁ e₁₁ e₂₁ v - drift₀ v)
      (BD*ℓ^(2*po f+1)*ε^2) := by
    have H := DefectIncrement.scale_jet (uniqueDiffOn_univ.prod hKu) hDelta₁ (-ℓ)
    have hRate : |-ℓ| * (CD*F*η) = BD*ℓ^(2*po f+1)*ε^2 := by
      rw [abs_neg,abs_of_nonneg (abs_nonneg _),two_mul,pow_add,pow_add,pow_one]
      dsimp only [BD,F,η,ℓ]
      ring
    rw [hRate] at H
    refine H.congr ?_
    intro v hv
    have hVelocity' := ((hθ v.2 hv.2).2 n v.1)
    have hLift := (hθ₀ v.2 hv.2).2 v.1
    have hNormal' := hNormal v.2 hv.2 v.1
    have hDef := tubeDefect_family_slice (w := w) (ε := ε) (R₁ := R₁)
      (n := n) (u := u) (g := gᵤ) (lam := lamᵤ) (b := b) hT₀ hV
      (by rw [← heq₁]; exact (hTubeEnd ha₁).curve.smooth) v hv
    rw [← heq₁,← heq₂,← heq₃] at hDef
    change tubeDefect w L ε R₁ T₀ V lamᵤ γ₁ e₁₁ e₂₁ v - drift₀ v = _
    rw [hDef,hVelocity']
    simp only [huEq,smul_sub,θ,dite_eq_left hv.2.2,← hn₀,hLift]
    change -ℓ • normalComponents (e₁₀ · v.2) (e₂₀ · v.2) v.1
      (constantSpeedLift L (lam₀ v.2) (γ₀ · v.2) (Y · v.2) v.1) = drift₀ v at hNormal'
    rw [← hNormal']
    obtain ⟨x,t,p₀⟩ := v
    rfl
  have hBpos : 0 ≤ Bη := mul_nonneg (by positivity [orderBound_nonneg Ds s]) (by positivity [hBf f])
  have hBFpos : 0 ≤ BF₀ := by positivity [hBf f]
  have hLs : 0 ≤ Lₛ := zero_le_one.trans hLₛ
  have hE₀ : 0 ≤ E₀ := mul_nonneg (hCo f).le (pow_nonneg hLs _)
  have hE₁ : 0 ≤ E₁ := mul_nonneg hC₁'.le (pow_nonneg hLs _)
  have hE₂ : 0 ≤ E₂ := mul_nonneg hC₂'.le (pow_nonneg hLs _)
  have hBD : 0 ≤ BD := mul_nonneg (mul_nonneg hCD hBFpos) hBpos
  have hBExtra : 0 ≤ Bₛ - Lₛ - E₂ := by
    have H₀ : 0 ≤ CM*(E₂+Do*E₀+BD) := by positivity
    have H₁ : 0 ≤ CM*(|CI| * Bη*E₁+BD) := by positivity
    dsimp only [Bₛ]
    linarith only [H₀,H₁,mul_nonneg hCM hE₂]
  obtain ⟨hF₁,hMoments⟩ := hMoment (p₀ := po f) (p₁ := p₁) (p₂ := p₂) (q := q)
    hs hl hεone.le hDo hE₀ hE₁ hE₂ hBpos hBD
    (by unfold q; omega) (by unfold q; omega) (by unfold q; omega)
    (I := CI) (H := H) (op := op₁) (κ := κ₁) (Ξ := Ξ₁) (e₀ := E) (e₁ := eNew)
    (a := tubeDefect w L ε R₁ T₀ V lamᵤ γ₁ e₁₁ e₂₁)
    (mul_le_mul_of_nonneg_right (by
      dsimp only [Bₛ]
      linarith only [mul_nonneg hCM hE₂,hLs]) (by positivity))
    (by simpa only [E₀,G₀,mul_pow,mul_assoc] using field_mono (hEsym f) (by omega : m' ≤ f) le_rfl)
    (by simpa only [E₂,G₀,mul_pow,mul_assoc] using! field_mono hRem₁ (by omega : m' ≤ j) le_rfl)
    (by
      refine field_mono hChange' le_rfl ?_
      simpa only [η,E₁,G₀,mul_pow,mul_assoc] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self CI) hηp.le) (by positivity : 0 ≤ E₁*ℓ^p₁*ε^2))
    (by
      have hh := (hForceBounds f).1.of_le_order (by omega : m' ≤ f)
      simpa only [E₀,G₀,mul_pow,mul_assoc] using hh)
    hDriftError (fun _ _ ↦ rfl)
    (fun v _ y _ ↦ by dsimp only [eNew,slowRemainder,K]; rw [sub_add_cancel])
  have hBs : 0 ≤ Bₛ := by linarith
  have hDb : 0 ≤ DB * Bₛ^qB := by positivity
  have hNm : 0 ≤ N m := zero_le_one.trans (hN m).2
  have hgBudget : G₀ ≤ G ∧ η ≤ ε*G ∧ F ≤ ε*G ∧ ε*N m + η ≤ ε*G :=
    seed_family_final_budget hl hεp.le hLs hBpos hBFpos hNm
      (by dsimp only [C]; linarith) (by dsimp only [C]; linarith)
      (by dsimp only [C]; linarith) (le_max_left _ _) (by unfold p; omega)
  obtain ⟨h₀H,h₂H',hHG⟩ := seed_log_correction_budget (L := Lₛ) (E := E₂) (H := Bₛ) (C := C)
    (a := p₂) (p := p) (q := q) hl hLs hE₂ hDb (by linarith) (by linarith) (by dsimp only [C]; linarith)
    (le_max_left _ _) (by unfold q; omega) (by unfold p; omega)
  have h₂H : C₂'*G₀^p₂ ≤ H := by simpa only [H,E₂,G₀,mul_pow,mul_assoc] using h₂H'
  obtain ⟨Θ,hΘ₀,hΘP,hΘS,hΘB,hBgFinal,hFinal⟩ :=
    finish_seed_family_tube hw hL hT₀ hm₀ (J := J) hV (κ := κ₁) (Ξ := Ξ₁)
      (IsTubeFamily.of_le (hTubeEnd ha₁) (by omega : m+3 ≤ k))
      ((mul_le_mul_of_nonneg_left hRR₁ hεp.le).trans (hRadius.trans_le (hδ₀.trans hd₀R))) hRₜ hOp₁
      (stageScale_of_larger hs h₀H hHsmall) hHG
      (fun hScale ↦ hBatch hScale hGate (small_operator_mono (by omega : m' ≤ j) h₂H hεp.le hSmall₁)
        hZeroOp₁ (small_background_mono (by omega : m' ≤ j) h₂H hεp.le hBg₁) hPer₁ hF₁ hMoments)
  let S : SettingFamily P := ⟨ε,T₀/(ε*ℓ/√2),ϱ,δ,u,r,gᵤ,lamᵤ,n⟩
  have hUfinite : IsBoundedFamily m N K u :=
    ⟨(hU' s le_rfl).1.smooth,fun i hi x hx ↦ (hU' i (by omega)).1.bound i le_rfl x hx⟩
  have hSetting : IsSettingFamily V L T₀ r₀ ρ₁ N b m G S :=
    seed_setting_of_family_bounds hT₀ hV hr₀.1.le (fun i ↦ zero_le_one.trans (hN i).2)
      (zero_le_one.trans (hG₀.trans hgBudget.1)) ⟨hεp,hε₁,ht,htc,hϱ.1,hϱδ⟩
      ⟨hG₀.trans hgBudget.1,hGlog.trans hgBudget.1,hεT.trans hgBudget.1,hlogT.trans hgBudget.1,
        hlogR.trans hgBudget.1,hϱG.trans (mul_le_mul_of_nonneg_right hgBudget.1 hϱ.1.le),hGsmall⟩
      ⟨huGraph,hgᵤ⟩ huLo hUfinite
      (familyBound_mono hrBound (by omega : m ≤ f) hgBudget.2.2.1) hrPer
  have hSlow : HasSlowVariation V T₀ m (ε*G) u := by
    have hh := seed_variation_add_gap hT₀ hVo (mul_nonneg hεp.le (zero_le_one.trans (hN m).2))
      hηp.le (hu₀All 0).1.smooth (hu₀All m).2 (familyBound_mono hηB (by omega : m+1 ≤ s) le_rfl)
    rw [huEq] at hh
    exact fun e he ↦ familyBound_mono (hh e he) le_rfl hgBudget.2.2.2
  have hFrameFinal : IsTubeFamily L m M m₀ K lamᵤ γ₁ e₁₁ e₂₁ :=
    IsTubeFamily.of_le (hTubeEnd ha₁) (by omega)
  have hPhaseFinal (i : ℕ) (hi : i ≤ m) := hPhaseEnd ha₁ i (by omega)
  refine ⟨u,u₀,r,gᵤ,g₀,lamᵤ,lam₀,n,Φ₁,β₁,Θ,hSetting,hSlow,
    fun p hp s ↦ ⟨(hu₀ p hp).initial s,(hu p hp).initial s⟩,
    fun p hp s t ht ↦ ⟨(hu p hp).defect _ _ s t ht,(hu₀ p hp).defect _ _ s t ht⟩,
    hu₀Graph,hChart₀,hu₀All,?_ ,?_ ,?_ ,?_ ,hΘ₀,hΘP,hΘS,hΘB,?_⟩
  · exact familyBound_mono hηB (by omega) (by simpa only [mul_comm ε] using hgBudget.2.1)
  · simpa only [S,← heq₁,← heq₂,← heq₃,Γ₁] using hFrameFinal
  · simpa only [S,← heq₁,← heq₂,← heq₃,Γ₁] using (hPhaseFinal 0 (Nat.zero_le _)).1
  · intro i hi
    simpa only [S,← heq₁,← heq₂,← heq₃,Γ₁] using (hPhaseFinal i hi).2
  · have hGeom : (fun s v ↦ (γ₁ s v,e₁₁ s v,e₂₁ s v)) =
        turnedGeometry L n (fun v : ℝ × P ↦ b v.1) u gᵤ lamᵤ := funext fun s ↦ funext (hΓ₁ s)
    dsimp only [S]
    rw [← hGeom]
    exact ⟨hBgFinal,hFinal⟩
end GPFilament
end
