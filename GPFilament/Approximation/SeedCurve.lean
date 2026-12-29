/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageData
import GPFilament.Approximation.SeedCurveBatch
import GPFilament.Approximation.SeedCurveFirst
import GPFilament.Approximation.SeedCurvePhase
import GPFilament.Approximation.SeedCurvePhysical
import GPFilament.Approximation.SeedCurveCompare
import GPFilament.Approximation.SeedCurveEndpoint
import GPFilament.Approximation.SeedCurveScales
import GPFilament.Approximation.SeedCurveSolve
import GPFilament.Approximation.DefectIncrementBounds
import GPFilament.Approximation.InnerResidualUpdate

/-! # The prepared curve and its slow tube field -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped Matrix ContDiff Topology InnerProductSpace

namespace GPFilament

open SeedCurve CurveStep ModulationTime PhaseKernel ProfileUpdate WaveResidual
open TubeStep TubeComparison InnerField SymbolCalculus RelativePhase

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation:74 v:74 " ×ₑ " v':75 => WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp v')

set_option maxHeartbeats 2500000 in
/-- A6, the slow part: the curve of the first stage and the field in its tube. The states `u₀` solve the curve equation, the states `u` solve it with a slow forcing `r` of size `ε`, which removes the
translation moments of the residual. Then a batch of `J` slow corrections makes the residual in the tube small. The time is `t`. -/
theorem seed_curve {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀) {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T₀ R 𝔞 δ 𝔠 b) (hflow : ∀ t ∈ Icc 0 T₀, ∀ s, (b t).c' s = deriv (b t).c s ×ₑ deriv (deriv (b t).c) s)
    (hc₀ : ∀ r ≥ 1, |coreConstant w r| ≤ c₀) :
    ∃ r₁ > 0, ∀ r₀ ∈ Ioc 0 r₁, ∃ N : ℕ → ℝ, ∃ m₀ > 0, ∃ M : ℕ → ℝ, ∃ ρₘ > 0, ∀ ρ₀ ∈ Ioc 0 ρₘ, ∃ C₁ : ℕ → ℝ, ∀ C₀ : ℕ → ℝ, (∀ n, C₁ n ≤ C₀ n) →
      ∃ d > 0, ∀ δ ∈ Ioc 0 d, ∀ ϱ ∈ Ioc 0 (4 / 5 * δ), ∀ (J m : ℕ), 2 ≤ J → ∃ (p : ℕ) (C : ℝ), ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
        ∃ (u u₀ r : ℝ → ℝ → ℝ² × ℝ) (gᵤ g₀ : ℝ → ℝ → ℝ) (lamᵤ lam₀ : ℝ → ℝ) (n : ℤ) (Φ : ℝ → ℝ → ℝ² → ℝ) (βₐ : ℝ → ℝ → ℝ) (Θ : ℝ × ℝ → ℝ² → ℂ),
          let S : StageSetting := ⟨ε, T₀ / (ε * |Real.log ε| / √2), ϱ, δ, u, r, gᵤ, lamᵤ, n⟩
          let G : ℝ := C * |Real.log ε| ^ p
          let 𝒢 := turnedGeometry L n b u gᵤ lamᵤ
          let γ : ℝ → ℝ → ℝ³ := fun s t ↦ (𝒢 s t).1
          let e₁ : ℝ → ℝ → ℝ³ := fun s t ↦ (𝒢 s t).2.1
          let e₂ : ℝ → ℝ → ℝ³ := fun s t ↦ (𝒢 s t).2.2
          let Y : ℝ × ℝ → ℝ² → ℝ³ := fun v y ↦ tubePoint (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 (ε • y)
          let κ : ℝ × ℝ → ℝ² → ℂ := innerExponent w ε S.R Φ βₐ
          let Ξ : ℝ × ℝ → ℝ² → ℂ := fun v y ↦ cutProfile S.R (innerCorrection hw L ε (δ / ε) lamᵤ γ e₁ e₂) v y + Θ v y
          IsStageSetting L T₀ r₀ ρ₁ N b m G S ∧ (∀ s, ∀ t ∈ Icc 0 T₀, chartDefect L 1 |Real.log ε|⁻¹ (coreConstant w (δ / ε)) T₀ 𝔾 b u gᵤ lamᵤ 0 s t = r s t) ∧
          (∀ s, u₀ s 0 = 0 ∧ u s 0 = 0) ∧ IsGraphFamily L r₀ (Icc 0 T₀) u₀ ∧ IsChartFamily L ρ₁ (Icc 0 T₀) b u₀ g₀ lam₀ ∧
          (∀ s, ∀ t ∈ Icc 0 T₀, chartDefect L 1 |Real.log ε|⁻¹ (coreConstant w (δ / ε)) T₀ 𝔾 b u₀ g₀ lam₀ 0 s t = 0) ∧ IsBoundedFamily m (fun _ ↦ C * |Real.log ε| ^ p * ε) (Icc 0 T₀) (u - u₀) ∧
          IsTubeFamily L m M m₀ (Icc 0 T₀) lamᵤ γ e₁ e₂ ∧ IsRelativePhase L ρ₀ (Icc 0 T₀) γ e₁ e₂ Φ βₐ ∧ (∀ k ≤ m, IsPhaseBounded L ρ₀ k (C₀ k) (Icc 0 T₀) lamᵤ γ e₁ e₂ Φ βₐ) ∧
          (∀ v, Θ v 0 = 0) ∧ (∀ s t y, Θ (s + L, t) y = Θ (s, t) y) ∧ (∀ v y, 15 / 32 * S.R ≤ ‖y‖ → Θ v y = 0) ∧ IsFieldSymbol w m (ε ^ 2 * G) 0 0 (univ ×ˢ Icc 0 T₀) S.R Θ ∧
          IsSmallBackground w m G ε (Icc 0 T₀) S.R κ Ξ ∧
          ∀ V : ℝ³ → ℝ → ℂ, ContDiffOn ℝ ∞ (uncurry V) (univ ×ˢ Icc 0 T₀) →
            (∀ v ∈ (univ : Set ℝ) ×ˢ Icc 0 T₀, ∀ y ∈ Metric.ball 0 S.R, V (Y v y) v.2 = Complex.exp (κ v y) * innerFactor w (Ξ v) y) →
            IsFieldSymbol w m (G * ε ^ (J + 1)) (J - 3) (J - 1) (univ ×ˢ Icc 0 T₀) S.R (fun v y ↦ gpResidual ε T₀ V (Y v y) v.2 / Complex.exp (κ v y + logPart w (Ξ v) y)) := by
  classical
  have hL : 0 < L := Fact.out
  have hc : 0 ≤ c₀ := (abs_nonneg _).trans (hc₀ 1 le_rfl)
  have hR : 0 < R := by
    have H := (hb 0 ⟨le_rfl,zero_le_one⟩ 0 (by simpa using hc)).slice 0 ⟨le_rfl,hT₀.le⟩
    exact zero_lt_one.trans (Coordinate.background_bound_one H.1 H.2)
  obtain ⟨dS,hdS,aS,haS,l,Cs,hCs,hSolve⟩ := solve_slow_states hT₀ h𝔾 hb hflow
  obtain ⟨rI,hrI,m₀,hm₀,M₁,_,hInterp⟩ := seed_interpolating_chart hT₀ h𝔾 hb hc
  obtain ⟨rV,hrV,hrVρ,hVelocity⟩ := slow_chart_velocity h𝔾
  obtain ⟨rU,hrU,_,hUnique⟩ := slow_variation_unique h𝔾 hR
  obtain ⟨rF,hrF,_,hForce⟩ := chart_normal_forcing_bound (𝔞 := 𝔞) hR h𝔾
  obtain ⟨rD,hrD,_,hDelta⟩ := slow_normal_increment (𝔞 := 𝔞) (c₀ := c₀) h𝔾
  obtain ⟨M,ρₘ,hρₘ,C₁,hPhase⟩ := seed_phase_bounds hL hT₀ hm₀ M₁
  let r₁ := min rI (min rV (min rU (min rF rD)))
  have hr₁ : 0 < r₁ := lt_min hrI (lt_min hrV (lt_min hrU (lt_min hrF hrD)))
  refine ⟨r₁,hr₁,?_⟩
  intro r₀ hr₀
  have hr₀I : r₀ ≤ rI := hr₀.2.trans (min_le_left _ _)
  have hr₀V : r₀ ≤ rV := hr₀.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr₀U : r₀ ≤ rU := hr₀.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hr₀F : r₀ ≤ rF := hr₀.2.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hr₀D : r₀ ≤ rD := hr₀.2.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  refine ⟨fun _ ↦ 1,m₀,hm₀,M,ρₘ,hρₘ,?_⟩
  intro ρ₀ hρ₀
  refine ⟨C₁,?_⟩
  intro C₀ hC₀
  obtain ⟨d₀,hd₀,hd₀R,hInner₀⟩ := slow_inner_data (P := Unit) hw hL hm₀ hρ₀.1 M C₀
  obtain ⟨d₁,hd₁,_,hInner₁⟩ := slow_inner_data (P := Unit × ℝ) hw hL hm₀ hρ₀.1 M C₀
  let d := min 1 (min ρ₀ (min d₀ d₁))
  have hd : 0 < d := lt_min zero_lt_one (lt_min hρ₀.1 (lt_min hd₀ hd₁))
  refine ⟨d,hd,?_⟩
  intro δ hδ ϱ hϱ J m hJ
  have hδ₁ : δ ≤ 1 := hδ.2.trans (min_le_left _ _)
  have hδρ : δ ≤ ρ₀ := hδ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ₀ : δ ≤ d₀ := hδ.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ₁' : δ ≤ d₁ := hδ.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨Lₛ,hLₛ,hScales⟩ := base_scales hT₀ hδ.1 hδ₁ hϱ.1 hϱ.2
  obtain ⟨m',pB,qB,CB,DB,hm',hCB,hDB,hBatch⟩ := seed_batch (P := ℝ × Unit) hw hJ m
  let j := m'+3
  obtain ⟨k₁,p₁,C₁',hk₁,hC₁',hIn₁⟩ := hInner₁ (j+1)
  obtain ⟨k₂,p₂,C₂',hk₂,hC₂',hIn₂⟩ := hInner₀ j
  let k := max k₁ k₂
  let s := max 60 (k+17)
  let f := max 520 (max (l s) (m'+9))
  obtain ⟨k₀,p₀,C₀',hk₀,hC₀',hIn₀⟩ := hInner₀ f
  let kOld := max k₀ f
  obtain ⟨N,hN,hBackground⟩ := seed_background_bounds hT₀ hc hb (m'+1) (f+1)
  let D := max 1 (M₁ 1 + M 1)
  have hD : 1 ≤ D := le_max_left _ _
  obtain ⟨CF,hCF,hForce'⟩ := hForce f N
  obtain ⟨CD,hCD,hDelta'⟩ := hDelta m' N D hD
  obtain ⟨CM,hCM,hMoment⟩ := prepare_log_source hw m'
  obtain ⟨CL,hCL,hFrameF⟩ := frameForcing_bound (L := L) (T := T₀) (m₀ := m₀) (M := M) f
  obtain ⟨CP,hCP,hProject⟩ := cancelDrift_bound (Q := ℝ × ℝ) hw
  obtain ⟨CI,hCI⟩ := slow_increment hw m'
  let E₀ := C₀' * Lₛ^p₀
  let E₁ := C₁' * Lₛ^p₁
  let E₂ := C₂' * Lₛ^p₂
  let BF₀ := 1 + CF*CL*CP*E₀
  let Bη := (1+Cs s)*BF₀
  let BD := CD*BF₀*Bη
  let q := max 1 (max p₂ (max (p₁+p₀) (2*p₀+1)))
  let Bₛ := 1+Lₛ+E₂+CM*(E₂+CP*E₀+BD)+CM*(|CI| * Bη*E₁+BD)+CM*E₂
  let p := max 1 (max q (max p₀ (q*qB)))
  let C := 1+Lₛ+Bη+BF₀+DB*Bₛ^qB+Bₛ
  have hE₀ : 0 < E₀ := by dsimp [E₀]; positivity
  have hE₁ : 0 < E₁ := by dsimp [E₁]; positivity
  have hE₂ : 0 < E₂ := by dsimp [E₂]; positivity
  have hBF₀ : 0 < BF₀ := by dsimp [BF₀]; positivity
  have hBη : 0 < Bη := by dsimp [Bη]; positivity [hCs s]
  have hBD : 0 ≤ BD := by dsimp [BD]; positivity
  have hBₛ : 0 < Bₛ := by dsimp [Bₛ]; positivity
  let η (ε : ℝ) := Bη*|Real.log ε|^p₀*ε
  let bF (ε : ℝ) := BF₀*|Real.log ε|^p₀*ε
  let lε (ε : ℝ) := |Real.log ε|⁻¹
  let H (ε : ℝ) := Bₛ*|Real.log ε|^q
  let G (ε : ℝ) := C*|Real.log ε|^p
  have hAll := hScales.and (seed_budgets (C_old := Cs (kOld+17)) (C_graph := Cs 3)
    (C_new := Cs s) (Bη := Bη) (BF₀ := BF₀) (CB := CB) (Bₛ := Bₛ) (C := C)
    (p₀ := p₀) (pB := pB) (q := q) (p := p) hdS hr₀.1 haS)
  obtain ⟨ε₀,hε₀,hε₀'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hAll
  refine ⟨p,C,ε₀,hε₀,?_⟩
  intro ε hε
  have ⟨hs₀,hl,hℓS,hOld,hNew,hFsmall,hGate',hGsmall',hHsmall'⟩ := hε₀' hε
  let ℓ := |Real.log ε|
  let Rₜ := 5 * ϱ / (4 * ε)
  let R₁ := δ/ε
  let c := coreConstant w R₁
  let G₀ := Lₛ*ℓ
  obtain ⟨hεp,hε₁,ha,ht,htc,_,hϱδ,hRR₁,hRₜ,hR₁,hℓ,hG₀,hGlog,hεT,hlogT,hlogR,hϱG,
    hGε,hεR,hGR⟩ := hs₀
  change 20 ≤ Rₜ at hRₜ
  have hεhalf : ε ≤ 1/2 := hε₁.trans (by norm_num)
  have hεone : ε < 1 := hε₁.trans_lt (by norm_num)
  have hco := hc₀ R₁ hR₁
  have hbε := hb (lε ε) ⟨hℓ.1.le,hℓ.2⟩ c hco
  obtain ⟨hNbg',hFbg'⟩ := hBackground ⟨hℓ.1.le,hℓ.2⟩ hco
  obtain ⟨u₀,hu₀,hu₀B,hForced⟩ := hSolve hℓ.1 hℓS hco
  have hu₀Graph : IsGraphFamily L r₀ (Icc 0 T₀) u₀ :=
    small_graph_of_jet hT₀ hu₀.shape hOld.2 (hu₀B 3)
  have hu₀Old := (hu₀B (kOld+17)).mono hOld.1
  have hu₀Interp : IsGraphFamily L rI (Icc 0 T₀) u₀ := ChartForcing.graph_small_mono hu₀Graph hr₀I
  obtain ⟨gg₀,ll₀,hChart₀,hTube₀,hγ₀,h₁₀,h₂₀⟩ :=
    hInterp (k := kOld+7) (h := 0) ⟨hℓ.1.le,hℓ.2⟩ hco zero_lt_one le_rfl hu₀Interp
      (by simpa only [add_zero] using hu₀Interp) hu₀Old
      ((JetBound.const (N := kOld+17) (S := Slab T₀) (0 : (ℝ² × ℝ))).mono (by simp))
  let Z₀ := chartGeometry L (fun v : Parameter ↦ b v.1) (interpolate 1 u₀ 0) gg₀ ll₀
  let γ₀ (s : ℝ) (v : Parameter) := (Z₀ s v).1
  let u₁₀ (s : ℝ) (v : Parameter) := (Z₀ s v).2.1.1
  let u₂₀ (s : ℝ) (v : Parameter) := (Z₀ s v).2.1.2
  obtain ⟨n₀,Φ₀,β₀,hT₀',hΦ₀,hΦ₀B,hRate₀⟩ := hPhase zero_lt_one hρ₀ hC₀ hTube₀
    (boundedFamily_order hγ₀ (by omega)) (boundedFamily_order h₁₀ (by omega))
    (boundedFamily_order h₂₀ (by omega))
  let e₁₀ (s : ℝ) (v : Parameter) := (turnFrame L n₀ (u₁₀ · v) (u₂₀ · v)).1 s
  let e₂₀ (s : ℝ) (v : Parameter) := (turnFrame L n₀ (u₁₀ · v) (u₂₀ · v)).2 s
  let g₀ (s t : ℝ) := gg₀ s (CurveStep.endpoint 0 t)
  let lam₀ (t : ℝ) := ll₀ (CurveStep.endpoint 0 t)
  have hChart₀' : IsChartFamily L ρ₁ (Icc 0 T₀) b u₀ g₀ lam₀ := by
    simpa only [zero_div,zero_smul,add_zero] using
      (chart_slice (σ := 0) (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩) hChart₀)
  have hShape₀ (s t : ℝ) : Z₀ s (CurveStep.endpoint 0 t) = chartGeometry L b u₀ g₀ lam₀ s t := by
    simp [Z₀,chartGeometry,interpolate,g₀,lam₀]
  have hσ₀ : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  let A₀ := endpointParam (P := Unit) 0
  let S₀ := tubeTimes T₀
  let γ₀' (s : ℝ) (v : ℝ × Unit) := γ₀ s (A₀ v)
  let e₁₀' (s : ℝ) (v : ℝ × Unit) := e₁₀ s (A₀ v)
  let e₂₀' (s : ℝ) (v : ℝ × Unit) := e₂₀ s (A₀ v)
  let l₀' := ll₀ ∘ A₀
  let Φ₀' (s : ℝ) (v : ℝ × Unit) (y : ℝ²) := Φ₀ s (A₀ v) y
  let β₀' (s : ℝ) (v : ℝ × Unit) := β₀ s (A₀ v)
  have hT₀U := tube_endpoint hT₀ zero_lt_one hσ₀ hT₀'
  have hRate₀U := slow_endpoint_velocities hT₀ zero_lt_one hσ₀ (show k₀ ≤ kOld from le_max_left _ _)
    hT₀'.curve.smooth hT₀'.fst.smooth hT₀'.snd.smooth hRate₀
  have hΦ₀U (i : ℕ) (hi : i ≤ k₀) :=
    phase_endpoint hT₀ zero_lt_one hσ₀ hΦ₀ (hΦ₀B i (hi.trans (le_max_left _ _)))
  have hsU : IsStageScale G₀ ε Rₜ S₀ :=
    ⟨(convex_Icc 0 T₀).prod convex_univ,time_unique hT₀,hG₀,hεp,hGε,hRₜ,hεR,hGR,hlogR⟩
  have hRadius : ε*R₁ = δ := by dsimp [R₁]; field_simp [hεp.ne']
  have hRadius₀ : ε*R₁ ≤ d₀ := hRadius.symm ▸ hδ₀
  obtain ⟨op₀,hSample₀,hOp₀,_,hSmall₀,hBg₀,hPer₀,hRem₀⟩ :=
    hIn₀ (R := Rₜ) (R₁ := R₁) (G := G₀) hT₀ convex_univ uniqueDiffOn_univ hεhalf hGlog hRR₁ hRadius₀ hsU
      (IsTubeFamily.of_le hT₀U (le_max_left _ _))
      hRate₀U
      (hΦ₀U 0 (Nat.zero_le _)).1 (fun i hi ↦ (hΦ₀U i hi).2)
  let κ₀ := innerExponent w ε Rₜ Φ₀' β₀'
  let Ξ₀ := cutProfile Rₜ (innerCorrection hw L ε R₁ l₀' γ₀' e₁₀' e₂₀')
  let F₀ := stageResidual w op₀ S₀ κ₀ Ξ₀
  obtain ⟨θ₀,hθ₀⟩ := hVelocity (w := w) (R₁ := R₁) hT₀ hεp hεone hbε hu₀
    (ChartForcing.graph_small_mono hu₀Graph hr₀V) hChart₀'
  have hzPhys : ∀ n, EqOn (physicalDefect w L ε R₁ T₀ n b u₀ g₀ lam₀) 0 (Slab T₀) :=
    unforced_defect_zero
      (fun t ht ↦ by simpa only [Pi.zero_apply,Prod.fst_zero,Prod.snd_zero] using hθ₀ t ht)
      (fun θ hθ ↦ hUnique (F := 0) hbε.slice (ChartForcing.graph_small_mono hu₀Graph hr₀U)
        hu₀.shape.smooth hChart₀' contDiffOn_const (fun t ht ↦ (hθ₀ t ht).1) hθ)
  have hGeom₀ (s t : ℝ) :
      (γ₀' s (t,()),e₁₀' s (t,()),e₂₀' s (t,())) = turnedGeometry L n₀ b u₀ g₀ lam₀ s t :=
    turned_snapshot (n := n₀) (fun s ↦ hShape₀ s t) s
  have hzTube (v : ℝ × (ℝ × Unit)) (hv : v ∈ uSet S₀) :
      tubeDefect w L ε R₁ T₀ univ l₀' γ₀' e₁₀' e₂₀' v = 0 := by
    exact (tubeDefect_physical (w := w) (ε := ε) (R₁ := R₁) hT₀ hT₀U.curve.smooth
      (l := lam₀) (fun _ ↦ rfl) hGeom₀ hv).trans (hzPhys n₀ (leave_maps T₀ hv))
  have hF₀ : IsFieldSymbol w f (C₀'*G₀^p₀*ε^2) (-2) 0 (uSet S₀) Rₜ F₀ :=
    residual_of_zero_defect (by linarith only [hRₜ]) hzTube hRem₀
  obtain ⟨hE',hEs,hEPer⟩ := physical_source (F₀ := F₀) hw hT₀ hsU
    (EllipticBatch.periodic_stage hw hBg₀.smooth (background_smooth hw hBg₀) hPer₀) hF₀
  generalize hEF : (fun (v : ℝ × ℝ) (y : ℝ²) ↦ F₀ (enter v) y) = E at hE' hEs hEPer
  have hE : IsFieldSymbol w f (E₀*ℓ^p₀*ε^2) (-2) 0 (Slab T₀) Rₜ E := by
    simpa only [E₀,G₀,mul_pow,mul_assoc] using hE'
  let GOld := turnedGeometry L n₀ b u₀ g₀ lam₀
  have hTubeOld : IsTubeFamily L f M m₀ (Icc 0 T₀) lam₀
      (fun s t ↦ (GOld s t).1) (fun s t ↦ (GOld s t).2.1) (fun s t ↦ (GOld s t).2.2) := by
    exact tube_leave hT₀ (IsTubeFamily.of_le hT₀U (le_max_right _ _)) hGeom₀
  let drift₀ (v : ℝ × ℝ) := cancelDrift w ε Rₜ (E v)
  let Y (s t : ℝ) := (-ℓ⁻¹) • frameField (fun x ↦ (GOld x t).2.1) (fun x ↦ (GOld x t).2.2)
    (fun s ↦ drift₀ (s,t)) s
  let r (s t : ℝ) := chartForcing L (lam₀ t) (b t) (fun s ↦ (GOld s t).1) (Y · t) s
  have hDrift := hProject (f := E) (convex_univ.prod (convex_Icc 0 T₀)) (unique hT₀) hRₜ hεp
    (by positivity) hEs hE
  obtain ⟨hY,hYPer,hYNormal⟩ := hFrameF (f := drift₀) (a := -ℓ⁻¹) hT₀ hTubeOld hDrift
    (physical_drift_periodic (ε := ε) (w := w) (by linarith only [hRₜ]) hEPer)
  obtain ⟨hFPer,hYComponents,θLift,hθLift⟩ :=
    first_normal_forcing (u := u₀) (g := g₀) (n := n₀) (ε := ε) (f := drift₀) hbε hTubeOld hY hYPer hYNormal
  have hu₀F : IsBoundedFamily (f+9) (fun _ ↦ N) (Icc 0 T₀) u₀ :=
    family_of_jet ((hu₀Old.of_le_order (by omega : f+9 ≤ kOld+17)).mono hN)
  have hFjet := hForce' hT₀ hFbg' (ChartForcing.graph_small_mono hu₀Graph hr₀F)
    hu₀F hChart₀' hY hYPer (fun t ht s ↦ (hYNormal t ht s).1)
  have hF : JetBound f (Slab T₀) (uncurry r) (bF ε) := by
    refine hFjet.mono ?_
    have hℓ₀ : 0 ≤ ℓ⁻¹ := inv_nonneg.mpr (abs_nonneg _)
    have hℓ₁ : ℓ⁻¹ ≤ 1 := hℓ.2
    rw [show |-ℓ⁻¹| = ℓ⁻¹ by rw [abs_neg,abs_of_nonneg hℓ₀]]
    calc
      _ = ℓ⁻¹ * (CF*CL*CP*E₀*ℓ^p₀*ε) := by field_simp [hεp.ne']
      _ ≤ 1 * (CF*CL*CP*E₀*ℓ^p₀*ε) := mul_le_mul_of_nonneg_right hℓ₁ (by positivity)
      _ ≤ bF ε := by
        dsimp [bF,BF₀,ℓ]
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hεp.le
  obtain ⟨u,hu,huB⟩ := hForced ⟨hF.smooth,hFPer⟩
    ((hF.of_le_order (le_max_left _ _)).mono (hFsmall.1.trans (min_le_left _ _)))
  obtain ⟨huₛ,huΔ⟩ := huB s (hFsmall.1.trans (min_le_right _ _))
    (hF.of_le_order ((le_max_left _ _).trans (le_max_right _ _)))
  have huₛ' := huₛ.mono hNew.1
  have huGraph : IsGraphFamily L r₀ (Icc 0 T₀) u := small_graph_of_jet hT₀ hu.shape
    ((min_le_right _ _).trans_lt (by linarith [hr₀.1] : r₀/2 < r₀))
    (huₛ'.of_le_order (by omega : 3 ≤ s))
  have hu₀ₛ := (hu₀B s).mono hNew.2
  have hηB : JetBound s (Slab T₀) (uncurry (u-u₀)) (η ε) := by
    refine huΔ.mono ?_
    calc
      Cs s*bF ε ≤ (1+Cs s)*bF ε := mul_le_mul_of_nonneg_right (by linarith) (by unfold bF; positivity)
      _ = η ε := by dsimp [bF,η,Bη]; ring
  have hηp : 0 < η ε := by unfold η; positivity
  have huEq : u₀+(u-u₀) = u := by abel
  obtain ⟨gg,ll,hChart,hTube,hγ,h₁,h₂⟩ :=
    hInterp (k := k+7) (h := u-u₀) ⟨hℓ.1.le,hℓ.2⟩ hco hηp hFsmall.2
      hu₀Interp (by rw [huEq]; exact ChartForcing.graph_small_mono huGraph hr₀I)
      (hu₀ₛ.of_le_order (by omega)) (hηB.of_le_order (by omega))
  have hσ : η ε ∈ Icc 0 (η ε) := ⟨hηp.le,le_rfl⟩
  let gᵤ (s t : ℝ) := gg s (CurveStep.endpoint (η ε) t)
  let lamᵤ (t : ℝ) := ll (CurveStep.endpoint (η ε) t)
  have hEnd (s t : ℝ) : interpolate (η ε) u₀ (u-u₀) s (CurveStep.endpoint (η ε) t) = u s t := by
    change u₀ s t + (η ε/η ε) • (u-u₀) s t = u s t
    rw [div_self hηp.ne',one_smul]
    exact congrFun (congrFun huEq s) t
  have hgᵤ : IsChartFamily L ρ₁ (Icc 0 T₀) b u gᵤ lamᵤ := by
    have H := chart_slice hσ hChart
    change IsChartFamily L ρ₁ (Icc 0 T₀) b
      (fun s t ↦ interpolate (η ε) u₀ (u-u₀) s (CurveStep.endpoint (η ε) t)) gᵤ lamᵤ at H
    simpa only [funext fun s ↦ funext (hEnd s)] using H
  obtain ⟨n,Φ,β,hTube',hΦ,hΦB,hRate⟩ := hPhase hηp hρ₀ hC₀ hTube
    (boundedFamily_order hγ (by omega)) (boundedFamily_order h₁ (by omega))
    (boundedFamily_order h₂ (by omega))
  let Z := chartGeometry L (fun v : Parameter ↦ b v.1) (interpolate (η ε) u₀ (u-u₀)) gg ll
  let γ (s : ℝ) (v : Parameter) := (Z s v).1
  let v₁ (s : ℝ) (v : Parameter) := (Z s v).2.1.1
  let v₂ (s : ℝ) (v : Parameter) := (Z s v).2.1.2
  let e₁ (s : ℝ) (v : Parameter) := (turnFrame L n (v₁ · v) (v₂ · v)).1 s
  let e₂ (s : ℝ) (v : Parameter) := (turnFrame L n (v₁ · v) (v₂ · v)).2 s
  let K := (univ : Set Unit) ×ˢ Icc 0 (η ε)
  let A₁ := endpointParam (P := Unit) (η ε)
  let γ₁ (s : ℝ) (v : ℝ × Unit) := γ s (A₁ v)
  let e₁₁ (s : ℝ) (v : ℝ × Unit) := e₁ s (A₁ v)
  let e₂₁ (s : ℝ) (v : ℝ × Unit) := e₂ s (A₁ v)
  let l₁ := ll ∘ A₁
  let Φ₁ (s : ℝ) (v : ℝ × Unit) (y : ℝ²) := Φ s (A₁ v) y
  let β₁ (s : ℝ) (v : ℝ × Unit) := β s (A₁ v)
  have hcK : Convex ℝ K := convex_univ.prod (convex_Icc 0 (η ε))
  have huK : UniqueDiffOn ℝ K := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hηp)
  have hsK : IsStageScale G₀ ε Rₜ (params T₀ (η ε)) :=
    ⟨params_convex T₀ (η ε),params_unique hT₀ hηp,hsU.scales⟩
  have hRadius₁ : ε*R₁ ≤ d₁ := hRadius.symm ▸ hδ₁'
  obtain ⟨op,hSample,hOp,_,_,hBg,_,hRem⟩ :=
    hIn₁ (K := K) (R := Rₜ) (R₁ := R₁) (G := G₀) hT₀ hcK huK hεhalf hGlog hRR₁ hRadius₁ hsK
      (IsTubeFamily.of_le hTube' (le_max_left _ _))
      (fun f hf ↦ by simpa only [timeRate_one] using
        boundedFamily_order (hRate f hf) (show k₁ ≤ k from le_max_left _ _)) hΦ (fun i hi ↦ hΦB i (hi.trans (le_max_left _ _)))
  let κ := innerExponent w ε Rₜ Φ β
  let Ξ := cutProfile Rₜ (innerCorrection hw L ε R₁ ll γ e₁ e₂)
  have hTube₁ := tube_endpoint hT₀ hηp hσ hTube'
  have hVel₁ := slow_endpoint_velocities hT₀ hηp hσ (show k₂ ≤ k from le_max_right _ _)
    hTube'.curve.smooth hTube'.fst.smooth hTube'.snd.smooth hRate
  have hPhiSlice (σ : ℝ) (hσ' : σ ∈ Icc 0 (η ε)) (i : ℕ) (hi : i ≤ k) :=
    phase_endpoint hT₀ hηp hσ' hΦ (hΦB i hi)
  obtain ⟨op₁,hSample₁,hOp₁,hZero₁,hSmall₁,hBg₁,hPer₁,hRem₁⟩ :=
    hIn₂ (R := Rₜ) (R₁ := R₁) (G := G₀) hT₀ convex_univ uniqueDiffOn_univ hεhalf hGlog hRR₁ hRadius₀ hsU
      (IsTubeFamily.of_le hTube₁ (le_max_right _ _))
      hVel₁
      (hPhiSlice (η ε) hσ 0 (Nat.zero_le _)).1 (fun i hi ↦ (hPhiSlice (η ε) hσ i (hi.trans (le_max_right _ _))).2)
  let κ₁ := innerExponent w ε Rₜ Φ₁ β₁
  let Ξ₁ := cutProfile Rₜ (innerCorrection hw L ε R₁ l₁ γ₁ e₁₁ e₂₁)
  let eNew := slowRemainder w ε R₁ L T₀ univ op₁ l₁ γ₁ e₁₁ e₂₁ κ₁ Ξ₁
  have hShape₁ (s t : ℝ) : Z s (CurveStep.endpoint (η ε) t) = chartGeometry L b u gᵤ lamᵤ s t := by
    simp only [Z,chartGeometry,gᵤ,lamᵤ,hEnd]
  have hGeom₁ (s t : ℝ) :
      (γ₁ s (t,()),e₁₁ s (t,()),e₂₁ s (t,())) = turnedGeometry L n b u gᵤ lamᵤ s t :=
    turned_snapshot (n := n) (fun s ↦ hShape₁ s t) s
  obtain ⟨θ,hθ⟩ := hVelocity (w := w) (R₁ := R₁) hT₀ hεp hεone hbε hu
    (ChartForcing.graph_small_mono huGraph hr₀V) hgᵤ
  have hn : |turnFrequency L n| ≤ D :=
    slice_turn_bound hT₀ hηp (IsTubeFamily.of_le hTube (by omega)) (IsTubeFamily.of_le hTube' (by omega))
  have hDelta₁ := hDelta' (h := u-u₀) hT₀ ⟨hℓ.1.le,hℓ.2⟩ hco hηp.le hFsmall.2 hF.nonneg hn hNbg'
    (ChartForcing.graph_small_mono hu₀Graph hr₀D)
    (by rw [huEq]; exact ChartForcing.graph_small_mono huGraph hr₀D)
    (family_of_jet ((hu₀ₛ.of_le_order (by omega : m'+9 ≤ s)).mono hN))
    (family_of_jet (hηB.of_le_order (by omega : m'+9 ≤ s)))
    hChart₀' (by rw [huEq]; exact hgᵤ) hFPer (family_of_jet (hF.of_le_order (by omega : m'+9 ≤ f)))
    (fun t ht ↦ (hθLift t ht).1) (fun t ht ↦ by simpa only [huEq] using (hθ t ht).1)
  have hOldZero : (0:ℝ) ∈ Icc 0 (η ε) := ⟨le_rfl,hηp.le⟩
  let Aold := endpointParam (P := Unit) 0
  let lOld := ll ∘ Aold
  let γOld (s : ℝ) (v : ℝ × Unit) := γ s (Aold v)
  let e₁Old (s : ℝ) (v : ℝ × Unit) := e₁ s (Aold v)
  let e₂Old (s : ℝ) (v : ℝ × Unit) := e₂ s (Aold v)
  let κOld (v : ℝ × (ℝ × Unit)) (y : ℝ²) := κ (TubeComparison.endpoint 0 v) y
  let ΞOld (v : ℝ × (ℝ × Unit)) (y : ℝ²) := Ξ (TubeComparison.endpoint 0 v) y
  have hVelOld := slow_endpoint_velocities hT₀ hηp hOldZero (show k₂ ≤ k from le_max_right _ _)
    hTube'.curve.smooth hTube'.fst.smooth hTube'.snd.smooth hRate
  obtain ⟨opOld,hSampleOld,hOpOld,_,_,_,_,_⟩ :=
    hIn₂ (R := Rₜ) (R₁ := R₁) (G := G₀) hT₀ convex_univ uniqueDiffOn_univ hεhalf hGlog hRR₁ hRadius₀ hsU
      (IsTubeFamily.of_le (tube_endpoint hT₀ hηp hOldZero hTube') (le_max_right _ _))
      hVelOld
      (hPhiSlice 0 hOldZero 0 (Nat.zero_le _)).1 (fun i hi ↦ (hPhiSlice 0 hOldZero i (hi.trans (le_max_right _ _))).2)
  let eOld := slowRemainder w ε R₁ L T₀ univ opOld lOld γOld e₁Old e₂Old κOld ΞOld
  have hChange : IsFieldSymbol w m' (CI*(η ε)*(C₁'*G₀^p₁*ε^2)) (-2) 0 (uSet S₀) Rₜ (eNew-eOld) :=
    hCI (ε := ε) (L := L) (R₁ := R₁) (κ := κ) (Ξ := Ξ) hT₀ hηp (by linarith)
      hTube'.curve.smooth hOp hOpOld hOp₁
      hBg.smooth (background_smooth hw hBg) (field_mono hRem (by omega : m'+1 ≤ j+1) le_rfl)
  have shapeOld := old_endpoint_agreement h𝔾 hηp.le (hr₀V.trans hrVρ)
    hNbg' hu₀Graph hu₀.shape.smooth hChart₀' hChart
  have hOldGeom (v : ℝ × Unit) (hv : v ∈ S₀) :
      l₀' v = lOld v ∧ (γ₀' · v) = (γOld · v) ∧
        (fun s ↦ u₁₀ s (A₀ v)) = (fun s ↦ v₁ s (Aold v)) ∧
        (fun s ↦ u₂₀ s (A₀ v)) = (fun s ↦ v₂ s (Aold v)) := by
    obtain ⟨t,⟨⟩⟩ := v
    obtain ⟨hLam,hShape⟩ := shapeOld t hv.1
    have hZ (s : ℝ) : Z₀ s (CurveStep.endpoint 0 t) = Z s (CurveStep.endpoint 0 t) :=
      (hShape₀ s t).trans (hShape s).symm
    exact ⟨hLam.symm,funext fun s ↦ congrArg Prod.fst (hZ s),
      funext fun s ↦ congrArg (fun x : ℝ³ × (ℝ³ × ℝ³) × ℝ ↦ x.2.1.1) (hZ s),
      funext fun s ↦ congrArg (fun x : ℝ³ × (ℝ³ × ℝ³) × ℝ ↦ x.2.1.2) (hZ s)⟩
  have hερ : ε*Rₜ ≤ ρ₀ := ((mul_le_mul_of_nonneg_left hRR₁ hεp.le).trans_eq hRadius).trans hδρ
  have ⟨hn₀,hOldE⟩ := old_slice_remainder hw hεp hL hT₀ hρ₀.1 hm₀ hερ hOldGeom
    (n := n₀) (n' := n) (R₁ := R₁)
    (tube_endpoint hT₀ zero_lt_one hσ₀ (IsTubeFamily.of_le hTube₀ (by omega : 7 ≤ kOld+7)))
    (hΦ₀U 0 (Nat.zero_le _)).1 (hPhiSlice 0 hOldZero 0 (Nat.zero_le _)).1
    (hΦ₀U 0 (Nat.zero_le _)).2 (hPhiSlice 0 hOldZero 0 (Nat.zero_le _)).2 (fun _ hv ↦ hzTube _ hv)
  have hChange' : IsFieldSymbol w m' (CI*(η ε)*(C₁'*G₀^p₁*ε^2)) (-2) 0
      (uSet S₀) Rₜ (eNew-F₀) := by
    refine field_congr hChange (by linarith) (fun v hv y hy ↦ ?_)
    change eNew v y - eOld v y = eNew v y - F₀ v y
    have H := hOldE (x := (v,y)) ⟨hv,hy⟩
    rw [← hSample₀,← hSampleOld] at H
    exact congrArg (fun z : ℂ ↦ eNew v y-z) H
  have hDriftError : JetBound m' (Slab T₀)
      (fun v ↦ physicalDefect w L ε R₁ T₀ n b u gᵤ lamᵤ v - drift₀ v)
      (BD*ℓ^(2*p₀+1)*ε^2) := by
    have H := DefectIncrement.scale_jet (unique hT₀) hDelta₁ (-ℓ)
    have hRate : |-ℓ| * (CD*bF ε*η ε) = BD*ℓ^(2*p₀+1)*ε^2 := by
      rw [abs_neg,abs_of_nonneg (abs_nonneg _),two_mul,pow_add,pow_add,pow_one]
      dsimp [BD,bF,η,ℓ]
      ring
    rw [hRate] at H
    refine H.congr ?_
    intro v hv
    have h := (hθ v.2 hv.2).2 n v.1
    have hW : (b v.2).variation (fun s ↦ (r s v.2).1) (θLift · v.2) v.1 =
        constantSpeedLift L (lam₀ v.2) (fun s ↦ (GOld s v.2).1) (Y · v.2) v.1 :=
      (hθLift v.2 hv.2).2 v.1
    have h₀ : -ℓ • normalComponents
        (fun s ↦ (turnedGeometry L n b u₀ g₀ lam₀ s v.2).2.1)
        (fun s ↦ (turnedGeometry L n b u₀ g₀ lam₀ s v.2).2.2) v.1
        ((b v.2).variation (fun s ↦ (r s v.2).1) (θLift · v.2) v.1) = drift₀ v := by
      rw [← hn₀,hW]
      exact hYComponents v.2 hv.2 v.1 (zero_lt_one.trans_le hl)
    simp only [huEq,smul_sub]
    rw [h,h₀]
  have huDiff : JetBound m' (uSet S₀)
      (fun v ↦ tubeDefect w L ε R₁ T₀ univ l₁ γ₁ e₁₁ e₂₁ v - drift₀ (leave v))
      (BD*ℓ^(2*p₀+1)*ε^2) := by
    refine (hDriftError.affine leave.toContinuousAffineMap (unique hT₀) (uniqueDiffOn_univ.prod (time_unique hT₀))
      (leave_maps T₀) norm_leave).congr ?_
    intro v hv
    exact congrArg (fun x ↦ x - drift₀ (leave v))
      (tubeDefect_physical (w := w) (ε := ε) (R₁ := R₁) hT₀ hTube₁.curve.smooth
        (l := lamᵤ) (fun _ ↦ rfl) hGeom₁ hv)
  have hDrift' := (hDrift.of_le_order (by unfold f; omega : m' ≤ f)).affine leave.toContinuousAffineMap
    (unique hT₀) (uniqueDiffOn_univ.prod (time_unique hT₀)) (leave_maps T₀) norm_leave
  obtain ⟨hF₁,hMoments⟩ := hMoment (p₀ := p₀) (p₁ := p₁) (p₂ := p₂) (q := q)
    hsU hl hεone.le hCP hE₀.le hE₁.le hE₂.le hBη.le hBD
    (by unfold q; omega) (by unfold q; omega) (by unfold q; omega)
    (I := CI) (H := H ε) (op := op₁) (κ := κ₁) (Ξ := Ξ₁) (e₀ := F₀) (e₁ := eNew)
    (a := tubeDefect w L ε R₁ T₀ univ l₁ γ₁ e₁₁ e₂₁)
    (mul_le_mul_of_nonneg_right (by simp only [Bₛ]; linarith [mul_nonneg hCM hE₂.le]) (by positivity))
    (by simpa only [E₀,G₀,mul_pow,mul_assoc] using field_mono hF₀ (by omega : m' ≤ f) le_rfl)
    (by simpa only [E₂,G₀,mul_pow,mul_assoc] using! field_mono hRem₁ (by omega : m' ≤ j) le_rfl)
    (by
      refine field_mono hChange' le_rfl ?_
      simpa only [η,E₁,G₀,mul_pow,mul_assoc] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self CI) hηp.le) (by positivity : 0 ≤ E₁*ℓ^p₁*ε^2))
    hDrift' huDiff (fun v hv ↦ by
      obtain ⟨s,t,⟨⟩⟩ := v
      exact (congrArg (fun F ↦ cancelDrift w ε Rₜ (F (s,t))) hEF).symm)
    (fun v _ y _ ↦ by simp only [eNew,slowRemainder,sub_add_cancel,S₀])
  obtain ⟨h₀H,h₂H,hHG,h₀G,hηG,hrG⟩ := final_log_budgets (a := p₂) (b := p₀) (d := qB) (p := p)
    (C := C) (H := Bₛ) hl hεp.le
    (zero_le_one.trans hLₛ) hE₂.le hBη.le hDB.le hBF₀.le hBₛ.le
    (by simp only [Bₛ]; linarith [mul_nonneg hCM (by positivity : 0 ≤ E₂+CP*E₀+BD),
      mul_nonneg hCM (by positivity : 0 ≤ |CI| * Bη*E₁+BD),mul_nonneg hCM hE₂.le])
    (by simp only [Bₛ]; linarith [mul_nonneg hCM (by positivity : 0 ≤ E₂+CP*E₀+BD),
      mul_nonneg hCM (by positivity : 0 ≤ |CI| * Bη*E₁+BD),mul_nonneg hCM hE₂.le])
    (by simp only [C]; linarith [show 0 ≤ DB*Bₛ^qB by positivity])
    (by simp only [C]; linarith [show 0 ≤ DB*Bₛ^qB by positivity])
    (by simp only [C]; linarith [show 0 ≤ DB*Bₛ^qB by positivity])
    (by simp only [C]; linarith) (show 1 ≤ q from le_max_left _ _)
    (by unfold q; omega) (show 1 ≤ p from le_max_left _ _) (by unfold p; omega) (by unfold p; omega)
  rw [← show C₂'*G₀^p₂ = E₂*ℓ^p₂ by dsimp [E₂,G₀]; rw [mul_pow,mul_assoc]] at h₂H
  have hScaleH : IsStageScale (H ε) ε Rₜ S₀ := stageScale_of_larger hsU h₀H hHsmall'
  obtain ⟨Θ,hΘ₀,hΘP,hΘS,hΘB,hBgFinal,hFinal⟩ :=
    finish_seed_tube hw hL hT₀ hm₀ (J := J) (κ := κ₁) (Ξ := Ξ₁) (D := DB) (p := qB)
      (γ := γ₁) (e₁ := e₁₁) (e₂ := e₂₁) (IsTubeFamily.of_le hTube₁ (by omega : m+3 ≤ k))
      ((mul_le_mul_of_nonneg_left hRR₁ hεp.le).trans (hRadius₀.trans hd₀R)) hRₜ hOp₁ hScaleH hHG
      (fun hScale ↦ hBatch hScale hGate' (small_operator_mono (by omega : m' ≤ j) h₂H hεp.le hSmall₁)
        hZero₁ (small_background_mono (by omega : m' ≤ j) h₂H hεp.le hBg₁) hPer₁ hF₁ hMoments)
  let Φᵤ (s t : ℝ) (y : ℝ²) := Φ₁ s (t,()) y
  let βᵤ (s t : ℝ) := β₁ s (t,())
  let S : StageSetting := ⟨ε,T₀/(ε*ℓ/√2),ϱ,δ,u,r,gᵤ,lamᵤ,n⟩
  have hSetting : IsStageSetting L T₀ r₀ ρ₁ (fun _ ↦ 1) b m (G ε) S :=
    ⟨⟨hεp,hε₁,ht,htc,hϱ.1,hϱδ⟩,⟨hG₀.trans h₀G,hGlog.trans h₀G,hεT.trans h₀G,
      hlogT.trans h₀G,hlogR.trans h₀G,hϱG.trans (mul_le_mul_of_nonneg_right h₀G hϱ.1.le),hGsmall'⟩,
      ⟨huGraph,hgᵤ⟩,
      family_of_jet ((huₛ'.of_le_order (by omega : 60 ≤ s)).mono (min_le_right _ _)),
      family_of_jet ((huₛ'.of_le_order (by omega : m ≤ s)).mono (min_le_left _ _)),
      family_of_jet ((hF.of_le_order (by omega : m ≤ f)).mono hrG),hFPer⟩
  have hPhaseFinal (i : ℕ) (hi : i ≤ m) :=
    phase_leave hT₀ (hPhiSlice (η ε) hσ i (by omega)).1
      (hPhiSlice (η ε) hσ i (by omega)).2 hGeom₁
  have hFrameFinal : IsTubeFamily L m M m₀ (Icc 0 T₀) lamᵤ
      (fun s t ↦ (turnedGeometry L n b u gᵤ lamᵤ s t).1)
      (fun s t ↦ (turnedGeometry L n b u gᵤ lamᵤ s t).2.1)
      (fun s t ↦ (turnedGeometry L n b u gᵤ lamᵤ s t).2.2) :=
    tube_leave hT₀ (IsTubeFamily.of_le hTube₁ (by omega)) hGeom₁
  refine ⟨u,u₀,r,gᵤ,g₀,lamᵤ,lam₀,n,Φᵤ,βᵤ,Θ,hSetting,hu.defect gᵤ lamᵤ,fun s ↦ ⟨hu₀.initial s,hu.initial s⟩,
    hu₀Graph,hChart₀',hu₀.defect g₀ lam₀,?_ ,hFrameFinal,?_ ,?_ ,hΘ₀,hΘP,hΘS,hΘB,?_⟩
  · exact family_of_jet ((hηB.of_le_order (by omega : m ≤ s)).mono (by simpa only [mul_comm ε] using hηG))
  · exact (hPhaseFinal 0 (Nat.zero_le _)).1
  · exact fun i hi ↦ (hPhaseFinal i hi).2
  · let G' (s t : ℝ) := (γ₁ s (t,()),e₁₁ s (t,()),e₂₁ s (t,()))
    have hG' : G' = turnedGeometry L n b u gᵤ lamᵤ := funext fun s ↦ funext (hGeom₁ s)
    have hl₁ : (fun t ↦ l₁ (t,())) = lamᵤ := rfl
    rw [← hG']
    simpa only [G',κ₁,Ξ₁,physical_exponent_eq,physical_exponent_apply,physical_correction_eq,hl₁,Φᵤ,βᵤ,S,StageSetting.R,Rₜ,R₁]
      using! (And.intro hBgFinal hFinal)
end GPFilament
