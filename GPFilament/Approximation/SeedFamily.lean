/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.SeedCurveFamily
public import GPFilament.Approximation.SeedFamilyWave
public import GPFilament.Approximation.SeedFamilySource
public import GPFilament.Approximation.SeedFamilyBase
import GPFilament.Approximation.SeedBudget
import GPFilament.Approximation.InnerResidualUpdate
import GPFilament.Approximation.CycleFamilyFinish
import GPFilament.Approximation.InitialGraphFamilyScale

/-! # The initial stage of the iteration for a family of curves -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Matrix Topology

namespace GPFilament

open ProfileUpdate PhaseKernel SymbolCalculus TubeComparison TubeStep CycleFamily SeedFamily ModulationTime

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation:74 v:74 " ×ₑ " v':75 => WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp v')

set_option maxHeartbeats 4500000 in
/-- A11: `second_stage_family` for initial graphs in a neighbourhood of fixed size. -/
theorem second_stage_family_scaled {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀) {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T₀ R 𝔞 δ 𝔠 b) (hflow : ∀ t ∈ Icc 0 T₀, ∀ s, (b t).c' s = deriv (b t).c s ×ₑ deriv (deriv (b t).c) s)
    (hc₀ : ∀ r ≥ 1, |coreConstant w r| ≤ c₀) :
    ∃ r₁ > 0, ∀ r₀ ∈ Ioc 0 r₁, ∃ (k_g : ℕ) (a_g : ℝ), 0 < a_g ∧
      ∀ Mg : ℕ → ℝ, ∃ N : ℕ → ℝ, ∃ ρₘ > 0, ∀ ρ₀ ∈ Ioc 0 ρₘ, ∃ C₁ : ℕ → ℝ, ∀ C₀ : ℕ → ℝ, (∀ n, C₁ n ≤ C₀ n) →
      ∃ d > 0, ∀ δ ∈ Ioc 0 d, ∀ ϱ ∈ Ioc 0 (4 / 5 * δ), ∀ m : ℕ, ∃ (k : ℕ) (C : ℝ), ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
        ∀ {V' : Set P} {g' : ℝ → P → ℝ² × ℝ} {σ paramScale : ℝ},
          IsOpen V' → Convex ℝ V' → V'.Nonempty → σ ∈ Ioc 0 1 → paramScale ∈ Ioc 0 1 → σ * paramScale ≤ ε →
          IsSmallInitialGraph L k_g a_g σ Mg V' g' →
          let V : Set P := {p | paramScale • p ∈ V'}
          let g : ℝ → P → ℝ² × ℝ := fun s p ↦ g' s (paramScale • p)
          ∃ (S : SettingFamily P) (X : StageFamily P) (u₀ : ℝ → ℝ × P → ℝ² × ℝ) (g₀ : ℝ → ℝ × P → ℝ) (lam₀ : ℝ × P → ℝ),
            let G : ℝ := C * |Real.log ε| ^ k
            let K : Set (ℝ × P) := Icc 0 T₀ ×ˢ V
            S.ε = ε ∧ S.ϱ = ϱ ∧ S.δ = δ ∧ IsSettingFamily V L T₀ r₀ ρ₁ N b m G S ∧ HasSlowVariation V T₀ m (ε * G) S.u ∧ IsStageFamily hw V L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m G (ε ^ (5 / 4 : ℝ)) X ∧ X.α = 0 ∧ X.β = 0 ∧
            (∃ Θ₀ : ℝ × (ℝ × P) → ℝ² → ℂ, (∀ s, ∀ τ ∈ Icc 0 S.T, ∀ p ∈ V, ∀ y, X.Θ (s, (τ, p)) y = Θ₀ (s, (S.c * τ, p)) y) ∧ IsFieldSymbol w m (ε ^ 2 * G) 0 0 (univ ×ˢ K) S.R Θ₀) ∧
            (∀ p ∈ V, ∀ s, u₀ s (0, p) = g s p ∧ S.u s (0, p) = g s p) ∧ IsGraphFamily L r₀ K u₀ ∧ IsChartFamily L ρ₁ K (fun v ↦ b v.1) u₀ g₀ lam₀ ∧ (∀ j, IsBoundedFamily j N K u₀ ∧ HasSlowVariation V T₀ j (ε * N j) u₀) ∧
            (∀ p ∈ V, ∀ s, ∀ t ∈ Icc 0 T₀, chartDefect L 1 |Real.log ε|⁻¹ (coreConstant w (δ / ε)) T₀ 𝔾 b (fun s t ↦ u₀ s (t, p)) (fun s t ↦ g₀ s (t, p)) (fun t ↦ lam₀ (t, p)) 0 s t = 0) ∧
            IsBoundedFamily m (fun _ ↦ G * ε) K (S.u - u₀) := by
  classical
  have hL : 0 < L := Fact.out
  obtain ⟨r₁,hr₁,hCurve⟩ := seed_curve_family_scaled (P := P) hw hT₀ h𝔾 hb hflow hc₀
  refine ⟨r₁,hr₁,?_⟩
  intro r₀ hr₀
  obtain ⟨k_g,a_g,ha_g,hCurve⟩ := hCurve r₀ hr₀
  refine ⟨k_g,a_g,ha_g,?_⟩
  intro Mg
  let MgNonneg j := max 0 (Mg j)
  obtain ⟨N,m₀,hm₀,M,ρₘ,hρₘ,hCurve⟩ := hCurve MgNonneg
  obtain ⟨dF,hdF,hField⟩ := stage_family_global_field (P := P) hw hL hm₀ M
  obtain ⟨dS,hdS,hSource⟩ := slow_family_source_bounds (P := P) hw hL hm₀ M
  obtain ⟨dW,hdW,hWave⟩ := seed_wave_family (P := P) hL hm₀ M
  refine ⟨N,ρₘ,hρₘ,?_⟩
  intro ρ₀ hρ₀
  obtain ⟨C₁,hCurve⟩ := hCurve ρ₀ hρ₀
  refine ⟨C₁,?_⟩
  intro C₀ hC₀
  obtain ⟨dC,hdC,hCurve⟩ := hCurve C₀ hC₀
  let d := min (1/2) (min ρ₀ (min dC (min dF (min dS dW))))
  have hd : 0 < d := lt_min (by norm_num) (lt_min hρ₀.1 (lt_min hdC (lt_min hdF (lt_min hdS hdW))))
  have hd₁ : d ≤ 1/2 := by dsimp [d]; simp
  have hdρ : d ≤ ρ₀ := by dsimp [d]; simp
  have hdC' : d ≤ dC := by dsimp [d]; simp
  have hdF' : d ≤ dF := by dsimp [d]; simp
  have hdS' : d ≤ dS := by dsimp [d]; simp
  have hdW' : d ≤ dW := by dsimp [d]; simp
  refine ⟨d,hd,?_⟩
  intro δ hδ ϱ hϱ m
  have hϱδ : ϱ ≤ δ := hϱ.2.trans (by linarith [hδ.1])
  obtain ⟨n,n₀,pW,CW,_,hWave⟩ := hWave ϱ ⟨hϱ.1,(hϱδ.trans hδ.2).trans hdW'⟩ m m
  let J := m+n₀+5
  have hJ : 3 ≤ J := by dsimp [J]; omega
  obtain ⟨k,pS,CS,hCS,hSource⟩ := hSource (m+n₀) J (by dsimp [J]; omega)
  let order := max m (max n (k+3))
  have hm : m ≤ order := le_max_left _ _
  have hn : n ≤ order := (le_max_left _ _).trans (le_max_right _ _)
  have hk : k+3 ≤ order := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨pₛ,Cₛ,εₛ,hεₛ,hCurve⟩ := hCurve δ ⟨hδ.1,hδ.2.trans hdC'⟩ ϱ hϱ J order (by omega)
  have hCs : 0 ≤ Cₛ := by
    let εz := min (εₛ/2) 1
    have hez : 0 < εz := lt_min (half_pos hεₛ) one_pos
    have hg : IsSmallInitialGraph L k_g a_g εz MgNonneg
        (univ : Set P) (0 : ℝ → P → ℝ² × ℝ) :=
      ⟨fun p hp ↦ ⟨fun _ ↦ rfl,fun _ ↦ rfl⟩,
        CurveStep.finite_family_mono (SeedCurve.familyBound_zero _ _) le_rfl (fun _ _ ↦ ha_g.le),
        fun j ↦ CurveStep.finite_family_mono (SeedCurve.familyBound_zero _ _) le_rfl
          (fun _ _ ↦ mul_nonneg (le_max_left 0 (Mg j)) hez.le)⟩
    obtain ⟨u,u₀,r,gᵤ,g₀,lamᵤ,lam₀,i,Φ,βₐ,Θ,h⟩ :=
      hCurve εz ⟨hez,(min_le_left _ _).trans_lt (half_lt_self hεₛ)⟩ (paramScale := 1) isOpen_univ convex_univ
        univ_nonempty ⟨hez,min_le_right _ _⟩ ⟨one_pos,le_rfl⟩ (by rw [mul_one]) hg
    have H := (h.1.member 0 (by simp)).logs.1
    by_contra! hC
    exact (not_le_of_gt (zero_lt_one.trans_le H)) (mul_nonpos_of_nonpos_of_nonneg hC.le (by positivity))
  obtain ⟨CC,hCC,hCore⟩ := CycleFamily.cut_core_error (P := P) (w := w) m J
  obtain ⟨CI,hCI,hImag⟩ := CycleFamily.imag_cut_error (P := P) hw m J hJ
  obtain ⟨p,C,η,hη,hBudgets⟩ := Seed.seed_budgets (pₛ := pₛ) (psrc := pS) (pwave := pW)
    (Cwave := CW) hCs hCS hCC hCI hεₛ
  refine ⟨p,C,η,hη.1,?_⟩
  intro ε hε V' g' σ paramScale ho' hv' hnon' hσ hParam hσε hGraph V g
  have he : 0 < ε := hε.1
  have ho : IsOpen V := isOpen_parameter_dilation ho' paramScale
  have hv : Convex ℝ V := convex_parameter_dilation hv' paramScale
  have hnon : V.Nonempty := nonempty_parameter_dilation hnon' hParam.1.ne'
  have hGraph' : IsSmallInitialGraph L k_g a_g σ MgNonneg V' g' :=
    ⟨hGraph.shape,hGraph.small,fun j ↦ CurveStep.finite_family_mono (hGraph.bound j) le_rfl
      (fun _ _ ↦ mul_le_mul_of_nonneg_right (le_max_right _ _) hσ.1.le)⟩
  obtain ⟨u,u₀,r,gᵤ,g₀,lamᵤ,lam₀,i,Φ,βₐ,Θ,hSetting,hSlow,hStart,hDef,hGraph₀,hChart,hBounds,hClose,
    hTube,hPhase,hPhaseB,hΘ₀,hΘP,hΘcut,hΘB,hBg,hError⟩ :=
    hCurve ε ⟨he,hε.2.trans_le hη.2⟩ ho' hv' hnon' hσ hParam hσε hGraph'
  let S : SettingFamily P := ⟨ε,T₀/(ε*|Real.log ε|/√2),ϱ,δ,u,r,gᵤ,lamᵤ,i⟩
  let Y := SeedFamily.draft S Θ
  let G₀ := Cₛ*|Real.log ε|^pₛ
  let G := C*|Real.log ε|^p
  let A := ε^(5/4:ℝ)
  let K := Icc 0 T₀ ×ˢ V
  let K' := Icc 0 S.T ×ˢ V
  let Z := turnedGeometry L S.n (fun v : ℝ × P ↦ b v.1) u gᵤ lamᵤ
  let γ : ℝ → ℝ × P → ℝ³ := fun s t ↦ (Z s t).1
  let e₁ : ℝ → ℝ × P → ℝ³ := fun s t ↦ (Z s t).2.1
  let e₂ : ℝ → ℝ × P → ℝ³ := fun s t ↦ (Z s t).2.2
  let κ := innerExponent w ε S.R Φ βₐ
  let Ξ : Family (ℝ × P) := fun v y ↦
    cutProfile S.R (innerCorrection hw L ε (δ/ε) lamᵤ γ e₁ e₂) v y + Θ v y
  let X₀ (v : ℝ × (ℝ × P)) (y : ℝ²) := tubePoint (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 (ε • y)
  change IsSettingFamily V L T₀ r₀ ρ₁ N b order G₀ S at hSetting
  obtain ⟨p₀,hp₀⟩ := hnon
  have hS := hSetting.member p₀ hp₀
  obtain ⟨D,hGD,hVD,hLogVD,hGG,hCoreG,hImagG,hWaveG,hWaveSmall,hεG⟩ := hBudgets ε hε
  have hG₀ : 0 ≤ G₀ := zero_le_one.trans hS.logs.1
  have hG : 0 ≤ G := hG₀.trans hGG
  have hD₁ : 1 ≤ D := hS.logs.1.trans hGD
  have hD : 0 ≤ D := zero_le_one.trans hD₁
  have hT : 0 < S.T := hS.scale.2.2.1
  have ht : S.c*S.T = T₀ := hS.scale.2.2.2.1
  have hε₂ : ε ≤ 1/2 := hS.scale.2.1.trans (by norm_num)
  have hε₁ : ε < 1 := hε₂.trans_lt (by norm_num)
  have hc : 0 < S.c := FarResidual.scale_pos he hε₁
  have hc₁ : S.c ≤ 1 := CycleWave.scale_le_one he hε₁
  have hclog : S.c ≤ ε*|Real.log ε| := CycleWave.scale_le he le_rfl
  have hεG₀ : ε*G₀ ≤ 1/16 := (mul_le_mul_of_nonneg_left hGG he.le).trans hεG
  obtain ⟨hScale,heRd,_⟩ := TubeStep.stage_scales hS hδ.2 hd₁ hεG₀
  have hKu : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc hT₀).prod ho.uniqueDiffOn
  have hK'u : UniqueDiffOn ℝ K' := (uniqueDiffOn_Icc hT).prod ho.uniqueDiffOn
  have hSlowScale : IsStageScale G₀ ε S.R K := ⟨(convex_Icc 0 T₀).prod hv,hKu,hScale.scales⟩
  have hR : 20 ≤ S.R := hScale.scales.2.2.2.1
  have heR : ε*S.R = 5*ϱ/4 := by
    change ε*(5*ϱ/(4*ε)) = _
    field_simp [he.ne']
  change ε*S.R ≤ d at heRd
  have hεR : ε*(1+S.R) ≤ 1 := by rw [mul_add,mul_one]; linarith [heRd.trans hd₁]
  let τ := (timeMap (P := P) S.c).toContinuousAffineMap
  have hτ : ‖τ.contLinear‖ ≤ 1 := timeMap_norm (P := P) hc.le hc₁
  have hMap : MapsTo τ K' K := timeMap_maps hc ht
  have hMapA := timeMap_maps_axial (V := V) hc ht
  let Φ' (s : ℝ) (v : ℝ × P) (y : ℝ²) := Φ s (τ v) y
  let β' (s : ℝ) (v : ℝ × P) := βₐ s (τ v)
  have hTime (v : ℝ × P) : τ v = (S.c*v.1,v.2) := by
    obtain ⟨t,p⟩ := v
    rfl
  have hGeo (s : ℝ) (v : ℝ × P) : familyGeometry L b S Y s v = Z s (τ v) := by
    obtain ⟨t,p⟩ := v
    rfl
  have hGeo₀ (s : ℝ) (v : ℝ × P) :
      (chartGeometry L (fun v : ℝ × P ↦ b v.1) S.u S.gᵤ S.lamᵤ s v).1 = γ s v := rfl
  have hγeq : (fun s v ↦ (familyGeometry L b S Y s v).1) = fun s v ↦ γ s (τ v) :=
    funext fun s ↦ funext fun v ↦ congrArg Prod.fst (hGeo s v)
  have h₁eq : (fun s v ↦ (familyGeometry L b S Y s v).2.1) = fun s v ↦ e₁ s (τ v) :=
    funext fun s ↦ funext fun v ↦ congrArg (fun z : ℝ³ × ℝ³ × ℝ³ ↦ z.2.1) (hGeo s v)
  have h₂eq : (fun s v ↦ (familyGeometry L b S Y s v).2.2) = fun s v ↦ e₂ s (τ v) :=
    funext fun s ↦ funext fun v ↦ congrArg (fun z : ℝ³ × ℝ³ × ℝ³ ↦ z.2.2) (hGeo s v)
  have hlam : Y.lam = lamᵤ ∘ τ := funext fun v ↦ congrArg lamᵤ (hTime v).symm
  change IsRelativePhase L ρ₀ K γ e₁ e₂ Φ βₐ at hPhase
  change (∀ l ≤ order, IsPhaseBounded L ρ₀ l (C₀ l) K lamᵤ γ e₁ e₂ Φ βₐ) at hPhaseB
  change IsTubeFamily L order M m₀ K lamᵤ γ e₁ e₂ at hTube
  have hFastPhase (j : ℕ) (hj : j ≤ order) : IsFamilyPhase V L ρ₀ b C₀ S j Y Φ' β' := by
    have H (l : ℕ) (hl : l ≤ order) := phase_affine τ hτ hMap hKu hK'u hPhase (hPhaseB l hl)
    simp only [IsFamilyPhase,hγeq,h₁eq,h₂eq,hlam]
    exact ⟨(H 0 (Nat.zero_le _)).1,fun l hl ↦ (H l (hl.trans hj)).2⟩
  have hFastTube : IsTubeFamily L 3 M m₀ K' Y.lam
      (fun s v ↦ (familyGeometry L b S Y s v).1) (fun s v ↦ (familyGeometry L b S Y s v).2.1)
      (fun s v ↦ (familyGeometry L b S Y s v).2.2) := by
    rw [hγeq,h₁eq,h₂eq,hlam]
    exact StageSlow.tube_pull τ hτ hMap hKu hK'u
      (IsTubeFamily.of_le hTube (by omega : 3 ≤ order))
  have hκ (v : ℝ × (ℝ × P)) (y : ℝ²) :
      CycleFamily.exponent w L b S Y Φ' β' v y = κ (paramAffine τ v) y := by
    obtain ⟨s,t,p⟩ := v
    change κ (paramAffine τ (s,t,p)) y + (Complex.I * (0 : ℂ) - 0) = _
    simp
  have hΞ (v : ℝ × (ℝ × P)) :
      CycleFamily.correction hw L b S Y v = Ξ (paramAffine τ v) := by
    obtain ⟨s,t,p⟩ := v
    rfl
  have hPoint (v : ℝ × (ℝ × P)) (y : ℝ²) :
      CycleFamily.point L b S Y v y = X₀ (paramAffine τ v) y := by
    obtain ⟨s,t,p⟩ := v
    rfl
  have hBgFast : IsSmallBackground w order G₀ ε K'
      S.R (CycleFamily.exponent w L b S Y Φ' β') (CycleFamily.correction hw L b S Y) := by
    rw [funext fun v ↦ funext (hκ v),funext hΞ]
    exact background_affine τ hτ hMap hKu hK'u hBg
  have hγClose (s : ℝ) (v : ℝ × P) (_ : v ∈ K') :
      ‖(familyGeometry L b S Y s v).1 - γ s (S.c*v.1,v.2)‖ ≤ ϱ/32 := by
    rw [hGeo,hTime]
    change ‖γ s (S.c*v.1,v.2) - γ s (S.c*v.1,v.2)‖ ≤ _
    rw [sub_self,norm_zero]
    exact div_nonneg hϱ.1.le (by norm_num)
  have hOuter : IsSmoothSlabFamily V S.T Y.α ∧ IsSmoothSlabFamily V S.T Y.β :=
    ⟨contDiffOn_const,contDiffOn_const⟩
  obtain ⟨U',χ,hU,hχ,hzero,hIn,hCut,hExt⟩ := hField (S := S) (Y := Y) (Γ := γ) (k := order)
    ho hv hT hc he hϱ.1 hR (heRd.trans hdF') (heRd.trans hdρ) hFastTube hγClose
    (hFastPhase 0 (Nat.zero_le _)) (fun v _ y hy ↦ hΘcut (paramAffine τ v) y hy)
    (fun s v _ y ↦ hΘP s (τ v) y) hOuter.1 hOuter.2 hBgFast
  have hInSlow (v : ℝ × (ℝ × P)) (hv : v ∈ uSet K) (y : ℝ²) (hy : y ∈ ball 0 S.R) :
      U' v.2.2 (X₀ v y) v.2.1 = Complex.exp (κ v y)*innerFactor w (Ξ v) y ∧
      χ v.2.2 (X₀ v y) v.2.1 = matchingCutoff 8 y := by
    let v' : ℝ × (ℝ × P) := (v.1,v.2.1/S.c,v.2.2)
    have hts : v.2.1 ∈ Icc 0 (S.c*S.T) := by
      rw [ht]
      exact hv.2.1
    have hv' : v' ∈ uSet K' := ⟨hv.1,FarResidual.div_mem hc hts,hv.2.2⟩
    have hx : S.c*v'.2.1 = v.2.1 := by dsimp [v']; field_simp [hc.ne']
    have hvEq : paramAffine τ v' = v := by
      change (v.1,S.c*v'.2.1,v.2.2) = v
      rw [hx]
    have h := hIn v.2.2 hv.2.2 (v.1,v'.2.1) ⟨hv'.1,hv'.2.1⟩ y hy
    change U' v.2.2 (CycleFamily.point L b S Y v' y) (S.c*v'.2.1) =
      Complex.exp (CycleFamily.exponent w L b S Y Φ' β' v' y)*innerFactor w (CycleFamily.correction hw L b S Y v') y at h
    have h' := hCut v' hv' y hy
    rw [hPoint,hκ,hΞ,hvEq,hx] at h
    rw [hPoint,hvEq,hx] at h'
    exact ⟨h,h'⟩
  let E : Family (ℝ × P) := fun v y ↦ gpResidual ε T₀ (U' v.2.2) (X₀ v y) v.2.1 /
    Complex.exp (κ v y+logPart w (Ξ v) y)
  have hU₀ : SmoothFamily V T₀ U' := ht ▸ hU
  have hE : IsFieldSymbol w order (G₀*ε^(J+1)) (J-3) (J-1) (uSet K) S.R E :=
    hError U' hU₀ (fun v hv y hy ↦ (hInSlow v hv y hy).1)
  have hSrc := hSource ho hT₀ hε₂ hϱ.1 heR (heRd.trans hdS') hS.logs.2.1 hSlowScale
    (IsTubeFamily.of_le hTube hk) (InnerField.small_background_mono (by omega : k ≤ order) le_rfl he.le hBg)
    hInSlow (field_mono hE (by omega : k ≤ order) le_rfl)
  let H₁ := fun p ↦ CycleWave.realResidual ε S.T S.c (χ p) (U' p)
  let H₂ := fun p ↦ CycleWave.imagResidual ε S.T S.c (χ p) (U' p)
  let F := fun p ↦ CycleWave.source ε S.T S.c (χ p) (U' p)
  have hχ₀ : IsSmoothSlabFamily V (1*T₀) χ := by simpa only [one_mul,ht] using hχ
  have hU₁ : SmoothFamily V (1*T₀) U' := by simpa only [one_mul] using hU₀
  have hz₀ : ∀ p ∈ V, ∀ x, ∀ t ∈ Icc 0 (1*T₀), U' p x t = 0 →
      ∀ᶠ z in 𝓝[V ×ˢ univ ×ˢ Icc 0 (1*T₀)] (p,x,t), χ z.1 z.2.1 z.2.2 = 1 := by
    simpa only [one_mul,ht] using hzero
  obtain ⟨_,_,hHs₀,hFs₀⟩ := family_cut_fields_smooth he hT₀ zero_lt_one ho.uniqueDiffOn hU₁ hχ₀ hz₀
  have hHs₁ : IsSmoothSlabFamily V T₀ (fun p x t ↦ (cutResidual ε T₀ (χ p) (U' p) x t).im) := by
    refine hHs₀.congr (fun z hz ↦ ?_)
    change (cutResidual ε T₀ (χ z.1) (U' z.1) z.2.1 z.2.2).im =
      (cutResidual ε (1*T₀) (χ z.1) (U' z.1) z.2.1 (1*z.2.2)).im
    rw [one_mul,one_mul]
  have hFs₁ : IsSmoothSlabFamily V T₀ (fun p x t ↦ cutSource ε T₀ (χ p) (U' p) x t) := by
    refine hFs₀.congr (fun z hz ↦ ?_)
    change cutSource ε T₀ (χ z.1) (U' z.1) z.2.1 z.2.2 =
      cutSource ε (1*T₀) (χ z.1) (U' z.1) z.2.1 (1*z.2.2)
    rw [one_mul,one_mul]
  have hFast := fast_family_source_bounds ho hT₀ hc hc₁ ht hFs₁ hHs₁ hSrc m n₀ le_rfl
  have hFtime : F = fun p x t ↦ cutSource ε T₀ (χ p) (U' p) x (S.c*t) := by
    funext p x t
    change cutSource ε (S.c*S.T) (χ p) (U' p) x (S.c*t) = _
    rw [ht]
  have hHtime : H₂ = fun p x t ↦ (cutResidual ε T₀ (χ p) (U' p) x (S.c*t)).im := by
    funext p x t
    change (cutResidual ε (S.c*S.T) (χ p) (U' p) x (S.c*t)).im = _
    rw [ht]
  have hNear (j : ℕ) (hj : j ≤ m) (p : P) (hp : p ∈ V) (v : Fin j → P) (hv : ∀ i, ‖v i‖ ≤ 1)
      (k : ℕ) (hk : k ≤ n₀) (x : ℝ³) (t : ℝ) (ht' : t ∈ Icc 0 S.T) (hx : ∃ s, ‖x - γ s (S.c*t,p)‖ ≤ ϱ) :
      FarSource.jet S.T (paramJet V F j v p) k x t ≤ ε^2*D ∧
      FarSource.jet S.T (paramJet V H₂ j v p) k x t ≤ ε^2*D ∧
      FarSource.jet S.T (slabRate S.T (paramJet V H₂ j v p)) k x t ≤ ε^3*D := by
    have H := hFast j hj p hp v hv k hk x t ht' hx
    rw [hFtime,hHtime]
    have hFD := mul_le_mul_of_nonneg_left hVD (sq_nonneg ε)
    refine ⟨H.1.trans hFD,H.2.1.trans hFD,H.2.2.trans ?_⟩
    calc
      _ ≤ (ε*|Real.log ε|)*(ε^2*(CS*G₀^pS)) :=
        mul_le_mul_of_nonneg_right hclog (by positivity)
      _ = ε^3*(|Real.log ε| * (CS*G₀^pS)) := by ring
      _ ≤ ε^3*D := mul_le_mul_of_nonneg_left hLogVD (pow_nonneg he.le _)
  have hWave' := hWave (ε := ε) (T := S.T) (G := D) (Γ := γ) (f₁ := e₁) (f₂ := e₂) (lam := lamᵤ)
    (χ := χ) (U := U') ho hv he hε₂ hT hD₁ (hS.logs.2.1.trans hGD)
    (hS.logs.2.2.1.trans hGD) (hS.logs.2.2.2.1.trans hGD)
  have hSlowTube : IsTubeFamily L n M m₀ (Icc 0 (S.c*S.T) ×ˢ V) lamᵤ γ e₁ e₂ :=
    ht.symm ▸ IsTubeFamily.of_le hTube hn
  have hExtγ (p : P) :
      (fun s t ↦ (familyGeometry L b S Y s (t,p)).1) = fun s t ↦ γ s (S.c*t,p) :=
    funext fun s ↦ funext fun t ↦ (congrFun (congrFun hγeq s) (t,p)).trans (congrArg (γ s) (hTime (t,p)))
  have hExtSeed (p : P) (hp : p ∈ V) :
      IsExteriorField L S.T S.c (2/3*ϱ) (fun s t ↦ γ s (t,p))
        (fun s t ↦ γ s (S.c*t,p)) 0 0 (χ p) (U' p) := by
    have H := hExt p hp
    change IsExteriorField L S.T S.c (2/3*ϱ) (fun s t ↦ γ s (t,p))
      (fun s t ↦ (familyGeometry L b S Y s (t,p)).1) 0 0 (χ p) (U' p) at H
    rw [hExtγ] at H
    exact H
  obtain ⟨hFs,hHs,ha,hAmp,hRawWave,hExtWave⟩ :=
    hWave' hSlowTube hU hχ hzero hExtSeed hNear
  let a := fun p ↦ kirchhoff (F p)
  let amp := fun p x τ ↦ (H₂ p x τ+√2*ε*slabRate S.T (a p) x τ)/2
  let X := installFamilyWave Y U' χ a amp
  have hA : 0 ≤ A := Real.rpow_nonneg he.le _
  have hAA : ε^2 ≤ A := tube_square_le he hε₁.le
  have hWaveB : IsOuterWaveFamily V m ε S.T m A (ε^2*G) (ε*A*G) F H₂ a amp := by
    intro j hj p hp v hv
    obtain ⟨B,hB,hBG,hBA,hW⟩ := Seed.second_stage_wave_bounds he hε₁.le hD hWaveG hWaveSmall
      (hRawWave j hj p hp v hv)
    exact wave_bound_mono hW le_rfl le_rfl hBG le_rfl
  have hSett := family_setting_enlarge (CurveStep.family_setting_mono hSetting hm) hGG
    (hεG.trans (by norm_num)) he.le
  have hΘ : IsFieldSymbol w m (ε^2*G) 0 0 (uSet K) S.R Θ :=
    field_mono hΘB hm (mul_le_mul_of_nonneg_left hGG (sq_nonneg ε))
  have hBase := draft_family_base hT₀ ho hc hc₁ hT ht he.le hG hA hSett
    (fun p hp s t ht ↦ (hDef p hp s t ht).1) hΘ₀ hΘP hΘcut hΘ
  have hFastRes : IsFieldSymbol w m (G₀*ε^(J+1)) (J-2) (J-1) (uSet K') S.R (CycleFamily.residual hw L b S Y Φ' β' U') := by
    have hPull := pull_field (paramAffine τ) (paramAffine_norm τ hτ) hMapA
      (uniqueDiffOn_univ.prod hK'u) (uniqueDiffOn_univ.prod hKu)
      (enlarge_seed_phase_order (J := J) (mul_nonneg hG₀ (pow_nonneg he.le _)) (field_mono hE hm le_rfl))
    refine field_congr hPull (by linarith [hR]) (fun v hv y hy ↦ ?_)
    change E (paramAffine τ v) y =
      gpResidual ε (S.c*S.T) (U' v.2.2) (CycleFamily.point L b S Y v y) (S.c*v.2.1) /
        Complex.exp (CycleFamily.exponent w L b S Y Φ' β' v y + logPart w (CycleFamily.correction hw L b S Y v) y)
    simp only [ht,hPoint,hκ,hΞ,E]
    rfl
  have hCutB := hCore (uniqueDiffOn_univ.prod hK'u) hR
    (mul_nonneg hG₀ (pow_nonneg he.le _)) hFastRes
  have hPow : ε^(J+1) ≤ ε^2*A := by
    dsimp [A]
    rw [← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_add he]
    apply Real.rpow_le_rpow_of_exponent_ge he hε₁.le
    push_cast
    have hJ' : (3:ℝ) ≤ J := by exact_mod_cast hJ
    linarith
  have hCutG : CC*(G₀*ε^(J+1)) ≤ ε^2*A*G := calc
    _ = ε^(J+1)*(CC*G₀) := by ring
    _ ≤ _ := mul_le_mul hPow hCoreG (mul_nonneg hCC hG₀) (by positivity)
  have hImagB := hImag (A := 1) hK'u hR he hεR zero_le_one hG₀ hIn hCut
    (by simpa only [mul_one] using hFastRes)
  have hImagG' : ε^4*1*(CI*G₀) ≤ ε^4*1*G :=
    mul_le_mul_of_nonneg_left hImagG (by positivity)
  have hExt₀ (p : P) (hp : p ∈ V) :
      IsExteriorField L S.T S.c (2/3*S.ϱ)
        (fun s t ↦ (chartGeometry L (fun v : ℝ × P ↦ b v.1) S.u S.gᵤ S.lamᵤ s (t,p)).1)
        (fun s t ↦ (familyGeometry L b S Y s (t,p)).1) (Y.α p) (Y.β p) (χ p) (U' p) :=
    hExt p hp
  have hStage : IsStageFamily hw V L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m G A X := by
    refine install_family_wave ho hT hBase (hFastPhase m hm) hU hχ hzero hIn hCut
      (field_mono hCutB le_rfl hCutG) zero_le_one le_rfl (by simpa only [mul_one] using hAA)
      (hImagB.mono le_rfl hImagG') hExt₀ ?_ ?_ (ε^2*G) 0 (by positivity) le_rfl ?_
      le_rfl (by positivity) (by rw [zero_mul]; positivity) zero_outer_jets hWaveB
    · intro p hp
      have hΓ : (fun s t ↦ (chartGeometry L (fun v : ℝ × P ↦ b v.1)
          S.u S.gᵤ S.lamᵤ s (t,p)).1) = fun s t ↦ γ s (t,p) :=
        funext fun s ↦ funext fun t ↦ hGeo₀ s (t,p)
      change IsExteriorWave L S.T ε (3/4*ϱ)
        (fun s t ↦ (chartGeometry L (fun v : ℝ × P ↦ b v.1) S.u S.gᵤ S.lamᵤ s (t,p)).1)
        (fun s t ↦ (familyGeometry L b S Y s (t,p)).1) 0 0 (H₁ p) (H₂ p) (a p)
      rw [hΓ,hExtγ]
      exact hExtWave p hp
    · intro f hf
      simp only [mem_insert_iff,mem_singleton_iff] at hf
      rcases hf with rfl|rfl|rfl|rfl
      exacts [hFs,hHs,ha,hAmp]
    · exact mul_le_mul_of_nonneg_right hAA hG
  have hSlow' : HasSlowVariation V T₀ m (ε*G) S.u :=
    fun h hh ↦ CurveStep.finite_family_mono (hSlow h hh) hm
      (fun _ _ ↦ mul_le_mul_of_nonneg_left hGG he.le)
  have hClose' : IsBoundedFamily m (fun _ ↦ G*ε) K (u-u₀) :=
    CurveStep.finite_family_mono hClose hm (fun _ _ ↦ mul_le_mul_of_nonneg_right hGG he.le)
  exact ⟨S,X,u₀,g₀,lam₀,rfl,rfl,rfl,hSett,hSlow',hStage,rfl,rfl,
    ⟨Θ,fun _ _ _ _ _ _ ↦ rfl,hΘ⟩,hStart,hGraph₀,hChart,hBounds,
    fun p hp s t ht ↦ (hDef p hp s t ht).2,hClose'⟩

set_option maxHeartbeats 4500000 in
/-- A11: `second_stage` for a family of initial curves: the first stage of the iteration, with a wave of the size `ε^(5/4)`, whose curves start at the given initial graphs `g`. Its curves are close to the curves
`u₀` of the corrected law with the same initial graphs. -/
theorem second_stage_family {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀) {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T₀ R 𝔞 δ 𝔠 b) (hflow : ∀ t ∈ Icc 0 T₀, ∀ s, (b t).c' s = deriv (b t).c s ×ₑ deriv (deriv (b t).c) s)
    (hc₀ : ∀ r ≥ 1, |coreConstant w r| ≤ c₀) (Mg : ℕ → ℝ) :
    ∃ r₁ > 0, ∀ r₀ ∈ Ioc 0 r₁, ∃ N : ℕ → ℝ, ∃ ρₘ > 0, ∀ ρ₀ ∈ Ioc 0 ρₘ, ∃ C₁ : ℕ → ℝ, ∀ C₀ : ℕ → ℝ, (∀ n, C₁ n ≤ C₀ n) →
      ∃ d > 0, ∀ δ ∈ Ioc 0 d, ∀ ϱ ∈ Ioc 0 (4 / 5 * δ), ∀ m : ℕ, ∃ (k : ℕ) (C : ℝ), ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
        ∀ {V : Set P} {g : ℝ → P → ℝ² × ℝ}, IsOpen V → Convex ℝ V → V.Nonempty → IsInitialGraph L Mg ε V g →
        ∃ (S : SettingFamily P) (X : StageFamily P) (u₀ : ℝ → ℝ × P → ℝ² × ℝ) (g₀ : ℝ → ℝ × P → ℝ) (lam₀ : ℝ × P → ℝ),
          let G : ℝ := C * |Real.log ε| ^ k
          let K : Set (ℝ × P) := Icc 0 T₀ ×ˢ V
          S.ε = ε ∧ S.ϱ = ϱ ∧ S.δ = δ ∧ IsSettingFamily V L T₀ r₀ ρ₁ N b m G S ∧ HasSlowVariation V T₀ m (ε * G) S.u ∧ IsStageFamily hw V L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m G (ε ^ (5 / 4 : ℝ)) X ∧ X.α = 0 ∧ X.β = 0 ∧
          (∃ Θ₀ : ℝ × (ℝ × P) → ℝ² → ℂ, (∀ s, ∀ τ ∈ Icc 0 S.T, ∀ p ∈ V, ∀ y, X.Θ (s, (τ, p)) y = Θ₀ (s, (S.c * τ, p)) y) ∧ IsFieldSymbol w m (ε ^ 2 * G) 0 0 (univ ×ˢ K) S.R Θ₀) ∧
          (∀ p ∈ V, ∀ s, u₀ s (0, p) = g s p ∧ S.u s (0, p) = g s p) ∧ IsGraphFamily L r₀ K u₀ ∧ IsChartFamily L ρ₁ K (fun v ↦ b v.1) u₀ g₀ lam₀ ∧ (∀ j, IsBoundedFamily j N K u₀ ∧ HasSlowVariation V T₀ j (ε * N j) u₀) ∧
          (∀ p ∈ V, ∀ s, ∀ t ∈ Icc 0 T₀, chartDefect L 1 |Real.log ε|⁻¹ (coreConstant w (δ / ε)) T₀ 𝔾 b (fun s t ↦ u₀ s (t, p)) (fun s t ↦ g₀ s (t, p)) (fun t ↦ lam₀ (t, p)) 0 s t = 0) ∧
          IsBoundedFamily m (fun _ ↦ G * ε) K (S.u - u₀) := by
  obtain ⟨r₁,hr₁,h⟩ := second_stage_family_scaled (P := P) hw hT₀ h𝔾 hb hflow hc₀
  refine ⟨r₁,hr₁,?_⟩
  intro r₀ hr₀
  obtain ⟨k_g,a_g,ha_g,h⟩ := h r₀ hr₀
  obtain ⟨N,ρₘ,hρₘ,h⟩ := h Mg
  refine ⟨N,ρₘ,hρₘ,?_⟩
  intro ρ₀ hρ₀
  obtain ⟨C₁,h⟩ := h ρ₀ hρ₀
  refine ⟨C₁,?_⟩
  intro C₀ hC₀
  obtain ⟨d,hd,h⟩ := h C₀ hC₀
  refine ⟨d,hd,?_⟩
  intro δ hδ ϱ hϱ m
  obtain ⟨k,C,e,he,h⟩ := h δ hδ ϱ hϱ m
  obtain ⟨η,hη,hSmall⟩ := SeedCurve.seed_legacy_radius (M := Mg k_g) he ha_g
  refine ⟨k,C,η,hη,?_⟩
  intro ε hε V g ho hv hne hg
  obtain ⟨he',he₁,hgSmall⟩ := hSmall ε hε
  have hInit : IsSmallInitialGraph L k_g a_g ε Mg V g :=
    ⟨hg.shape,CurveStep.finite_family_mono (hg.bound k_g) le_rfl (fun _ _ ↦ hgSmall),hg.bound⟩
  have hDomain : {p : P | p ∈ V} = V := Set.ext fun _ ↦ Iff.of_eq mem_ofPred_eq
  simpa only [one_smul,hDomain] using
    h ε he' (paramScale := 1) ho hv hne he₁ ⟨one_pos,le_rfl⟩ (by rw [mul_one]) hInit

end GPFilament
