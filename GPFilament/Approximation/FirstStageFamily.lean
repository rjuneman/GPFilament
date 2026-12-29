/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FirstStageFamilyAmbient
public import GPFilament.Approximation.FirstStageFamilyChart
public import GPFilament.Approximation.FirstStageFamilyField
public import GPFilament.Approximation.FirstStageFamilyResidual
public import GPFilament.Approximation.FirstStageFamilyTurn
import GPFilament.Inner.FirstApproximationFamily
import GPFilament.Approximation.InnerFieldBackground
import GPFilament.Approximation.SeedCurveScales
import GPFilament.Approximation.TubeComparisonBackground
import GPFilament.Approximation.StageResidualFamilyNorm

/-! # The first approximation as terminal data -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament

open PhaseKernel FirstStageFamily SeedCurve StageResidualFamily TerminalStageFamily TubeComparison CurveStep

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 4000000 in
/-- A11: `first_stage` for a family of initial curves: the first approximation in the form of the final theorem. -/
theorem first_stage_family {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀) {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T₀ R 𝔞 δ 𝔠 b) (hc₀ : ∀ r ≥ 1, |coreConstant w r| ≤ c₀) :
    ∃ r₁ > 0, ∀ r₀ ∈ Ioc 0 r₁, ∀ N : ℕ → ℝ, ∃ d > 0, ∀ δ ∈ Ioc 0 d, ∀ ϱ ∈ Ioc 0 (4 / 5 * δ), ∀ m : ℕ, ∃ (k : ℕ) (C : ℝ), ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
      ∀ {V : Set P} {u : ℝ → ℝ × P → ℝ² × ℝ} {g : ℝ → ℝ × P → ℝ} {lam : ℝ × P → ℝ}, IsOpen V → Convex ℝ V → V.Nonempty →
      IsGraphFamily L r₀ (Icc 0 T₀ ×ˢ V) u → IsChartFamily L ρ₁ (Icc 0 T₀ ×ˢ V) (fun v ↦ b v.1) u g lam → (∀ j, IsBoundedFamily j N (Icc 0 T₀ ×ˢ V) u ∧ HasSlowVariation V T₀ j (ε * N j) u) →
      (∀ p ∈ V, ∀ s, ∀ t ∈ Icc 0 T₀, chartDefect L 1 |Real.log ε|⁻¹ (coreConstant w (δ / ε)) T₀ 𝔾 b (fun s t ↦ u s (t, p)) (fun s t ↦ g s (t, p)) (fun t ↦ lam (t, p)) 0 s t = 0) →
        ∃ D : P → TerminalStage, let H : ℝ := C * |Real.log ε| ^ k
          IsSmoothStageFamily V T₀ D ∧ (∀ p ∈ V, (∀ s, ∀ t ∈ Icc 0 T₀, (D p).Γ s t = (chartGeometry L (fun v : ℝ × P ↦ b v.1) u g lam s (t, p)).1) ∧ IsConstantSpeedFamily L T₀ (D p).Γ ∧
            IsOrientedNormalFrame L T₀ (D p).Γ (D p).e₁ (D p).e₂ ∧ (∀ t ∈ Icc 0 T₀, Periodic ((D p).β · t) L) ∧ ∀ t ∈ Icc 0 T₀, ∀ s, (D p).U ((D p).Γ s t) t = 0) ∧
          HasPhysicalJets V T₀ m ε H (fun p ↦ (D p).U) ∧ HasPhysicalJets V T₀ m ε (H * ε ^ 2) (fun p ↦ gpResidual ε T₀ (D p).U) ∧ HasProfileBound w V T₀ (ϱ / 4) m ε (H * ε) D := by
  obtain ⟨rA,hrA,hApprox⟩ := first_improvement_family (P := P) hw hT₀ h𝔾 hb hc₀
  obtain ⟨rB,hrB,mB,hmB,hChart⟩ := first_chart_rates (P := P) hT₀ h𝔾 hb hc₀
  have hL : 0 < L := Fact.out
  refine ⟨min rA rB, lt_min hrA hrB,?_⟩
  intro r₀ hr₀ N
  have hr₀A : r₀ ∈ Ioc 0 rA := ⟨hr₀.1,hr₀.2.trans (min_le_left _ _)⟩
  have hr₀B : r₀ ≤ rB := hr₀.2.trans (min_le_right _ _)
  obtain ⟨Mc,_,hRaw⟩ := hChart N
  obtain ⟨ρₘ,hρₘ,hApprox⟩ := hApprox r₀ hr₀A N
  -- The phase radius used by the first approximation is internal to the terminal data.
  let ρ₀ : ℝ := ρₘ
  have hρ₀ : ρ₀ ∈ Ioc 0 ρₘ := ⟨hρₘ,le_rfl⟩
  obtain ⟨ma,hma,Ma,Ca,da,hda,hApprox⟩ := hApprox ρ₀ hρ₀
  let M := turnedEnvelope Mc Ma
  obtain ⟨df,hdf,hField⟩ := first_field_jets (P := P) hL hma M
  refine ⟨min da (min df (min 1 ρ₀)),lt_min hda (lt_min hdf (lt_min zero_lt_one hρ₀.1)),?_⟩
  intro δ hδ ϱ hϱ m
  have hϱp : 0 < ϱ := hϱ.1
  have hδa : δ ∈ Ioc 0 da := ⟨hδ.1,hδ.2.trans (min_le_left _ _)⟩
  have hδr : δ ≤ min 1 ρ₀ := hδ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδf : δ ≤ df := hδ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨ka,Aa,ea,hea,εa,hεa,hApprox⟩ := hApprox δ hδa ϱ hϱ
  obtain ⟨Dg,hDg,hScale⟩ := base_scales hT₀ hδ.1 (hδr.trans (min_le_left _ _)) hϱ.1 hϱ.2
  let n := 2*m
  let a := max 1 n
  let r := 2/3*ϱ
  have hr : 0 < r := by dsimp [r]; linarith [hϱ.1]
  obtain ⟨J,hJ,E,hE,hField⟩ := hField hr m
  obtain ⟨Ai,hAi,ki,hInner⟩ := InnerField.inner_background (P := ℝ × P) (L := L) hw hma Ma (Ca (n+5)) ρ₀ n
  obtain ⟨Bi,hBi,hProfileInner⟩ := small_background_family_profile (Q := ℝ × P) hw n
  obtain ⟨F,hF,hDress⟩ := dressed_inner_jet (Q := ℝ × P) (L := L) (m₀ := ma) M n
  obtain ⟨Cpr,hCpr,hProfile⟩ := first_profile_bound (P := P) (L := L) (m₀ := ma) hw M m
  let La := ka a 1
  let A := max 1 Ai
  let K₀ := 2*(2:ℝ)^a*|Aa a 1|
  let B := 1 + Bi*A*Dg^ki + K₀
  let q := max ki La
  let k := max (ki*n+n) ((q+1)*m+q)
  let C := (1+E) + J*F*Bi*(A*Dg^ki)^n*Dg^n + Cpr*(B*Dg)^m*B + B
  have hK₀₀ : 0 ≤ K₀ := by dsimp [K₀]; positivity
  have hBiA : 0 ≤ Bi*A*Dg^ki := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hKB : K₀ ≤ B := by dsimp [B]; linarith
  have hGate : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε*(B*|Real.log ε| ^q) ≤ 1 := by
    filter_upwards [(epsilon_powlog_tendsto B q).eventually_lt_const zero_lt_one] with ε he
    simpa only [mul_comm ε] using he.le
  obtain ⟨ε₀,hε₀,hSc⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hScale.and (hGate.and (log_abs_tendsto.eventually_ge_atTop (1:ℝ))))
  refine ⟨k,C,min ε₀ (min εa (ea a 1)),lt_min hε₀ (lt_min hεa (hea a 1)),?_⟩
  intro ε hε V u g lam ho hv hne hg hc hu hdef
  have hε₀' : ε ∈ Ioo 0 ε₀ := ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
  obtain ⟨hs,hgate,hlog⟩ := hSc hε₀'
  obtain ⟨he,he₁,hc₀',hT,hcT,_,hϱδ,hRR,hR,hδε,hδlog,hG,hlogG,_,_,hlogR,_,heG,heRG,hann⟩ := hs
  obtain ⟨ν,Φ,βₐ,α,β,W,hphase,hGeom,hW,hα,hβ,hWI,hWO,hzero,hEst⟩ :=
    hApprox ε ⟨he,hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
      ho hv hne hg hc hu hdef
  obtain ⟨hαB,hβB,hRes,_,_⟩ := hEst a 1
    (hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  let c := ε*|Real.log ε|/√2
  let Rt := 5*ϱ/(4*ε)
  let T := T₀/c
  let G := Dg*|Real.log ε|
  let Gᵢ := A*G^ki
  let H := B*|Real.log ε| ^q
  change 20 ≤ Rt at hR
  change 1 ≤ G*ε*Rt at hann
  let K := Icc 0 T₀ ×ˢ V
  let K' := Icc 0 T ×ˢ V
  let Γ := turnedGeometry L ν (fun v : ℝ × P ↦ b v.1) u g lam
  let γ (s : ℝ) (v : ℝ × P) := (Γ s v).1
  let e₁ (s : ℝ) (v : ℝ × P) := (Γ s v).2.1
  let e₂ (s : ℝ) (v : ℝ × P) := (Γ s v).2.2
  let γ' (s : ℝ) (v : ℝ × P) := γ s (timeMap c v)
  let e₁' (s : ℝ) (v : ℝ × P) := e₁ s (timeMap c v)
  let e₂' (s : ℝ) (v : ℝ × P) := e₂ s (timeMap c v)
  let lam' := lam ∘ timeMap c
  let D := terminalData γ e₁ e₂ βₐ W α
  let κ := innerExponent w ε Rt Φ βₐ
  let Ξ := cutProfile Rt (innerCorrection hw L ε (δ/ε) lam γ e₁ e₂)
  let Θ := phaseRemainder ε Φ βₐ
  let O := firstAmbient (fun p x τ ↦ α p x (c*τ)) (fun p x τ ↦ β p x (c*τ))
  let A₀ := alongTime (P := P) c
  let base (z : (ℝ × (ℝ × P)) × ℝ²) := Complex.exp (κ z.1 z.2) * innerFactor w (Ξ z.1) z.2
  have hKu : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc hT₀).prod ho.uniqueDiffOn
  have hK'u : UniqueDiffOn ℝ K' := (uniqueDiffOn_Icc hT).prod ho.uniqueDiffOn
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  have he₁' : ε ≤ 1 := he₁.trans (by norm_num)
  have hcG : c ≤ ε*G := (div_le_self (show 0 ≤ ε*|Real.log ε| by positivity)
    (show (1:ℝ) ≤ √2 from Real.one_le_sqrt.mpr (by norm_num))).trans
      (mul_le_mul_of_nonneg_left hlogG he.le)
  have hc₁ : c ≤ 1 := hcG.trans heG
  have hRt : 0 < Rt := by dsimp [Rt]; positivity
  have heRt : ε*Rt = 5*ϱ/4 := by dsimp [Rt]; field_simp
  have heδ : ε*(δ/ε) ≤ min 1 ρ₀ := by
    rw [mul_comm ε,div_mul_cancel₀ _ he.ne']
    exact hδr
  have heRt₁ : ε*Rt ≤ 1 := by rw [heRt]; exact hϱδ.trans (hδr.trans (min_le_left _ _))
  have hδRt : ε*Rt ≤ df := by rw [heRt]; exact hϱδ.trans hδf
  have hrRt : r < ε*Rt := by rw [heRt]; dsimp [r]; linarith [hϱ.1]
  have hGᵢ : 1 ≤ Gᵢ := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ hG)
  have hAiG : Ai*G^ki ≤ Gᵢ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hInnerH : Bi*Gᵢ ≤ H := by
    have hh := pow_le_pow_right₀ hlog (le_max_left ki La)
    dsimp [Gᵢ,G,H]
    rw [mul_pow]
    calc
      Bi * (A * (Dg ^ ki * |Real.log ε| ^ ki)) =
          (Bi*A*Dg^ki)*|Real.log ε| ^ki := by ring
      _ ≤ B*|Real.log ε| ^q := by
        apply mul_le_mul _ hh (by positivity) hB
        dsimp [B]
        linarith only [show 0 ≤ K₀ by dsimp [K₀]; positivity]
  have hH₁ : 1 ≤ H := (one_le_mul_of_one_le_of_one_le hBi hGᵢ).trans hInnerH
  have hGH : Gᵢ ≤ H :=
    (le_mul_of_one_le_left (zero_le_one.trans hGᵢ) hBi).trans hInnerH
  have hBiGate : ε*(Bi*Gᵢ) ≤ 1 := (mul_le_mul_of_nonneg_left hInnerH he.le).trans hgate
  have hScaleK : IsStageScale G ε Rt K :=
    ⟨(convex_Icc 0 T₀).prod hv,hKu,hG,he,heG,hR,heRG,by simpa only [mul_assoc] using hann,hlogR⟩
  have ⟨hSmall₀,hΘ₀⟩ := hInner (he₁.trans (by norm_num)) hlogG hRR heδ hScaleK
    (hGeom (n+5)).1 hphase (hGeom (n+5)).2
  have hεAiG := mul_le_mul_of_nonneg_left hAiG he.le
  have hSmall : IsSmallBackground w n Gᵢ ε K Rt κ Ξ :=
    ⟨hSmall₀.smooth,hSmall₀.modulus.mono le_rfl hεAiG,fun j ↦ (hSmall₀.normal j).mono le_rfl hεAiG,
      hSmall₀.along.mono le_rfl hAiG,fun u hu ↦ (hSmall₀.param u hu).mono le_rfl hAiG,
      field_mono hSmall₀.correction le_rfl hεAiG⟩
  have hBase := (hProfileInner hKu he he₁' (by linarith : 5 ≤ Rt) hGᵢ hBiGate hSmall).2
  have hBase' := time_profile_jet hT₀ hc₀' hc₁ ho.uniqueDiffOn (f := base) hBase
  have hA₀ : ‖A₀.toContinuousAffineMap.contLinear‖ ≤ 1 := alongTime_norm hc₀'.le hc₁
  have hMap : MapsTo A₀ (univ ×ˢ K') (univ ×ˢ K) :=
    fun z hz ↦ ⟨mem_univ _,timeMap_mapsTo hc₀' V hz.2⟩
  have hΞ := pull_field A₀.toContinuousAffineMap hA₀ hMap
    (uniqueDiffOn_univ.prod hK'u) (uniqueDiffOn_univ.prod hKu)
    (field_mono hSmall.correction (by omega : m ≤ n) (mul_le_mul_of_nonneg_left hGH he.le))
  have hΘ := pull_symbol A₀.toContinuousAffineMap hA₀ hMap
    (uniqueDiffOn_univ.prod hK'u) (uniqueDiffOn_univ.prod hKu) isOpen_ball
    (hΘ₀.mono (by omega : m ≤ n+1)
      (mul_le_mul_of_nonneg_left (hAiG.trans hGH) he.le))
  have hMemb : ∀ v ∈ K', (c*v.1,v.2) ∈ K := timeMap_mapsTo hc₀' V
  have hTurn := time_tube hT₀ hc₀' hc₁ ho.uniqueDiffOn (hGeom (n+2)).1
  have ⟨hRawTube,hRawRates⟩ := hRaw (n := max 1 n) ho hv hne hr₀B he hc₀' hc₁ hcG hG hδε
    ⟨hδlog.1.le,hδlog.2⟩ hg hc hu
  obtain ⟨p,hp⟩ := hne
  have hK'ne : K'.Nonempty := ⟨(0,p),⟨le_rfl,hT.le⟩,hp⟩
  have ⟨hTube,hRates⟩ := turned_rates (L := L) (n := ν) (k := n) hK'u hK'ne hRawTube hTurn
    (fun v hv' ↦
      ⟨finite_family_mono (hRawRates v hv').1 (le_max_right _ _) (fun _ _ ↦ le_rfl),
       finite_family_mono (hRawRates v hv').2.1 (le_max_right _ _) (fun _ _ ↦ le_rfl),
       finite_family_mono (hRawRates v hv').2.2 (le_max_right _ _) (fun _ _ ↦ le_rfl)⟩)
  have hTube' : IsTubeFamily L (n+2) M ma K' lam' γ' e₁' e₂' := hTube
  have hResH : Aa a 1 * |Real.log ε| ^La ≤ H := by
    have hh := pow_le_pow_right₀ hlog (le_max_right ki La)
    have hK₀ : |Aa a 1| ≤ K₀ := by
      dsimp [K₀]
      have h₂ : (1:ℝ) ≤ 2*(2:ℝ)^a := by
        have := one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := a)
        linarith
      exact le_mul_of_one_le_left (abs_nonneg _) h₂
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
      (mul_le_mul (hK₀.trans hKB) hh (by positivity) hB)
  have slab_mono {f : ℝ³ → ℝ → ℝ}
      (hf : HasSlabBound T a (ε^2*(Aa a 1*|Real.log ε| ^La)) f) :
      HasSlabBound T a (ε^2*(|Aa a 1| *|Real.log ε| ^La)) f := by
    have H' : ε^2*(Aa a 1*|Real.log ε| ^La) ≤ ε^2*(|Aa a 1| *|Real.log ε| ^La) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) (by positivity)
    exact ⟨hf.1.trans H',fun k hk x τ hτ ↦ (hf.2 k hk x τ hτ).trans H'⟩
  have hO₀ := first_ambient_jet ho hT₀ hc₀' (by positivity : 0 ≤ ε^2*(|Aa a 1| *|Real.log ε| ^La))
    hα hβ (fun i hi p hp v hv ↦ slab_mono (hαB i hi p hp v hv))
    (fun i hi p hp v hv ↦ slab_mono (hβB i hi p hp v hv))
  have hO : JetBound a (univ ×ˢ K') O (ε*H) := hO₀.mono (by
    have hKH : K₀*|Real.log ε| ^La ≤ H := by
      exact mul_le_mul hKB (pow_le_pow_right₀ hlog (le_max_right ki La))
        (by positivity) hB
    calc
      _ = ε^2*(K₀*|Real.log ε| ^La) := by dsimp [K₀]; ring
      _ ≤ ε^2*H := mul_le_mul_of_nonneg_left hKH (by positivity)
      _ ≤ ε*H := mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg he.le (sub_nonneg.mpr he₁')])
        (zero_le_one.trans hH₁))
  have hO₁ := hO.mono hgate
  let uD (z : (ℝ × (ℝ × P)) × ℝ²) :=
    Complex.exp (O (material ε γ' e₁' e₂' z)) * base (alongTime c z.1,z.2)
  have hDressed := hDress hK'u he he₁' heRt₁ (IsTubeFamily.of_le hTube' (by omega : n ≤ n+2))
    hBase' (hO₁.of_le_order (le_max_right _ _))
  have hInnerId (s : ℝ) (v : ℝ × P) (hv' : v ∈ K') (y : ℝ²) (hy : y ∈ ball 0 Rt) :
      W v.2 (tubePoint (γ' · v) (e₁' · v) (e₂' · v) s (ε • y)) (c*v.1) = uD ((s,v),y) := by
    have H' := hWI (s,(c*v.1,v.2)) ⟨mem_univ _,hMemb v hv'⟩ y hy
    change W v.2 (tubePoint (γ' · v) (e₁' · v) (e₂' · v) s (ε • y)) (c*v.1) =
      Complex.exp (κ (alongTime c (s,v)) y + O (material ε γ' e₁' e₂' ((s,v),y))) *
        innerFactor w (Ξ (alongTime c (s,v))) y at H'
    rw [H', Complex.exp_add]
    dsimp [uD,base]
    ring
  have hField' := hField (V := V) (c := c) (W := W) (u := uD) (O := O) ho hv hT₀ hc₀' he he₁'
    hRt hδRt hrRt hG hTube' hRates hDressed (hO₁.of_le_order (le_max_right _ _)) hW hInnerId
    (fun x v hv' hx ↦ hWO v.2 (hMemb v hv').2 x (c*v.1) (hMemb v hv').1 (fun s ↦ (hx s).le))
  have hCf₀ : 0 ≤ J*F*Bi*(A*Dg^ki)^n*Dg^n := by dsimp [A]; positivity
  have hCp₀ : 0 ≤ Cpr*(B*Dg)^m*B := by positivity
  have hC₀ : 0 ≤ C := by dsimp [C]; positivity
  have hFieldC : 1+J*(F*(Bi*Gᵢ^n))*G^n+E ≤ C*|Real.log ε| ^k := by
    have hk' : ki*n+n ≤ k := le_max_left _ _
    have hGᵢ' : Gᵢ = (A*Dg^ki)*|Real.log ε| ^ki := by
      dsimp [Gᵢ,G]
      rw [mul_pow]
      ring
    calc
      _ = (1+E) + (J*F*Bi*(A*Dg^ki)^n*Dg^n)*|Real.log ε| ^(ki*n+n) := by
        rw [hGᵢ', show G = Dg*|Real.log ε| from rfl, pow_add _ (ki*n) n,
          pow_mul _ ki n, mul_pow, mul_pow]
        ring
      _ ≤ C*|Real.log ε| ^k := by
        have h₁ := one_le_pow₀ hlog (n := k)
        have h₂ := pow_le_pow_right₀ hlog hk'
        have h₃ : 0 ≤ J*F*Bi*(A*Dg^ki)^n*Dg^n := by positivity
        calc
          _ ≤ ((1+E) + J*F*Bi*(A*Dg^ki)^n*Dg^n)*|Real.log ε| ^k := by
            rw [add_mul]
            exact add_le_add (le_mul_of_one_le_right (by positivity) h₁)
              (mul_le_mul_of_nonneg_left h₂ h₃)
          _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity)
  have hHK : H ≤ C*|Real.log ε| ^k := by
    have hqk : q ≤ k := (Nat.le_add_left _ _).trans (le_max_right _ _)
    exact mul_le_mul (by dsimp [C]; linarith) (pow_le_pow_right₀ hlog hqk) (by positivity) hC₀
  have hProfile' := hProfile (D := D) (c := c) (γ := γ') (e₁ := e₁') (e₂ := e₂') (O := O)
    ho hv hT hc₀' he he₁' hR heRt₁ heRt heRG hG hH₁ hgate
    (IsTubeFamily.of_le hTube' (by omega : max 1 m ≤ n+2)) hΞ hΘ hO.smooth
    (fun j _ hj z hz ↦ hO.bound j (hj.trans (by omega)) z hz)
    (fun z hz ↦ (Complex.abs_re_le_norm _).trans (by simpa using hO.bound 0 (Nat.zero_le _) z hz))
    (fun p hp t ht s y hy ↦ by
      have hct : c*(t/c) = t := by rw [mul_comm c, div_mul_cancel₀ _ hc₀'.ne']
      have H' := first_centred_identity (γ := γ) (e₁ := e₁) (e₂ := e₂) (W := W) (α := α)
        (β := β) (Φ := Φ) (βₐ := βₐ) (Ξ := Ξ) hRt hy
        (hWI (s,t,p) ⟨mem_univ _,ht,hp⟩ y (mem_ball_zero_iff.mpr (hy.trans_le (show Rt/4 ≤ Rt by linarith))))
      simpa [A₀,alongTime_apply,timeMap_apply,γ',e₁',e₂',O,firstAmbient,
        phaseRemainder,centredExponent,hct] using H')
  have hProfileC : Cpr*(H*G)^m*H ≤ C*|Real.log ε| ^k := by
    have hHG : H*G = (B*Dg)*|Real.log ε| ^(q+1) := by
      dsimp [H,G]
      rw [pow_succ]
      ring
    calc
      _ = (Cpr*(B*Dg)^m*B)*|Real.log ε| ^((q+1)*m+q) := by
        rw [hHG, show H = B*|Real.log ε| ^q from rfl, mul_pow,
          pow_add _ ((q+1)*m) q, pow_mul _ (q+1) m]
        ring
      _ ≤ _ := mul_le_mul (by dsimp [C]; linarith)
        (pow_le_pow_right₀ hlog (le_max_right _ _)) (by positivity) hC₀
  have ⟨hDS,hDQ⟩ := physical_data hL hma hW hα (hGeom 0).1 hphase
  have hRes' := physical_residual hc₀' (show m ≤ a by dsimp [a,n]; omega) hRes
  refine ⟨D,hDS,fun p hp ↦ ?_,?_,?_,?_⟩
  · obtain ⟨hspeed,hFrame,hPer⟩ := hDQ p hp
    exact ⟨fun _ _ _ ↦ rfl,hspeed,hFrame,hPer,hzero p hp⟩
  · intro i hi p hp v hv' t ht j hj x
    exact (hField' i hi p hp v hv' t ht j hj x).trans (div_le_div_of_nonneg_right hFieldC (by positivity))
  · intro i hi p hp v hv' t ht j hj x
    exact (hRes' i hi p hp v hv' t ht j hj x).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hResH.trans hHK) (by positivity)) (by positivity))
  · intro t ht s p hp y hy i hi
    exact (hProfile' t ht s p hp y hy i hi).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hProfileC he.le) (by positivity))

end GPFilament

end
