/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.FirstApproximationBounds
public import GPFilament.Inner.FirstApproximationFamilyCarrierJets
public import GPFilament.Inner.FirstApproximationFamilyGeometry
public import GPFilament.Inner.FirstApproximationFamilyInner
public import GPFilament.Inner.FirstApproximationFamilyScales
public import GPFilament.Inner.FirstApproximationFamilyConstruction
public import GPFilament.Inner.FirstApproximationFamilyEstimates
public import GPFilament.Inner.FirstApproximationFamilyExpansion
import GPFilament.Approximation.SeedCurveFamilyForcing
import GPFilament.Approximation.TubeComparisonSlices
import GPFilament.Approximation.FarSourceFamilyTerms
import GPFilament.Approximation.MotionFamilyModel
import GPFilament.Approximation.SeedCurveScales
import GPFilament.Approximation.ChartForcingInputs
import GPFilament.Curve.CoordinateGeometry

/-! # The first global approximation for families of corrected curves -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament

open FirstApproximation PhaseKernel ChartForcing ModulationTime SeedCurve
open ProfileUpdate FarSource CurveStep TubeComparison FirstApproximationFamily

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 1300000 in
/-- A11 (Proposition 5.6 with the variations of the initial curve): the first global approximation for a family of curves of the corrected motion law. The parameter is the variation of the initial curve divided by
`ε`, so the weight `ε^q` of a derivative of order `q` in the paper does not appear. The bounds of the curves, of the relative phase, of the outer factors, of the residual and of the coefficient `Φ₁`
hold for the derivatives in the parameter too; the error of the expansion with `Φ₁` is bounded in value. -/
theorem first_improvement_family {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀) {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T₀ R 𝔞 δ 𝔠 b) (hc₀ : ∀ r ≥ 1, |coreConstant w r| ≤ c₀) :
    ∃ r₁ > 0, ∀ r₀ ∈ Ioc 0 r₁, ∀ N : ℕ → ℝ, ∃ ρₘ > 0, ∀ ρ₀ ∈ Ioc 0 ρₘ, ∃ m₀ > 0, ∃ Mγ C₀ : ℕ → ℝ, ∃ d > 0, ∀ δ ∈ Ioc 0 d, ∀ ϱ ∈ Ioc 0 (4 / 5 * δ), ∃ (k : ℕ → ℝ → ℕ) (C e : ℕ → ℝ → ℝ), (∀ m R₀, 0 < e m R₀) ∧ ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
      ∀ {V : Set P} {u : ℝ → ℝ × P → ℝ² × ℝ} {g : ℝ → ℝ × P → ℝ} {lam : ℝ × P → ℝ}, IsOpen V → Convex ℝ V → V.Nonempty →
      IsGraphFamily L r₀ (Icc 0 T₀ ×ˢ V) u → IsChartFamily L ρ₁ (Icc 0 T₀ ×ˢ V) (fun v ↦ b v.1) u g lam → (∀ j, IsBoundedFamily j N (Icc 0 T₀ ×ˢ V) u ∧ HasSlowVariation V T₀ j (ε * N j) u) →
      (∀ p ∈ V, ∀ s, ∀ t ∈ Icc 0 T₀, chartDefect L 1 |Real.log ε|⁻¹ (coreConstant w (δ / ε)) T₀ 𝔾 b (fun s t ↦ u s (t, p)) (fun s t ↦ g s (t, p)) (fun t ↦ lam (t, p)) 0 s t = 0) →
        ∃ (n : ℤ) (Φ : ℝ → ℝ × P → ℝ² → ℝ) (βₐ : ℝ → ℝ × P → ℝ) (ψ₁ ψ₂ : P → ℝ³ → ℝ → ℝ) (W : P → ℝ³ → ℝ → ℂ),
          let c : ℝ := ε * |Real.log ε| / √2
          let Rₜ : ℝ := 5 * ϱ / (4 * ε)
          let K : Set (ℝ × P) := Icc 0 T₀ ×ˢ V
          let 𝒢 := turnedGeometry L n (fun v : ℝ × P ↦ b v.1) u g lam
          let γ : ℝ → ℝ × P → ℝ³ := fun s v ↦ (𝒢 s v).1
          let e₁ : ℝ → ℝ × P → ℝ³ := fun s v ↦ (𝒢 s v).2.1
          let e₂ : ℝ → ℝ × P → ℝ³ := fun s v ↦ (𝒢 s v).2.2
          let Y : ℝ × (ℝ × P) → ℝ² → ℝ³ := fun v y ↦ tubePoint (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 (ε • y)
          let ψ : P → ℝ³ → ℝ → ℂ := fun p x t ↦ Complex.I * ψ₁ p x t - ψ₂ p x t
          IsRelativePhase L ρ₀ K γ e₁ e₂ Φ βₐ ∧ (∀ j, IsTubeFamily L j Mγ m₀ K lam γ e₁ e₂ ∧ IsPhaseBounded L ρ₀ j (C₀ j) K lam γ e₁ e₂ Φ βₐ) ∧
          ContDiffOn ℝ ∞ (fun z : P × ℝ³ × ℝ ↦ W z.1 z.2.1 z.2.2) (V ×ˢ univ ×ˢ Icc 0 T₀) ∧ IsSmoothSlabFamily V T₀ ψ₁ ∧ IsSmoothSlabFamily V T₀ ψ₂ ∧
          (∀ v ∈ (univ : Set ℝ) ×ˢ K, ∀ y ∈ Metric.ball 0 Rₜ,
            W v.2.2 (Y v y) v.2.1 = Complex.exp (innerExponent w ε Rₜ Φ βₐ v y + ψ v.2.2 (Y v y) v.2.1) * innerFactor w (cutProfile Rₜ (innerCorrection hw L ε (δ / ε) lam γ e₁ e₂) v) y) ∧
          (∀ p ∈ V, ∀ x, ∀ t ∈ Icc 0 T₀, (∀ s, 2 / 3 * ϱ ≤ ‖x - γ s (t, p)‖) → W p x t = loopPhase L (γ · (t, p)) x * Complex.exp (ψ p x t)) ∧
          (∀ p ∈ V, ∀ t ∈ Icc 0 T₀, ∀ s, W p (γ s (t, p)) t = 0) ∧ ∀ (m : ℕ) (R₀ : ℝ), ε < e m R₀ →
            let H : ℝ := C m R₀ * |Real.log ε| ^ k m R₀
            OnJets V m (fun p x τ ↦ ψ₁ p x (c * τ)) (HasSlabBound (T₀ / c) m (ε ^ 2 * H)) ∧ OnJets V m (fun p x τ ↦ ψ₂ p x (c * τ)) (HasSlabBound (T₀ / c) m (ε ^ 2 * H)) ∧
            (∀ q ≤ m, ∀ p ∈ V, ∀ v : Fin q → P, (∀ l, ‖v l‖ ≤ 1) → ∀ i j : ℕ, i + j ≤ m → ∀ x, ∀ τ ∈ Icc 0 (T₀ / c),
              ‖iteratedFDeriv ℝ j (fun x' ↦ iteratedDerivWithin i (fun τ' ↦ iteratedFDerivWithin ℝ q (fun p' ↦ gpResidual ε T₀ (W p') x' (c * τ')) V p v) (Icc 0 (T₀ / c)) τ) x‖ ≤ ε ^ 2 * H / ε ^ j) ∧
            (∀ p ∈ V, ∀ x, ∀ t ∈ Icc 0 T₀, (∀ s, 5 / 4 * ϱ ≤ ‖x - γ s (t, p)‖) → ‖gpResidual ε T₀ (W p) x t‖ ≤ H * (ε ^ 4 / (1 + ‖x‖) ^ 4 + ε ^ 5 / (1 + ‖x‖))) ∧
            ∃ Φ₁ : ℝ × (ℝ × P) → ℝ² → ℂ, ContDiffOn ℝ ∞ (uncurry Φ₁) ((univ ×ˢ K) ×ˢ Metric.ball 0 R₀) ∧ ∀ v ∈ (univ : Set ℝ) ×ˢ K, ∀ y ∈ Metric.ball (0 : ℝ²) R₀,
              (∀ j ≤ m, ‖iteratedFDerivWithin ℝ j (uncurry Φ₁) ((univ ×ˢ K) ×ˢ Metric.ball 0 R₀) (v, y)‖ ≤ H) ∧
              ‖W v.2.2 (Y v y) v.2.1 - Complex.exp (Complex.I * βₐ v.1 v.2) * (GLSolvability.vortex w y + ε * Φ₁ v y)‖ ≤ ε ^ 2 * H := by
  classical
  have hL : 0 < L := Fact.out
  have hc₀' := (abs_nonneg _).trans (hc₀ 1 le_rfl)
  have hBG := hb 0 ⟨le_rfl,zero_le_one⟩ 0 (by simpa only [abs_zero] using hc₀')
  have h0 : (0:ℝ) ∈ Icc 0 T₀ := ⟨le_rfl,hT₀.le⟩
  have hR : 0 < R := zero_lt_one.trans
    (Coordinate.background_bound_one (hBG.slice 0 h0).1 (hBG.slice 0 h0).2)
  obtain ⟨rV,hrV,hVel⟩ := unforced_curve hR h𝔾
  obtain ⟨rG,hrG,m₀,hm₀,hPhase⟩ := FirstApproximationFamily.phase_geometry (P := P) hT₀ h𝔾 hb hc₀'
  refine ⟨min rV rG,lt_min hrV hrG,?_⟩
  intro r₀ hr₀ N
  obtain ⟨M,C₀,ρₘ,hρₘ,hPhase⟩ := hPhase N
  refine ⟨ρₘ,hρₘ,?_⟩
  intro ρ₀ hρ₀
  obtain ⟨di,hdi,hI⟩ := inner_estimates (P := P) (L := L) hw hm₀ hρ₀.1 M C₀
  obtain ⟨dc,hdc,hCarrier⟩ := family_carrier_exists (P := P) hw hL hm₀ M
  obtain ⟨dt,hdt,hCarrierJets⟩ := family_carrier_jets (P := P) hw hL hm₀ M
  obtain ⟨dz,hdz,hCutoff⟩ := family_wave_cutoff (P := P) hL hm₀ M
  let d := min 1 (min ρ₀ (min di (min dc (min dt dz))))
  have hd : 0 < d := lt_min zero_lt_one (lt_min hρ₀.1 (lt_min hdi (lt_min hdc (lt_min hdt hdz))))
  refine ⟨m₀,hm₀,M,C₀,d,hd,?_⟩
  intro δ hδ ϱ hϱ
  have hd₁ : d ≤ 1 := min_le_left _ _
  have hdρ : d ≤ ρ₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hdi' : d ≤ di := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hdc' : d ≤ dc := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hdt' : d ≤ dt := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hdz' : d ≤ dz := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hϱd : ϱ ≤ d := by linarith only [hδ.1,hδ.2,hϱ.2]
  obtain ⟨D,_,hScales⟩ := base_scales hT₀ hδ.1 (hδ.2.trans hd₁) hϱ.1 hϱ.2
  let n₁ := familyOrder
  choose p A hA hA' using hI
  choose J hJ hJ' using hCarrierJets hϱ.1
  choose Z hZ hZ' using hCutoff hϱ.1 (hϱd.trans hdz')
  choose B hB hB' using fun j ↦ boundedFamily_jetBound (H := ℝ × P) (E := ℝ³) j M
  let E (m : ℕ) := max 2 (B (n₁ m+n₁ m+3))
  have hρ' : 0 < 2/3*ϱ := mul_pos (by norm_num) hϱ.1
  choose F hF hF' using fun m ↦ family_wave_factors (P := P) hL hρ'
    (show 2 ≤ E m from le_max_left _ _) (hZ (n₁ m+n₁ m+2)) (n₁ m) (n₁ m)
  choose Hf hHf hHf' using fun m ↦ family_far_value (P := P) hL hϱ.1 (show 2 ≤ E m from le_max_left _ _)
  choose He hHe hHe' using fun m R₀ ↦ expansion_bound hw m (le_max_right R₀ 0)
  choose Hc hHc hHc' using FirstApproximationFamily.first_coefficient_jet (P := P) hw
  choose Hm hHm hHm' using family_dressed_jet (P := P)
  let Λ (m : ℕ) (R₀ : ℝ) :=
    2 + A (n₁ m) + J (n₁ m) + F m + Hf m + He m R₀ + Hc m + Hm (2*m) + max R₀ 0
  let k (m : ℕ) (_ : ℝ) := familyBudgetPower m (p (n₁ m))
  let C (m : ℕ) (R₀ : ℝ) := (Λ m R₀ * D)^k m R₀
  obtain ⟨e,he,hSmall⟩ := family_scale_choice Λ (fun m ↦ p (n₁ m)) (D := D) hϱ.1
  have hEps : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < δ/8 ∧ 2 ≤ |Real.log ε| := by
    have hε := Ioo_mem_nhdsGT (div_pos hδ.1 (by norm_num : (0:ℝ) < 8))
    filter_upwards [hε,log_abs_tendsto.eventually_ge_atTop (2:ℝ)] with ε hε hlog
    exact ⟨hε.2,hlog⟩
  obtain ⟨ε₁,hε₁,h₁⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hScales.and hEps)
  refine ⟨k,C,e,he,min ε₁ (e 0 1),lt_min hε₁ (he 0 1),?_⟩
  intro ε hε V u g lam ho hv hn hGraph hChart hN hDef
  obtain ⟨hs,hε₈,hl⟩ := h₁ (show ε ∈ Ioo 0 ε₁ from ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩)
  let c := FarResidual.scale ε
  let Rₜ := 5*ϱ/(4*ε)
  let G := D*|Real.log ε|
  let K := Icc 0 T₀ ×ˢ V
  change 0 < ε ∧ ε ≤ 1/3 ∧ 0 < c ∧ 0 < T₀/c ∧ c*(T₀/c) = T₀ ∧
      0 < ϱ ∧ 5*ϱ/4 ≤ δ ∧ Rₜ ≤ δ/ε ∧ 20 ≤ Rₜ ∧
      1 ≤ δ/ε ∧ |Real.log ε|⁻¹ ∈ Ioc 0 1 ∧
      1 ≤ G ∧ |Real.log ε| ≤ G ∧ ε*(1+T₀/c) ≤ G ∧ Real.log (2+T₀/c) ≤ G ∧
      Real.log Rₜ ≤ G ∧ 1 ≤ G*ϱ ∧ ε*G ≤ 1 ∧ ε*(1+Rₜ) ≤ G ∧ 1 ≤ G*ε*Rₜ at hs
  obtain ⟨hεp,hε₃,hc,hT',hct,_,hϱδ,hRR,hRₜ,hR₁,hα,hG,hlG,_,hLog,hLogR,_,hεG,hεR,hGR⟩ := hs
  have hε₂ : ε ≤ 1/2 := hε₃.trans (by norm_num)
  have hεlt : ε < 1 := hε₃.trans_lt (by norm_num)
  have hcε : ε ≤ c := by
    apply (le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2))).mpr
    exact mul_le_mul_of_nonneg_left ((show √(2:ℝ) ≤ 2 by norm_num).trans hl) hεp.le
  have hcG : c/ε ≤ G := by
    change (ε*|Real.log ε|/√2)/ε ≤ G
    rw [mul_div_assoc ε, mul_div_cancel_left₀ _ hεp.ne']
    exact (div_le_self (abs_nonneg _) (by norm_num)).trans hlG
  have hα' : |Real.log ε|⁻¹ ∈ Icc (0:ℝ) 1 := ⟨hα.1.le,hα.2⟩
  have hcore := hc₀ (δ/ε) hR₁
  have hBack := hb _ hα' _ hcore
  have hGraphV := graph_small_mono hGraph (hr₀.2.trans (min_le_left _ _))
  have hGraphG := graph_small_mono hGraph (hr₀.2.trans (min_le_right _ _))
  obtain ⟨n,Φ,β,hΦ,hTube,hΦb,hRate⟩ := hPhase ρ₀ hρ₀ (V := V) (a := |Real.log ε|⁻¹)
    (q := coreConstant w (δ/ε)) (ε := ε) (u := u) (g := g) (lam := lam)
    ho hv hn hεp hα' hcore hGraphG hChart hN
  let Γ := turnedGeometry L n (fun v : ℝ × P ↦ b v.1) u g lam
  let γ (s : ℝ) (t : ℝ × P) := (Γ s t).1
  let e₁ (s : ℝ) (t : ℝ × P) := (Γ s t).2.1
  let e₂ (s : ℝ) (t : ℝ × P) := (Γ s t).2.2
  have hKu : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc hT₀).prod ho.uniqueDiffOn
  have hKv : Convex ℝ K := (convex_Icc 0 T₀).prod hv
  have hSlice (p : P) (hp : p ∈ V) := hVel (w := w) (T := T₀) (𝔞 := 𝔞)
    (ε := ε) (R₁ := δ/ε) (b := b) (u := fun s t ↦ u s (t,p))
    (g := fun s t ↦ g s (t,p)) (lam := fun t ↦ lam (t,p))
    hT₀ hεp hεlt hBack (family_slab_slice (hN 0).1.smooth hp)
    (fun t ht ↦ hGraphV (t,p) ⟨ht,hp⟩) (fun t ht ↦ hChart (t,p) ⟨ht,hp⟩) (hDef p hp)
  obtain ⟨hZero,hArea⟩ := family_defect_area (w := w) (δ := δ) (L := L) (n := n)
    (b := b) (u := u) (g := g) (lam := lam) ho hT₀ hεp hεlt
    (fun p hp ↦ ⟨(hSlice p hp).1,(hSlice p hp).2 n⟩) (hTube 0)
  have hPer (v : ℝ × P) (hv : v ∈ K) := ((hTube 0).periodic v hv).1
  have heR : ε*Rₜ = 5*ϱ/4 := by dsimp [Rₜ]; field_simp [hεp.ne']
  have hδeq : ε*(δ/ε) = δ := by rw [mul_comm,div_mul_cancel₀ _ hεp.ne']
  have hScale : IsStageScale G ε Rₜ K := ⟨hKv,hKu,hG,hεp,hεG,hRₜ,hεR,hGR,hLogR⟩
  have hInner (j : ℕ) := hA' j (V := V) (ε := ε) (R := Rₜ) (R₁ := δ/ε)
    (T := T₀) (G := G) (lam := lam) (γ := γ) (e₁ := e₁) (e₂ := e₂) (Φ := Φ) (β := β)
    ho hv hT₀ hε₂ hlG hRR (hδeq.symm ▸ hδ.2.trans hdi') hScale hTube hΦ hΦb hZero
  obtain ⟨U,hU⟩ := hCarrier (V := V) (ε := ε) (T := T₀) (R := Rₜ)
    (R₁ := δ/ε) (ϱ := ϱ) (ρ := ρ₀) (G := A 0*G^p 0) (lam := lam)
    (γ := γ) (e₁ := e₁) (e₂ := e₂) (Φ := Φ) (β := β) ho hv hT₀ hεp hϱ.1 hRₜ heR
    (heR.symm ▸ hϱδ.trans (hδ.2.trans hdc')) (heR.symm ▸ hϱδ.trans (hδ.2.trans hdρ))
    (hTube 3) hΦ (hInner 0).1
  obtain ⟨ζ,hζ,hCut⟩ := one_family_cutoff hL (hTube 0)
    (fun j ↦ hZ' j ho hv hT₀ (hTube (j+3)))
  let H := fastFamilyAmplitude (2/3*ϱ) L T₀ ε γ ζ
  let F' := fastFamilySource (2/3*ϱ) L T₀ ε γ ζ
  let A' (p : P) := kirchhoff (F' p)
  let B' (p : P) := waveAmplitude ε (T₀/c) (H p) (F' p)
  let ψ₁ (p : P) := FarResidual.rescale c (A' p)
  let ψ₂ (p : P) := FarResidual.rescale c (B' p)
  let W (p : P) := outerCorrection (U p) (ψ₁ p) (ψ₂ p)
  have hγ (m : ℕ) : JetBound (n₁ m+n₁ m+3) (univ ×ˢ K) (uncurry γ) (E m) :=
    ((hB' _) (hTube _).curve).mono (le_max_right _ _)
  have hWave (m : ℕ) := hF' m (V := V) (T := T₀) (ε := ε) (G := G) (γ := γ) (ζ := ζ)
    ho hv hT₀ hεp hε₂ hG hlG hLog (hγ m) hPer hArea (hCut (n₁ m+n₁ m+2))
  have hψ₁ : IsSmoothSlabFamily V T₀ ψ₁ := rescale_smooth (a := A') hc (hWave 0).2.2.1
  have hψ₂ : IsSmoothSlabFamily V T₀ ψ₂ := rescale_smooth (a := B') hc (hWave 0).2.2.2.1
  have hWs : StageResidualFamily.Smooth V T₀ W := dressed_smooth hU.smooth hψ₁ hψ₂
  have hR₁' : 8 ≤ δ/ε := (le_div_iff₀ hεp).mpr (by linarith only [hε₈])
  have hRₜ' : 5 ≤ Rₜ := (by norm_num : (5:ℝ) ≤ 20).trans hRₜ
  have hRₜp : 0 < Rₜ := (by norm_num : (0:ℝ) < 20).trans_le hRₜ
  refine ⟨n,Φ,β,ψ₁,ψ₂,W,hΦ,fun j ↦ ⟨hTube j,hΦb j⟩,hWs,hψ₁,hψ₂,?_,?_,?_,?_⟩
  · exact dressed_inner hU ψ₁ ψ₂
  · exact dressed_outer hU ψ₁ ψ₂
  · exact dressed_centre hw hRₜp hR₁' hU ψ₁ ψ₂
  intro m R₀ he₀
  let r := max R₀ 0
  let j := n₁ m
  let b₀ := A j*G^p j
  let S := Λ m R₀ * G
  let Q := S^familyPower m (p j)
  let H₀ := S^k m R₀
  have hj : 2*m+2 = j := rfl
  have hmj : m ≤ j := by omega
  have hb₀ : 1 ≤ b₀ := one_le_mul_of_one_le_of_one_le (hA j) (one_le_pow₀ hG)
  have hr : 0 ≤ r := le_max_right _ _
  have hGate := hSmall m R₀ (show ε ∈ Ioo 0 (e m R₀) from ⟨hεp,he₀⟩)
  have hBudget : FamilyBudget m (p j) ε ϱ Rₜ r G (A j) (J j) (F m) (Hf m) (He m R₀)
      (Hc m) (Hm (2*m)) S :=
    family_budget m (p j) hεp hε₂ hϱ.1 heR hr hG (hA j) (hJ j) (hF m)
      (hHf m) (hHe m R₀) (hHc m) (hHm (2*m)) hGate
  have hWaveQ : F m*G^3 ≤ Q := by
    have h := hBudget.wave_le
    change 2*(F m*G^3) ≤ Q at h
    linarith only [h, show 0 ≤ F m*G^3 from mul_nonneg (hF m) (pow_nonneg (one_pos.le.trans hG) _)]
  have hWaveH : ε^2*(F m*G^3) ≤ ε^2*H₀ :=
    mul_le_mul_of_nonneg_left (hWaveQ.trans hBudget.output_le) (sq_nonneg _)
  obtain ⟨_,hFsm,hAsm,hBsm,hHb,_,hAb,hBb⟩ := hWave m
  have hAb' : OnJets V j A' (HasSlabBound (T₀/c) j (ε^2*(F m*G^3))) :=
    weighted_slab_jets (Nat.le_succ j) hAb
  have hBb' : OnJets V j B' (HasSlabBound (T₀/c) j (ε^2*(F m*G^3))) :=
    weighted_slab_jets le_rfl hBb
  have hFastBound : (2:ℝ)^j*(ε^2*(F m*G^3)) ≤ ε^2*Q := by
    rw [show (2:ℝ)^j*(ε^2*(F m*G^3)) = ε^2*((2:ℝ)^j*(F m*G^3)) by ring]
    exact mul_le_mul_of_nonneg_left hBudget.wave_jet_le (sq_nonneg _)
  have hBfast : 0 ≤ ε^2*(F m*G^3) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (hF m) (pow_nonneg (one_pos.le.trans hG) _))
  have hAJ := (family_wave_jet hT' ho hBfast hAsm hAb').mono hFastBound
  have hBJ := (family_wave_jet hT' ho hBfast hBsm hBb').mono hFastBound
  have hCarrier' := hJ' j ho hv hT₀ hεp hεlt.le hRₜ' heR
    (heR.symm ▸ hϱδ.trans (hδ.2.trans hdt')) hG hlG hBudget.carrier_gate hb₀ hTube (hRate j) hArea hU
    (hInner j).1 ((hInner j).2.2 (U := U) (ϱ := ϱ) hU)
  have huR : PhysicalJet V ε T₀ (2*m) (fun z ↦ gpResidual ε T₀ (U z.2.2) z.1 z.2.1) (ε^2*Q) :=
    (hCarrier'.2.of_le_order (by omega : 2*m ≤ j)).mono
      (by rw [mul_comm (ε^2)]; exact mul_le_mul_of_nonneg_right hBudget.residual_le (sq_nonneg _))
  have hRes := (hHm' (2*m) (ε := ε) (T := T₀) (G := Q) (V := V) (a := A') (b := B')
    (u := U) ho hεp hεlt.le hT₀ hBudget.one_le (hlG.trans hBudget.log_le) hcε
    hBudget.dress_gate (hj.symm ▸ hAJ) (hj.symm ▸ hBJ)
    (hj.symm ▸ hCarrier'.1.mono hBudget.carrier_le) huR).2
  have hOutput : C m R₀ * |Real.log ε|^k m R₀ = H₀ := by
    change (Λ m R₀*D)^k m R₀ * |Real.log ε|^k m R₀ = (Λ m R₀*(D*|Real.log ε|))^k m R₀
    rw [← mul_assoc (Λ m R₀) D _, mul_pow (Λ m R₀*D)]
  dsimp only
  rw [hOutput]
  refine ⟨?_,?_,?_,?_,?_⟩
  · change OnJets V m (fun p x τ ↦ FarResidual.rescale c (A' p) x (c*τ)) _
    rw [rescale_fast hc]
    exact slab_jets_mono hmj hWaveH hAb'
  · change OnJets V m (fun p x τ ↦ FarResidual.rescale c (B' p) x (c*τ)) _
    rw [rescale_fast hc]
    exact slab_jets_mono hmj hWaveH hBb'
  · exact dressed_mixed (W := W) ho hεp hT₀ hc hBudget.one_le
      (hcG.trans hBudget.log_le) hBudget.mixed_le hRes
  · have hSize := mul_le_mul_of_nonneg_left hWaveQ (sq_nonneg ε)
    have hWt (x : ℝ³) : 0 ≤ (Wave.bracket x)⁻¹ :=
      inv_nonneg.mpr (zero_le_one.trans (Wave.one_le_bracket x))
    have hHb' (p : P) (hp : p ∈ V) : Cubic (T₀/c) 0 (ε^2*Q) (H p) :=
      (FarSourceFamily.onJets_value hHb hp).mono (Nat.zero_le _) hSize Wave.weight_nonneg
    have hAw (p : P) (hp : p ∈ V) :
        Weighted (T₀/c) 3 (ε^2*Q) (fun x ↦ (Wave.bracket x)⁻¹) (A' p) :=
      (FarSourceFamily.onJets_value hAb hp).mono (by omega : 3 ≤ j+1) hSize hWt
    have hBw (p : P) (hp : p ∈ V) :
        Weighted (T₀/c) 2 (ε^2*Q) (fun x ↦ (Wave.bracket x)⁻¹) (B' p) :=
      (FarSourceFamily.onJets_value hBb hp).mono (by omega : 2 ≤ j) hSize hWt
    exact hHf' m (ε := ε) (T := T₀) (G := Q) (S := H₀) (V := V)
      (γ := γ) (e₁ := e₁) (e₂ := e₂) (ζ := ζ) (U := U) (n := j+j+3)
      ho hεp hεlt hT₀ hBudget.one_le (hlG.trans hBudget.log_le) hBudget.far_gate hBudget.far_le
      (by omega) (hγ m) hPer hArea hζ hU.outer hHb' hFsm hAw hBw
  · have hrad : r ≤ 7/16*Rₜ := hBudget.radius_le
    have hrR : r ≤ Rₜ := by linarith only [hrad,hRₜp]
    have hb₀' : 0 ≤ b₀ := zero_le_one.trans hb₀
    let Ξ := cutProfile Rₜ (innerCorrection hw L ε (δ/ε) lam γ e₁ e₂)
    have hPhaseSym : IsSymbol m (ε*b₀) 1 (uSet K) (ball 0 Rₜ)
        (FirstApproximationFamily.cutPhase ε Φ β) :=
      (hInner j).2.1.mono hmj le_rfl
    have hCorrSym : IsFieldSymbol w m (ε*b₀) 0 (-1) (uSet K) Rₜ Ξ :=
      TubeComparison.field_mono (hInner j).1.correction hmj le_rfl
    have hCoeff := (hHc' m (V := V) (ε := ε) (T := T₀) (R := Rₜ) (R₀ := r)
      (D := b₀) (E := b₀) (Φ := Φ) (β := β) (Ξ := Ξ)
      ho hT₀ hεp hRₜ' hr hrR hb₀' hb₀' hPhaseSym hCorrSym).mono hBudget.coefficient_le
    have hOut : ∀ p ∈ V, ∀ x t, t ∈ Icc 0 T₀ → ‖Complex.I * (ψ₁ p x t : ℂ) - ψ₂ p x t‖ ≤ ε^2*Q :=
      outer_factor_bound (a := A') (b := B') hc hBudget.wave_le hAb' hBb'
    exact inner_expansion (V := V) (L := L) (ε := ε) (T := T₀) (R := Rₜ) (ϱ := ϱ)
      (r := r) (R₀ := R₀) (B := b₀) (Q := Q) (H := H₀) (C := He m R₀) (m := m)
      (γ := γ) (e₁ := e₁) (e₂ := e₂) (Φ := Φ) (β := β) (Ξ := Ξ) (U := U) (a := ψ₁) (b := ψ₂)
      ho hT₀ hεp (le_max_left R₀ 0) hBudget.background_le hBudget.expansion_le
      hU hPhaseSym hCorrSym hCoeff hOut (fun {γp e₁p e₂p Φp βp Ξp Up ap bp} hu hφ hξ hz ↦
        (hHe' m R₀ (L := L) (ε := ε) (R := Rₜ) (T := T₀) (ϱ := ϱ) (G := Q)
          (γ := γp) (e₁ := e₁p) (e₂ := e₂p) (Φ := Φp) (β := βp) (Ξ := Ξp)
          (u := Up) (a := ap) (b := bp) hT₀ hεp hεlt.le hRₜ' hrad hBudget.one_le
          hBudget.expansion_gate hu hφ hξ hz).2)

end GPFilament
