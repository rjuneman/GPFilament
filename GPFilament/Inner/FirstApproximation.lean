/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.FirstApproximationBounds
public import GPFilament.Inner.FirstApproximationGeometry
import GPFilament.Approximation.SeedCurveScales
import GPFilament.Approximation.ChartForcingInputs
import GPFilament.Curve.CoordinateGeometry

/-! # The first global approximation over the corrected curve -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament

open FirstApproximation PhaseKernel ChartForcing ModulationTime SeedCurve

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 650000 in
/-- I7 (Proposition 5.6): the first global approximation `U` over a curve of the corrected motion law. In the tube it is the inner field, outside the phase of the curve, both with the outer factor
`exp (iψ₁ - ψ₂)`. The time is `t`; the derivatives of `ψ₁`, `ψ₂` and of the residual are taken in `x` and the fast time `τ = t/c`. -/
theorem first_improvement {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀) {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T₀ R 𝔞 δ 𝔠 b) (hc₀ : ∀ r ≥ 1, |coreConstant w r| ≤ c₀) :
    ∃ r₁ > 0, ∀ r₀ ∈ Ioc 0 r₁, ∀ N : ℕ → ℝ, ∃ ρₘ > 0, ∀ ρ₀ ∈ Ioc 0 ρₘ, ∃ d > 0, ∀ δ ∈ Ioc 0 d, ∀ ϱ ∈ Ioc 0 (4 / 5 * δ), ∃ (p : ℕ → ℝ → ℕ) (C e : ℕ → ℝ → ℝ), (∀ m R₀, 0 < e m R₀) ∧ ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
      ∀ {u : ℝ → ℝ → ℝ² × ℝ} {g : ℝ → ℝ → ℝ} {lam : ℝ → ℝ}, IsGraphFamily L r₀ (Icc 0 T₀) u → IsChartFamily L ρ₁ (Icc 0 T₀) b u g lam → (∀ j, IsBoundedFamily j N (Icc 0 T₀) u) →
      (∀ s, ∀ t ∈ Icc 0 T₀, chartDefect L 1 |Real.log ε|⁻¹ (coreConstant w (δ / ε)) T₀ 𝔾 b u g lam 0 s t = 0) →
        ∃ (n : ℤ) (Φ : ℝ → ℝ → ℝ² → ℝ) (βₐ : ℝ → ℝ → ℝ) (ψ₁ ψ₂ : ℝ³ → ℝ → ℝ) (V : ℝ³ → ℝ → ℂ),
          let c : ℝ := ε * |Real.log ε| / √2
          let Rₜ : ℝ := 5 * ϱ / (4 * ε)
          let 𝒢 := turnedGeometry L n b u g lam
          let γ : ℝ → ℝ → ℝ³ := fun s t ↦ (𝒢 s t).1
          let e₁ : ℝ → ℝ → ℝ³ := fun s t ↦ (𝒢 s t).2.1
          let e₂ : ℝ → ℝ → ℝ³ := fun s t ↦ (𝒢 s t).2.2
          let Y : ℝ × ℝ → ℝ² → ℝ³ := fun v y ↦ tubePoint (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 (ε • y)
          let ψ : ℝ³ → ℝ → ℂ := fun x t ↦ Complex.I * ψ₁ x t - ψ₂ x t
          IsRelativePhase L ρ₀ (Icc 0 T₀) γ e₁ e₂ Φ βₐ ∧ ContDiffOn ℝ ∞ (uncurry V) (univ ×ˢ Icc 0 T₀) ∧ ContDiffOn ℝ ∞ (uncurry ψ₁) (univ ×ˢ Icc 0 T₀) ∧ ContDiffOn ℝ ∞ (uncurry ψ₂) (univ ×ˢ Icc 0 T₀) ∧
          (∀ v ∈ (univ : Set ℝ) ×ˢ Icc 0 T₀, ∀ y ∈ Metric.ball 0 Rₜ,
            V (Y v y) v.2 = Complex.exp (innerExponent w ε Rₜ Φ βₐ v y + ψ (Y v y) v.2) * innerFactor w (cutProfile Rₜ (innerCorrection hw L ε (δ / ε) lam γ e₁ e₂) v) y) ∧
          (∀ x, ∀ t ∈ Icc 0 T₀, (∀ s, 2 / 3 * ϱ ≤ ‖x - γ s t‖) → V x t = loopPhase L (γ · t) x * Complex.exp (ψ x t)) ∧
          (∀ t ∈ Icc 0 T₀, ∀ s, V (γ s t) t = 0) ∧ ∀ (m : ℕ) (R₀ : ℝ), ε < e m R₀ →
            let H : ℝ := C m R₀ * |Real.log ε| ^ p m R₀
            HasSlabBound (T₀ / c) m (ε ^ 2 * H) (fun x τ ↦ ψ₁ x (c * τ)) ∧ HasSlabBound (T₀ / c) m (ε ^ 2 * H) (fun x τ ↦ ψ₂ x (c * τ)) ∧
            (∀ i j : ℕ, i + j ≤ m → ∀ x, ∀ τ ∈ Icc 0 (T₀ / c),
              ‖iteratedFDeriv ℝ j (fun x' ↦ iteratedDerivWithin i (fun τ' ↦ gpResidual ε T₀ V x' (c * τ')) (Icc 0 (T₀ / c)) τ) x‖ ≤ ε ^ 2 * H / ε ^ j) ∧
            (∀ x, ∀ t ∈ Icc 0 T₀, (∀ s, 5 / 4 * ϱ ≤ ‖x - γ s t‖) → ‖gpResidual ε T₀ V x t‖ ≤ H * (ε ^ 4 / (1 + ‖x‖) ^ 4 + ε ^ 5 / (1 + ‖x‖))) ∧
            ∃ Φ₁ : ℝ × ℝ → ℝ² → ℂ, ContDiffOn ℝ ∞ (uncurry Φ₁) ((univ ×ˢ Icc 0 T₀) ×ˢ Metric.ball 0 R₀) ∧ ∀ v ∈ (univ : Set ℝ) ×ˢ Icc 0 T₀, ∀ y ∈ Metric.ball (0 : ℝ²) R₀,
              (∀ k ≤ m, ‖iteratedFDerivWithin ℝ k (uncurry Φ₁) ((univ ×ˢ Icc 0 T₀) ×ˢ Metric.ball 0 R₀) (v, y)‖ ≤ H) ∧
              ‖V (Y v y) v.2 - Complex.exp (Complex.I * βₐ v.1 v.2) * (GLSolvability.vortex w y + ε * Φ₁ v y)‖ ≤ ε ^ 2 * H := by
  classical
  have hL : 0 < L := Fact.out
  have hc₀' := (abs_nonneg _).trans (hc₀ 1 le_rfl)
  have hBG := hb 0 ⟨le_rfl,zero_le_one⟩ 0 (by simpa only [abs_zero] using hc₀')
  have h0 : (0:ℝ) ∈ Icc 0 T₀ := ⟨le_rfl,hT₀.le⟩
  have hR : 0 < R := zero_lt_one.trans
    (Coordinate.background_bound_one (hBG.slice 0 h0).1 (hBG.slice 0 h0).2)
  obtain ⟨rV,hrV,hVel⟩ := unforced_curve hR h𝔾
  obtain ⟨rG,hrG,m₀,hm₀,hPhase⟩ := phase_geometry hT₀ h𝔾 hb hc₀'
  refine ⟨min rV rG,lt_min hrV hrG,?_⟩
  intro r₀ hr₀ N
  obtain ⟨M,C₀,ρₘ,hρₘ,hPhase⟩ := hPhase N
  refine ⟨ρₘ,hρₘ,?_⟩
  intro ρ₀ hρ₀
  obtain ⟨d,hd,hd₁,hConstruct,hBounds⟩ := curve_bounds (L := L) hw hm₀ hρ₀.1 M C₀
  refine ⟨d,hd,?_⟩
  intro δ hδ ϱ hϱ
  have hϱd : ϱ ≤ d := by linarith [hδ.2,hϱ.2]
  obtain ⟨D,hD,hScales⟩ := base_scales hT₀ hδ.1 (hδ.2.trans hd₁) hϱ.1 hϱ.2
  choose p C hC hB using fun m R₀ ↦ hBounds hϱ.1 hϱd m R₀
  let C' (m : ℕ) (R₀ : ℝ) := C m R₀*D^(p m R₀)
  have hGate (m : ℕ) (R₀ : ℝ) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ε*(C m R₀*(D*|Real.log ε|)^(p m R₀)) ≤ 1 := by
    have H := (epsilon_powlog_tendsto (C' m R₀) (p m R₀)).eventually_lt_const
      (show (0:ℝ) < 1 by norm_num)
    filter_upwards [H] with ε h
    exact (le_of_eq (by dsimp [C']; rw [mul_pow]; ring :
      ε*(C m R₀*(D*|Real.log ε|)^(p m R₀)) =
      C' m R₀*|Real.log ε|^(p m R₀)*ε)).trans h.le
  have hE (m : ℕ) (R₀ : ℝ) := mem_nhdsGT_iff_exists_Ioo_subset.mp (hGate m R₀)
  choose e he hSmall using hE
  have hEps : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < δ/8 ∧ 2 ≤ |Real.log ε| := by
    have he := Ioo_mem_nhdsGT (div_pos hδ.1 (by norm_num : (0:ℝ) < 8))
    filter_upwards [he,log_abs_tendsto.eventually_ge_atTop (2:ℝ)] with ε hε hlog
    exact ⟨hε.2,hlog⟩
  obtain ⟨ε₁,hε₁,h₁⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hScales.and hEps)
  refine ⟨p,C',e,he,min ε₁ (e 0 1),lt_min hε₁ (he 0 1),?_⟩
  intro ε hε u g lam hGraph hChart hN hDef
  have hε' : ε ∈ Ioo 0 ε₁ := ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
  obtain ⟨hs,hε₈,hl⟩ := h₁ hε'
  let c := FarResidual.scale ε
  let Rₜ := 5*ϱ/(4*ε)
  let G := D*|Real.log ε|
  change 0 < ε ∧ ε ≤ 1/3 ∧ 0 < c ∧ 0 < T₀/c ∧ c*(T₀/c) = T₀ ∧
      0 < ϱ ∧ 5*ϱ/4 ≤ δ ∧ Rₜ ≤ δ/ε ∧ 20 ≤ Rₜ ∧
      1 ≤ δ/ε ∧ |Real.log ε|⁻¹ ∈ Ioc 0 1 ∧
      1 ≤ G ∧ |Real.log ε| ≤ G ∧ ε*(1+T₀/c) ≤ G ∧ Real.log (2+T₀/c) ≤ G ∧
      Real.log Rₜ ≤ G ∧ 1 ≤ G*ϱ ∧ ε*G ≤ 1 ∧ ε*(1+Rₜ) ≤ G ∧ 1 ≤ G*ε*Rₜ at hs
  obtain ⟨hεp,hε₃,hc,hT',hct,_,_,hRR,hR,hR₁,hα,hG,hlG,_,hLog,hLogR,_,hεG,hεR,hGR⟩ := hs
  have hε₂ : ε ≤ 1/2 := by linarith
  have hεlt : ε < 1 := by linarith
  have hcε : ε ≤ c := by
    apply (le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2))).mpr
    have hs : √(2:ℝ) ≤ 2 := by norm_num
    exact mul_le_mul_of_nonneg_left (hs.trans hl) hεp.le
  have hα' : |Real.log ε|⁻¹ ∈ Icc (0:ℝ) 1 := ⟨hα.1.le,hα.2⟩
  have hcore := hc₀ (δ/ε) hR₁
  have hBack := hb _ hα' _ hcore
  have hGraphV := graph_small_mono hGraph (hr₀.2.trans (min_le_left _ _))
  have hGraphG := graph_small_mono hGraph (hr₀.2.trans (min_le_right _ _))
  obtain ⟨hSpeed,hZero⟩ := hVel (w := w) (T := T₀) (𝔞 := 𝔞) (ε := ε) (R₁ := δ/ε)
    (b := b) (u := u) (g := g) (lam := lam) hT₀ hεp hεlt hBack (hN 0).smooth hGraphV hChart hDef
  obtain ⟨n,Φ,β,hΦ,hTube,hΦb⟩ := hPhase ρ₀ hρ₀ (a := |Real.log ε|⁻¹)
    (q := coreConstant w (δ/ε)) (u := u) (g := g) (lam := lam) hα' hcore hGraphG hChart hN
  let 𝒢 := turnedGeometry L n b u g lam
  let γ (s t : ℝ) := (𝒢 s t).1
  let e₁ (s t : ℝ) := (𝒢 s t).2.1
  let e₂ (s t : ℝ) := (𝒢 s t).2.2
  have hSpeed' : IsConstantSpeedFamily L T₀ γ := hSpeed
  have hDef' : IsZeroDefect w L ε (δ/ε) T₀ lam γ e₁ e₂ :=
    fun s t ht ↦ hZero n (x := (s,t)) ⟨mem_univ s,ht⟩
  have hSpeedEq (t : ℝ) (ht : t ∈ Icc 0 T₀) : speed γ t = lam t :=
    (hTube 0).framed t ht |>.speed 0
  have hFrame (t : ℝ) (ht : t ∈ Icc 0 T₀) :
      IsFramedCurve (speed γ t) (γ · t) (e₁ · t) (e₂ · t) := by
    rw [hSpeedEq t ht]
    exact (hTube 0).framed t ht
  have hArea := area_of_zero_defect (δ := δ) (w := w) (γ := γ) (e₁ := e₁) (e₂ := e₂)
    hT₀ hεp hεlt hSpeed' hFrame (fun t ht s ↦ by
      rw [hSpeedEq t ht]
      exact hDef' s t ht)
  have heR : ε*Rₜ = 5*ϱ/4 := by dsimp [Rₜ]; field_simp [hεp.ne']
  have hδeq : ε*(δ/ε) = δ := by rw [mul_comm,div_mul_cancel₀ _ hεp.ne']
  have hScale : IsStageScale G ε Rₜ (Icc 0 T₀) := ⟨convex_Icc 0 T₀,uniqueDiffOn_Icc hT₀,
    hG,hεp,hεG,hR,hεR,hGR,hLogR⟩
  obtain ⟨U,ζ,hU,hζ⟩ := hConstruct hT₀ hε₂ hlG hRR hδeq hδ.2 hϱ.1 hϱ.2 heR
    hScale hTube hΦ hΦb hDef'
  let H := fastAmplitude L T₀ ε ϱ γ ζ
  let F := fastSource L T₀ ε ϱ γ ζ
  let ψ₁ := FarResidual.rescale c (kirchhoff F)
  let ψ₂ := FarResidual.rescale c (waveAmplitude ε (T₀/c) H F)
  let V := outerCorrection U ψ₁ ψ₂
  have hAll (m : ℕ) (R₀ : ℝ) (he₀ : ε < e m R₀) :
      FarSource.Smooth T₀ ψ₁ ∧ FarSource.Smooth T₀ ψ₂ ∧
        ApproximationBounds w ε T₀ ϱ γ e₁ e₂ β ψ₁ ψ₂ V m R₀ (C m R₀*G^(p m R₀)) :=
    hB m R₀ hT₀ hε₂ hlG hRR hδeq hδ.2 heR hScale hcε hLog
      (hSmall m R₀ ⟨hεp,he₀⟩) hTube hΦ hΦb hDef' hArea hU hζ
  obtain ⟨hψ₁,hψ₂,_⟩ := hAll 0 1 (hε.2.trans_le (min_le_right _ _))
  have hVs : ContDiffOn ℝ ∞ (uncurry V) (univ ×ˢ Icc 0 T₀) :=
    FarResidual.correction_smooth hU.smooth hψ₁ hψ₂
  refine ⟨n,Φ,β,ψ₁,ψ₂,V,hΦ,hVs,hψ₁,hψ₂,?_ ,?_ ,?_ ,?_⟩
  · intro v hv y hy
    change U _ _ * _ = _
    rw [hU.inner v.1 v.2 hv.2 y hy,Complex.exp_add]
    ring
  · intro x t ht hx
    change U x t * _ = _
    rw [hU.outer x t ht hx]
  · intro t ht s
    have hR₁' : 8 ≤ δ/ε := (le_div_iff₀ hεp).mpr (by linarith)
    change U (γ s t) t * _ = 0
    rw [centre_of_carrier hw (by linarith : 0 < Rₜ) hR₁' hU t ht s,zero_mul]
  · intro m R₀ he₀
    have H := (hAll m R₀ he₀).2.2
    have hBudget : C m R₀*G^(p m R₀) = C' m R₀*|Real.log ε|^(p m R₀) := by
      simp only [G,C',mul_pow,mul_assoc]
    rw [hBudget] at H
    exact H

end GPFilament
