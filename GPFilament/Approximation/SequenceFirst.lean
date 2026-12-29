/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.FirstApproximationBounds
public import GPFilament.Inner.FirstApproximationGeometry
public import GPFilament.Approximation.SequenceFirstProfile
public import GPFilament.Approximation.SequenceGeometry
import GPFilament.Conclusion.TerminalCurveGeometry
import GPFilament.Approximation.SeedCurveScales
import GPFilament.Inner.FirstApproximationCurve
import GPFilament.Approximation.ChartForcingInputs
import GPFilament.Curve.CoordinateGeometry

/-! # The first approximation with centred normal derivative estimates -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament.Approximation.Sequence

open FirstApproximation PhaseKernel ChartForcing ModulationTime SeedCurve FarSource InnerField

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 1000000 in
theorem first_stage {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀) {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T₀ R 𝔞 δ 𝔠 b) (hc₀ : ∀ r ≥ 1, |coreConstant w r| ≤ c₀) :
    ∃ r₁ > 0, ∀ r₀ ∈ Ioc 0 r₁, ∀ N : ℕ → ℝ, ∃ ρₘ : ℝ, 0 < ρₘ ∧ ∀ ρ₀ ∈ Ioc 0 ρₘ, ∃ d > 0, ∀ δ ∈ Ioc 0 d, ∀ ϱ ∈ Ioc 0 (4 / 5 * δ), ∃ (p q : ℕ → ℝ → ℕ) (C H e : ℕ → ℝ → ℝ), (∀ m R₀, 0 < e m R₀) ∧ (∀ m R₀, 0 ≤ H m R₀) ∧ ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
      ∀ {u : ℝ → ℝ → ℝ² × ℝ} {g : ℝ → ℝ → ℝ} {lam : ℝ → ℝ}, IsGraphFamily L r₀ (Icc 0 T₀) u → IsChartFamily L ρ₁ (Icc 0 T₀) b u g lam → (∀ j, IsBoundedFamily j N (Icc 0 T₀) u) →
      (∀ s, ∀ t ∈ Icc 0 T₀, chartDefect L 1 |Real.log ε|⁻¹ (coreConstant w (δ / ε)) T₀ 𝔾 b u g lam 0 s t = 0) →
        ∃ D : TerminalStage, D.Γ = (fun s t ↦ (chartGeometry L b u g lam s t).1) ∧
          IsConstantSpeedFamily L T₀ D.Γ ∧ IsOrientedNormalFrame L T₀ D.Γ D.e₁ D.e₂ ∧
          ContDiffOn ℝ ∞ (uncurry D.U) (univ ×ˢ Icc 0 T₀) ∧
          ContDiffOn ℝ ∞ (uncurry D.β) (univ ×ˢ Icc 0 T₀) ∧
          (∀ t ∈ Icc 0 T₀, ∀ s, D.U (D.Γ s t) t = 0) ∧
          (∀ (m : ℕ) (R₀ : ℝ), ε < e m R₀ → ∀ j ≤ m, ∀ t ∈ Icc 0 T₀, ∀ x,
            ‖iteratedFDeriv ℝ j (gpResidual ε T₀ D.U · t) x‖ ≤ C m R₀ * |Real.log ε| ^ p m R₀ * ε^2 / ε^j) ∧
          ∀ (m : ℕ) (R₀ : ℝ), ε < e m R₀ → max 1 R₀ ≤ 7/16*(5*ϱ/(4*ε)) →
            ∀ t ∈ Icc 0 T₀, ∀ s,
              JetBound m (ball (0:ℝ²) (max 1 R₀)) (fun y ↦ D.profile ε s t y - GLSolvability.vortex w y)
                (H m R₀ * ε * |Real.log ε| ^ q m R₀) := by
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
  obtain ⟨di,hdi,hInner⟩ := inner_estimates (L := L) hw hm₀ hρ₀.1 M C₀
  choose pi Ci hCi hInner using hInner
  choose Co Qo hCo hQo hCore using fun m R₀ ↦ first_profile_jet hw m
    (zero_lt_one.trans_le (le_max_left 1 R₀))
  refine ⟨min d di,lt_min hd hdi,?_⟩
  intro δ hδ ϱ hϱ
  have hδd : δ ≤ d := hδ.2.trans (min_le_left _ _)
  have hδi : δ ≤ di := hδ.2.trans (min_le_right _ _)
  have hϱd : ϱ ≤ d := by linarith [hδd,hϱ.2]
  obtain ⟨D,hD,hScales⟩ := base_scales hT₀ hδ.1 (hδd.trans hd₁) hϱ.1 hϱ.2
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
  let q (m : ℕ) (R₀ : ℝ) := max (p m R₀) (pi m)
  let A (m : ℕ) (R₀ : ℝ) := max 0 (C' m R₀) + Ci m * D^(pi m)
  have hA (m : ℕ) (R₀ : ℝ) : 0 ≤ A m R₀ := by
    dsimp only [A]
    have := zero_lt_one.trans_le (hCi m)
    positivity
  have hSmallCore (m : ℕ) (R₀ : ℝ) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      Qo m R₀ * ε * (A m R₀ * |Real.log ε|^(q m R₀)) ≤ 1 := by
    filter_upwards [(epsilon_powlog_tendsto (Qo m R₀*A m R₀) (q m R₀)).eventually_lt_const zero_lt_one]
      with ε h
    convert h.le using 1
    ring
  choose ec hec hsc using fun m R₀ ↦ mem_nhdsGT_iff_exists_Ioo_subset.mp (hSmallCore m R₀)
  let E (m : ℕ) (R₀ : ℝ) := min (e m R₀) (ec m R₀)
  let H (m : ℕ) (R₀ : ℝ) := Co m R₀*A m R₀
  refine ⟨p,q,C',H,E,fun m R₀ ↦ lt_min (he m R₀) (hec m R₀),
    fun m R₀ ↦ mul_nonneg (hCo m R₀) (hA m R₀),
    min ε₁ (e 0 1),lt_min hε₁ (he 0 1),?_⟩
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
  obtain ⟨U,ζ,hU,hζ⟩ := hConstruct hT₀ hε₂ hlG hRR hδeq hδd hϱ.1 hϱ.2 heR
    hScale hTube hΦ hΦb hDef'
  let amp := fastAmplitude L T₀ ε ϱ γ ζ
  let F := fastSource L T₀ ε ϱ γ ζ
  let ψ₁ := FarResidual.rescale c (kirchhoff F)
  let ψ₂ := FarResidual.rescale c (waveAmplitude ε (T₀/c) amp F)
  let V := outerCorrection U ψ₁ ψ₂
  have hAll (m : ℕ) (R₀ : ℝ) (he₀ : ε < e m R₀) :
      FarSource.Smooth T₀ ψ₁ ∧ FarSource.Smooth T₀ ψ₂ ∧
        ApproximationBounds w ε T₀ ϱ γ e₁ e₂ β ψ₁ ψ₂ V m R₀ (C m R₀*G^(p m R₀)) :=
    hB m R₀ hT₀ hε₂ hlG hRR hδeq hδd heR hScale hcε hLog
      (hSmall m R₀ ⟨hεp,he₀⟩) hTube hΦ hΦb hDef' hArea hU hζ
  obtain ⟨hψ₁,hψ₂,_⟩ := hAll 0 1 (hε.2.trans_le (min_le_right _ _))
  have hVs : ContDiffOn ℝ ∞ (uncurry V) (univ ×ˢ Icc 0 T₀) :=
    FarResidual.correction_smooth hU.smooth hψ₁ hψ₂
  let E₀ : TerminalStage := ⟨V,γ,e₁,e₂,fun s t ↦ β s t + ψ₁ (γ s t) t⟩
  obtain ⟨_,hFrame'⟩ := TerminalCurve.physical_frame hL hm₀ (c := 1) zero_lt_one (hTube 0)
  have hFrame : IsOrientedNormalFrame L T₀ γ e₁ e₂ := by
    simpa only [one_mul,div_one] using hFrame'
  have hβs : ContDiffOn ℝ ∞ (uncurry E₀.β) (univ ×ˢ Icc 0 T₀) :=
    axis_phase_smooth (γ := γ) (β := β) (ψ := ψ₁) (hTube 0).curve.smooth hΦ.smooth_axis hψ₁
  refine ⟨E₀,rfl,hSpeed',hFrame,hVs,hβs,?_,?_,?_⟩
  · intro t ht s
    have hR₁' : 8 ≤ δ/ε := (le_div_iff₀ hεp).mpr (by linarith)
    change U (γ s t) t * _ = 0
    rw [centre_of_carrier hw (by linarith : 0 < Rₜ) hR₁' hU t ht s,zero_mul]
  · intro m R₀ hE j hj t ht x
    have hSmall' := hE.trans_le (min_le_left _ _)
    have H := (hAll m R₀ hSmall').2.2.2.2.1 0 j (by simpa only [zero_add] using hj)
      x (t/c) (FarResidual.div_mem hc (by rw [hct]; exact ht))
    rw [show (fun x' ↦ iteratedDerivWithin 0 (fun τ' ↦ gpResidual ε T₀ V x' (c*τ'))
        (Icc 0 (T₀/c)) (t/c)) = (gpResidual ε T₀ V · t) by
      funext y
      simp only [iteratedDerivWithin_zero,mul_div_cancel₀ _ hc.ne']] at H
    rw [show C m R₀*G^(p m R₀) = C' m R₀*|Real.log ε|^(p m R₀) by
      simp only [G,C',mul_pow,mul_assoc]] at H
    convert H using 1
    ring
  · intro m R₀ hm hRcore t ht s
    have he' : ε < e m R₀ := hm.trans_le (min_le_left _ _)
    have hεec : ε ∈ Ioo 0 (ec m R₀) := ⟨hεp,hm.trans_le (min_le_right _ _)⟩
    let B := A m R₀*|Real.log ε|^(q m R₀)
    have hB : 0 ≤ B := mul_nonneg (hA m R₀) (pow_nonneg (abs_nonneg _) _)
    have hCI : Ci m*G^(pi m) ≤ B := by
      rw [show Ci m*G^(pi m) = (Ci m*D^(pi m))*|Real.log ε|^(pi m) by
        simp only [G,mul_pow,mul_assoc]]
      apply mul_le_mul
      · exact le_add_of_nonneg_left (le_max_left _ _)
      · exact pow_le_pow_right₀ (by linarith) (le_max_right _ _)
      · positivity
      · exact hA m R₀
    have hCO : C m R₀*G^(p m R₀) ≤ B := by
      rw [show C m R₀*G^(p m R₀) = C' m R₀*|Real.log ε|^(p m R₀) by
        simp only [G,C',mul_pow,mul_assoc]]
      exact (mul_le_mul_of_nonneg_right (le_max_right 0 (C' m R₀)) (by positivity)).trans
        (mul_le_mul (le_add_of_nonneg_right (by have := hCi m; positivity))
          (pow_le_pow_right₀ (by linarith) (le_max_left _ _)) (by positivity) (hA _ _))
    let point (y : ℝ²) := tubePoint (γ · t) (e₁ · t) (e₂ · t) s (ε • y)
    let ζ₁ (y : ℝ²) := ψ₁ (point y) t
    let ζ₂ (y : ℝ²) := ψ₂ (point y) t
    obtain ⟨_,_,hψj₁,hψj₂,_⟩ := hAll m R₀ he'
    have hF := (hTube 0).framed t ht
    have hZ₁ : JetBound m (ball (0:ℝ²) (max 1 R₀)) ζ₁ (ε^2*B) :=
      (outer_profile_jet (ψ := ψ₁) hT₀ hc hεp.le hεlt.le ht hF hψ₁ hψj₁).mono
        (mul_le_mul_of_nonneg_left hCO (sq_nonneg _))
    have hZ₂ : JetBound m (ball (0:ℝ²) (max 1 R₀)) ζ₂ (ε^2*B) :=
      (outer_profile_jet (ψ := ψ₂) hT₀ hc hεp.le hεlt.le ht hF hψ₂ hψj₂).mono
        (mul_le_mul_of_nonneg_left hCO (sq_nonneg _))
    obtain ⟨hbg,hcut,_⟩ := hInner m hT₀ hε₂ hlG hRR
      (hδeq.trans_le hδi) hScale hTube hΦ hΦb hDef'
    have hb' := mul_le_mul_of_nonneg_left hCI hεp.le
    have hJ := hCore m R₀ (s := s) hT₀ ht hεp hεlt.le (by linarith : 5 ≤ Rₜ) hRcore hB (hsc m R₀ hεec)
      (hcut.mono le_rfl hb') (TubeComparison.field_mono hbg.correction le_rfl hb') hZ₁ hZ₂
    have hB' : Co m R₀*ε*B = H m R₀*ε*|Real.log ε|^(q m R₀) := by dsimp only [B,H]; ring
    rw [hB'] at hJ
    refine hJ.congr ?_
    intro y hy
    have hy' : y ∈ ball (0:ℝ²) Rₜ := ball_subset_ball (by linarith) hy
    have hU' := hU.inner s t ht y hy'
    have hV' : V (point y) t =
        Complex.exp (innerExponent w ε Rₜ Φ β (s,t) y +
          (Complex.I * ζ₁ y - ζ₂ y)) *
          innerFactor w (cutProfile Rₜ (innerCorrection hw L ε (δ / ε) lam γ e₁ e₂) (s,t)) y := by
      change U (point y) t * Complex.exp (Complex.I * ζ₁ y - ζ₂ y) = _
      rw [show U (point y) t = _ from hU',Complex.exp_add]
      ring
    have hζ₀ : ζ₁ 0 = ψ₁ (γ s t) t := by simp [ζ₁,point,tubePoint]
    change Complex.exp (-(Complex.I * (β s t + ψ₁ (γ s t) t : ℝ))) * V (point y) t - _ = _
    rw [hV',hζ₀]

end GPFilament.Approximation.Sequence
