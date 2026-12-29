/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Conclusion.StageTerminal
import GPFilament.Conclusion.TerminalFieldAxis
import GPFilament.Conclusion.TerminalFieldSpatial
import GPFilament.Conclusion.TerminalFieldCore
import GPFilament.Conclusion.TerminalFieldExterior
import GPFilament.Conclusion.TerminalFieldCoordinates
import GPFilament.Approximation.StageResidualLocal
import GPFilament.Approximation.StageResidualGeometry
import GPFilament.Approximation.StageResidualBackground
import GPFilament.Approximation.StageResidualSymbols
import GPFilament.Approximation.TubeStepSize
import GPFilament.Approximation.CycleWaveBounds

/-! # The phase, profile and spatial estimates of the terminal field -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace

namespace GPFilament

open TerminalField StageResidual PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 4000000 in
set_option maxSynthPendingDepth 12 in
/-- A10: the field of a stage. It vanishes on the curve and is there, without the phase at the curve, the vortex up to `ε`. Its modulus is bounded below by that of the vortex. Away from the curve it has
nearly the modulus one, and the gradient of its phase is nearly the Biot–Savart field. -/
theorem terminal_field {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀) {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T₀ R 𝔞 δ 𝔠 b) (hc₀ : ∀ r ≥ 1, |coreConstant w r| ≤ c₀) :
    ∃ r₁ > 0, ∀ r₀ ∈ Ioc 0 r₁, ∀ N : ℕ → ℝ, ∀ ρ₀ > 0, ∀ C₀ : ℕ → ℝ, ∃ d > 0, ∀ ϱ ∈ Ioc 0 d, ∀ n : ℕ, ∃ (m p : ℕ) (C : ℝ), ∀ {S : StageSetting} {G A : ℝ} {X : StageData}, S.ϱ = ϱ → S.δ ≤ d →
      0 < A → A ≤ S.ε ^ (5 / 4 : ℝ) → C * G ^ p * S.ε ^ (1 / 4 : ℝ) ≤ 1 → IsStageSetting L T₀ r₀ ρ₁ N b m G S → IsStage hw L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m G A X →
        ∃ βₐ : ℝ → ℝ → ℝ, let D := stageTerminal L b S X βₐ
          (ContDiffOn ℝ ∞ (uncurry D.β) (univ ×ˢ Icc 0 T₀) ∧ ∀ t ∈ Icc 0 T₀, Periodic (D.β · t) L ∧ ∀ k ≤ n, 1 ≤ k → ∀ s, |iteratedDeriv k (D.β · t) s| ≤ C * G ^ p) ∧
          (∀ t ∈ Icc 0 T₀, ∀ s, D.U (D.Γ s t) t = 0) ∧
          (∀ k ≤ n, ∀ t ∈ Icc 0 T₀, ∀ s, ∀ y : ℝ², ‖y‖ < S.R / 4 → ‖iteratedFDeriv ℝ k (fun z : ℝ × ℝ² ↦ D.profile S.ε z.1 t z.2 - vortex w z.2) (s, y)‖ ≤ C * G ^ p * S.ε * (1 + ‖y‖)) ∧
          (∀ t ∈ Icc 0 T₀, ∀ x, w (Metric.infDist x (range (D.Γ · t)) / S.ε) / 2 - C * G ^ p * S.ε ≤ ‖D.U x t‖) ∧
          ∀ r ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T₀, ∀ x, r ≤ Metric.infDist x (range (D.Γ · t)) →
            |‖D.U x t‖ - 1| + ‖fderiv ℝ (D.U · t) x - (Complex.I * D.U x t) • Complex.ofRealCLM.comp (innerSL ℝ (loopBiotSavart L (D.Γ · t) x))‖ ≤ C * G ^ p * S.ε / r ^ 3 := by
  classical
  have hL : 0 < L := Fact.out
  obtain ⟨r₁,hr₁,m₀,hm₀,hGeom⟩ := geometry hT₀ h𝔾 hb hc₀
  refine ⟨r₁,hr₁,?_⟩
  intro r₀ hr₀ N ρ₀ hρ C₀
  obtain ⟨M,hM,hGeometry⟩ := hGeom N
  obtain ⟨dTube,hdTube,hTube⟩ := physical_tube_jets hL hm₀ M
  obtain ⟨dSpatial,hdSpatial,CS,hCS,hSpatial⟩ := stage_spatial_bounds hw hL hm₀ M
  let d := min (min dTube dSpatial) (min (1/2) ρ₀)
  have hd : 0 < d := lt_min (lt_min hdTube hdSpatial) (lt_min (by norm_num) hρ)
  have hdT : d ≤ dTube := (min_le_left _ _).trans (min_le_left _ _)
  have hdS : d ≤ dSpatial := (min_le_left _ _).trans (min_le_right _ _)
  have hdH : d ≤ 1/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hdρ : d ≤ ρ₀ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨d,hd,?_⟩
  intro ϱ hϱ n
  let q := max 1 n
  let j := max 7 (q+5)
  let m := j+10
  have hnq : n ≤ q := le_max_right _ _
  have hq₁ : 1 ≤ q := le_max_left _ _
  have hqj : q+5 ≤ j := le_max_right _ _
  obtain ⟨CT,hCT,hLoc⟩ := hTube 1
  obtain ⟨CB,hCB,pB,hBg⟩ := stage_background (L := L) hw hm₀ M C₀ ρ₀ q
  obtain ⟨BI,hBI,pI,hIn⟩ := InnerField.inner_background (P := ℝ) (L := L) hw hm₀ M (C₀ (q+5)) ρ₀ q
  obtain ⟨CP,hCP,hProfile⟩ := small_background_profile hw 1
  obtain ⟨CR,hCR,hCore⟩ := tube_residual_symbol_jet hw 1
  obtain ⟨CA,hCA,hAxis⟩ := terminal_axis (L := L) (m₀ := m₀) M n
  obtain ⟨CC,hCC,hCentre⟩ := centred_profile_bound (L := L) (m₀ := m₀) hw M n
  let H (g : ℝ) := 1+CB*g^pB+BI*g^pI+ |C₀ n| + 2*g
  let V (g : ℝ) := CP*H g
  let P (g : ℝ) := CT*V g
  let Ax (g : ℝ) := (1+CA)*H g
  let Co (g : ℝ) := CC*(H g*g)^n*H g
  let Sp (g : ℝ) := CS*(H g+P g)
  let All (g : ℝ) := 20+32*M 0+V g+Ax g+Co g+Sp g
  let cst : ∀ {a : ℝ}, 0 ≤ a → TubeStep.PolynomialBound (fun _ ↦ a) :=
    @TubeStep.PolynomialBound.const
  let pol := TubeStep.PolynomialBound.id
  have hCB₀ := zero_le_one.trans hCB
  have hCP₀ := zero_le_one.trans hCP
  have hH : TubeStep.PolynomialBound H :=
    ((((cst zero_le_one).add ((cst hCB₀).mul (pol.pow pB))).add ((cst hBI).mul (pol.pow pI))).add
      (cst (abs_nonneg _))).add ((cst (by norm_num : (0:ℝ) ≤ 2)).mul pol)
  have hV : TubeStep.PolynomialBound V := (cst hCP₀).mul hH
  have hP : TubeStep.PolynomialBound P := (cst hCT).mul hV
  have hAx : TubeStep.PolynomialBound Ax := (cst (by positivity : 0 ≤ 1+CA)).mul hH
  have hCo : TubeStep.PolynomialBound Co := ((cst hCC).mul ((hH.mul pol).pow n)).mul hH
  have hSp : TubeStep.PolynomialBound Sp := (cst hCS).mul (hH.add hP)
  have hAll : TubeStep.PolynomialBound All :=
    ((((cst (by positivity [hM 0] : 0 ≤ (20:ℝ)+32*M 0)).add hV).add hAx).add hCo).add hSp
  obtain ⟨C,p,hC,hAll⟩ := hAll
  let p' := max p 1
  refine ⟨m,p',C,?_⟩
  intro S G A X hϱS hδ hA _hA' hGate hS hX
  have hG := hS.logs.1
  have hG₀ := zero_le_one.trans hG
  have hCOne := (hAll 1 le_rfl).2
  rw [one_pow,mul_one] at hCOne
  have hConst20 : 20 ≤ C := by
    dsimp only [All] at hCOne
    linarith only [hCOne,hM 0,TubeStep.PolynomialBound.nonneg hV le_rfl,
      TubeStep.PolynomialBound.nonneg hAx le_rfl,TubeStep.PolynomialBound.nonneg hCo le_rfl,
      TubeStep.PolynomialBound.nonneg hSp le_rfl]
  have hConst32 : 32*M 0 ≤ C := by
    dsimp only [All] at hCOne
    linarith only [hCOne,TubeStep.PolynomialBound.nonneg hV le_rfl,
      TubeStep.PolynomialBound.nonneg hAx le_rfl,TubeStep.PolynomialBound.nonneg hCo le_rfl,
      TubeStep.PolynomialBound.nonneg hSp le_rfl]
  have hCG := (hAll G hG).2.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hG (le_max_left p 1)) hC)
  have hVG := TubeStep.PolynomialBound.nonneg hV hG
  have hAxG := TubeStep.PolynomialBound.nonneg hAx hG
  have hCoG := TubeStep.PolynomialBound.nonneg hCo hG
  have hSpG := TubeStep.PolynomialBound.nonneg hSp hG
  have hPG := TubeStep.PolynomialBound.nonneg hP hG
  have hHG := TubeStep.PolynomialBound.nonneg hH hG
  have hVle : V G ≤ C*G^p' := by
    refine le_trans ?_ hCG
    dsimp only [All]
    linarith only [hM 0,hAxG,hCoG,hSpG]
  have hAxle : Ax G ≤ C*G^p' := by
    refine le_trans ?_ hCG
    dsimp only [All]
    linarith only [hM 0,hVG,hCoG,hSpG]
  have hCole : Co G ≤ C*G^p' := by
    refine le_trans ?_ hCG
    dsimp only [All]
    linarith only [hM 0,hVG,hAxG,hSpG]
  have hSple : Sp G ≤ C*G^p' := by
    refine le_trans ?_ hCG
    dsimp only [All]
    linarith only [hM 0,hVG,hAxG,hCoG]
  have hCBG : 0 ≤ CB*G^pB := by positivity
  have hBIG : 0 ≤ BI*G^pI := by positivity
  have h2G : 0 ≤ 2*G := by positivity
  have hHG₁ : 1 ≤ H G := by dsimp only [H]; linarith only [hCBG,hBIG,h2G,abs_nonneg (C₀ n)]
  have hCBle : CB*G^pB ≤ H G := by dsimp only [H]; linarith only [hBIG,h2G,abs_nonneg (C₀ n)]
  have hBIle : BI*G^pI ≤ H G := by dsimp only [H]; linarith only [hCBG,h2G,abs_nonneg (C₀ n)]
  have h2Gle : 2*G ≤ H G := by dsimp only [H]; linarith only [hCBG,hBIG,abs_nonneg (C₀ n)]
  have hAxisle : C₀ n ≤ H G := by dsimp only [H]; linarith only [hCBG,hBIG,h2G,le_abs_self (C₀ n)]
  have hHV : H G ≤ V G := le_mul_of_one_le_left hHG hCP
  obtain ⟨hs,hεR,hClose,hεc⟩ := stage_scales hS (hδ.trans hdH)
    (le_max_right _ _) hConst20 (hM 0) hConst32 hGate
  obtain ⟨hc,_,he,he₁,_,_,_,_,_,hePow⟩ := CurveStep.curve_scales hS
  have hT := hS.scale.2.2.1
  have hcT := hS.scale.2.2.2.1
  have hϱ₀ := hS.scale.2.2.2.2.1
  have heGate : S.ε*(V G) ≤ 1 := by
    have hq : S.ε ≤ S.ε^(1/4:ℝ) := by
      nth_rw 1 [← Real.rpow_one S.ε]
      exact Real.rpow_le_rpow_of_exponent_ge he he₁.le (by norm_num)
    exact (mul_le_mul hq hVle hVG (by positivity)).trans (by rwa [mul_comm])
  have heHG := (mul_le_mul_of_nonneg_left hHV he.le).trans heGate
  have heCB := (mul_le_mul_of_nonneg_left hCBle he.le).trans heHG
  obtain ⟨Φ,βₐ,hPhase,hField,hχ,hRes,_,_,_,_,_⟩ := hX.tube
  obtain ⟨hΓ,hTubeFam,hRate,hNear⟩ := hGeometry (n := j) hr₀.2 hρ (le_max_left _ _)
    hS hX.toIsStageBase hPhase
  obtain ⟨hOut,_,B,β₀,_,_,_,_,hβ₀,_,hBβ,_⟩ := hX.wave
  let γ (s τ : ℝ) := (stageGeometry L b S X s τ).1
  let e₁ (s τ : ℝ) := (stageGeometry L b S X s τ).2.1
  let e₂ (s τ : ℝ) := (stageGeometry L b S X s τ).2.2
  let Γ (s t : ℝ) := (chartGeometry L b S.u S.gᵤ S.lamᵤ s t).1
  have hTq : q+5 ≤ m := by dsimp [m]; omega
  have htube : IsTubeFamily L (q+5) M m₀ (Icc 0 S.T) X.lam γ e₁ e₂ :=
    IsTubeFamily.of_le hTubeFam hqj
  have hPhase' : IsStagePhase L ρ₀ b C₀ S (q+5) X Φ βₐ :=
    ⟨hPhase.1,fun k hk ↦ hPhase.2 k (hk.trans hTq)⟩
  have hβcut : HasSlabBound S.T (q+2) (S.ε^2*G) X.β :=
    CycleWave.slab_mono hBβ (by omega) hβ₀
  have hδmin : S.δ ≤ min 1 ρ₀ :=
    le_min (hδ.trans (hdH.trans (by norm_num))) (hδ.trans hdρ)
  have hεRd : S.ε*S.R ≤ d := (hεR.symm ▸ hS.scale.2.2.2.2.2).trans hδ
  have hBg' := hBg hT (hS.scale.2.1.trans (by norm_num)) hS.logs.2.1 hϱ₀
    hS.scale.2.2.2.2.2 hδmin hs heCB htube hPhase'
    hX.outer.1.1 hX.outer.1.2 (fun k hk hk' ↦ hX.outer.2 k hk (by omega)) hβcut
    (TubeComparison.field_mono hX.correction.2.2.2 (by omega) le_rfl)
  have hBgH := InnerField.small_background_mono le_rfl hCBle he.le hBg'
  have hR : 20 ≤ S.R := hs.scales.2.2.2.1
  have heRδ : S.ε*S.R ≤ S.δ := hεR ▸ hS.scale.2.2.2.2.2
  have hRδ : S.R ≤ S.δ/S.ε := (le_div_iff₀ he).mpr (by simpa only [mul_comm] using heRδ)
  have hδ' : S.ε*(S.δ/S.ε) ≤ min 1 ρ₀ := by rwa [mul_comm,div_mul_cancel₀ _ he.ne']
  have hInner := hIn (hS.scale.2.1.trans (by norm_num)) hS.logs.2.1 hRδ hδ' hs htube
    hPhase'.1 (hPhase'.2 _ le_rfl)
  have hRem : IsSymbol n (S.ε*H G) 1 (univ ×ˢ Icc 0 S.T) (ball 0 S.R) (phaseRemainder S Φ βₐ) :=
    hInner.2.mono (by omega) (mul_le_mul_of_nonneg_left hBIle he.le)
  obtain ⟨hOutSm,hOutRe,hOutD⟩ := outerExponent_jet hX.outer.1.1 hX.outer.1.2 hT
    (fun k hk hk' ↦ hX.outer.2 k hk (show k ≤ m by omega)) hβcut
  have he2 : S.ε^2 ≤ S.ε := by nlinarith only [mul_nonneg he.le (sub_nonneg.mpr he₁.le)]
  have hFD (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ q+2) (z : ℝ³ × ℝ) (hz : z ∈ univ ×ˢ Icc 0 S.T) :
      ‖iteratedFDerivWithin ℝ k (ambientExponent X) (univ ×ˢ Icc 0 S.T) z‖ ≤ S.ε*H G :=
    (hOutD k hk hk' z hz).trans (by
      have h := mul_le_mul_of_nonneg_left h2Gle he.le
      nlinarith only [h,mul_le_mul_of_nonneg_right he2 hG₀,mul_le_mul_of_nonneg_right hePow hG₀])
  have hβ (x τ) (hτ : τ ∈ Icc 0 S.T) : |X.β x τ| ≤ S.ε*H G := by
    have h := hβcut.2 0 (Nat.zero_le _) x τ hτ
    rw [norm_iteratedFDerivWithin_zero] at h
    exact h.trans ((mul_le_mul_of_nonneg_right he2 hG₀).trans (mul_le_mul_of_nonneg_left
      (by linarith only [h2Gle,hG₀] : G ≤ H G) he.le))
  have hΓ' : ContDiffOn ℝ ∞ (uncurry Γ) (univ ×ˢ Icc 0 (S.c*S.T)) := by
    rw [hcT]
    exact hΓ.curve.smooth
  have hΓP (t : ℝ) (ht : t ∈ Icc 0 (S.c*S.T)) : Periodic (Γ · t) L :=
    (hΓ.periodic t (hcT ▸ ht)).1
  have hNear' (s τ) (hτ : τ ∈ Icc 0 S.T) : ‖γ s τ-Γ s (S.c*τ)‖ ≤ S.ϱ/32 :=
    (hNear s τ hτ).trans hClose
  change IsExteriorField L S.T S.c (2/3*S.ϱ) Γ γ X.α X.β X.χ X.U at hOut
  have hBg1 := InnerField.small_background_mono hq₁ le_rfl he.le hBgH
  have hBg0 := InnerField.small_background_mono (Nat.zero_le q) le_rfl he.le hBgH
  obtain ⟨hExp,hProf⟩ := hProfile hT he he₁.le (by linarith)
    hHG₁ heGate hBg1
  have hRes' := hCore hT (by linarith) (by positivity : 0 ≤ S.ε^2*A*G)
    (TubeComparison.field_mono hRes (show 1 ≤ m by omega) le_rfl)
  obtain ⟨hSmooth,hChiSmooth⟩ := hX.field.1
  have hLoc' := hLoc hw he he₁.le hc hεc hT (hεRd.trans hdT) (IsTubeFamily.of_le htube (by omega))
    (fun f hf ↦ CurveStep.finite_family_mono (hRate f hf) (by dsimp [j]; omega) (fun _ _ ↦ le_rfl))
    hField hχ hSmooth hChiSmooth hProf hExp hRes'
  have hGrad (x τ) (hτ : τ ∈ Icc 0 S.T) (hx : ∃ s, ‖x-γ s τ‖ < S.ε*S.R) :
      ‖fderiv ℝ (X.U · (S.c*τ)) x‖ ≤ P G/S.ε := by
    simpa only [P,V,pow_one] using (spatial_first_at (mul_pos hc hT) hSmooth (FarResidual.mul_mem hc hτ) x
      (hLoc' x τ hτ hx 1 le_rfl).1).2
  have hOuterBounds := hSpatial hT hc he he₁.le hR hϱ₀ hεR (hεRd.trans hdS) hHG₁ heHG hPG
    (heRδ.trans (hδ.trans hdρ)) (IsTubeFamily.of_le htube (by omega))
    hΓ' hΓP hNear' hOut hPhase'.1 hField hBg0 hBg1.correction hSmooth hOutSm
    (fun z hz ↦ hFD 1 le_rfl (by omega) z hz) hβ hGrad
  have hCentre' := hCentre hT hc he he₁.le hR (heRδ.trans (hδmin.trans (min_le_left _ _)))
    hs.scales.2.2.2.2.1 hG hHG₁ heHG (IsTubeFamily.of_le htube (by dsimp [q]; omega))
    hField (InnerField.small_background_mono hnq le_rfl he.le hBgH) hRem hOutSm (fun k hk hk' z hz ↦ hFD k hk (by change k ≤ q at hk'; omega) z hz) hβ
  have hAxis' := hAxis hT hc hcT (mul_nonneg he.le hHG) hHG (IsTubeFamily.of_le htube (by omega))
    hPhase'.1 (fun k hk hkn z hz ↦ ((hPhase'.2 n (by omega)).axis k hk hkn z hz).trans hAxisle)
    hX.outer.1.1 (fun k hk hkn z hz ↦ (hX.outer.2 k hk (by omega) z hz).trans
      ((mul_le_mul_of_nonneg_right hePow hG₀).trans (mul_le_mul_of_nonneg_left
        (by linarith only [hG₀,h2Gle]) he.le)))
  let D := stageTerminal L b S X βₐ
  have htFast {t : ℝ} (ht : t ∈ Icc 0 T₀) : t/S.c ∈ Icc 0 S.T := FarResidual.div_mem hc (hcT.symm ▸ ht)
  have htTime (t : ℝ) : S.c*(t/S.c) = t := mul_div_cancel₀ _ hc.ne'
  have hβBound : H G + CA*(S.ε*H G) ≤ Ax G := by
    dsimp only [Ax]
    nlinarith only [mul_le_mul_of_nonneg_left he₁.le (show 0 ≤ CA*H G by positivity)]
  refine ⟨βₐ,⟨hAxis'.1,fun t ht ↦ ⟨(hAxis'.2 t ht).1,fun k hk hk₁ s ↦
    (((hAxis'.2 t ht).2 k hk hk₁ s).trans hβBound).trans hAxle⟩⟩,?_,?_,?_,?_⟩
  · intro t ht s
    have H := hField (s,t/S.c) ⟨mem_univ _,htFast ht⟩ 0 (mem_ball_self (by linarith))
    rw [htTime,stagePoint_zero] at H
    change X.U (γ s (t/S.c)) t = 0
    rw [H]
    have hR₁ : 8 ≤ S.δ/S.ε := (show (8:ℝ) ≤ 20 by norm_num).trans (hR.trans hRδ)
    simp [innerFactor,stageCorrection_zero hw hR₁ hX.correction.1,← vortex_eq,vortex]
  · intro k hk t ht s y hy
    exact (hCentre' k hk t (htFast ht) s y hy).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCole he.le) (by positivity))
  · intro t ht x
    have hBound := (hOuterBounds (t/S.c) (htFast ht) x).1
    rw [htTime] at hBound
    change w (infDist x (range (γ · (t/S.c)))/S.ε)/2-C*G^p'*S.ε ≤ ‖X.U x t‖
    refine le_trans (sub_le_sub_left ?_ _) hBound
    have HH : CS*H G ≤ Sp G := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hPG) hCS
    exact mul_le_mul_of_nonneg_right (HH.trans hSple) he.le
  · intro r hr t ht x hx
    have hBound := (hOuterBounds (t/S.c) (htFast ht) x).2 r hr hx
    rw [htTime] at hBound
    change |‖X.U x t‖-1| + ‖fieldError L (γ · (t/S.c)) (X.U · t) x‖ ≤ _
    exact hBound.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hSple he.le)
      (pow_nonneg hr.1.le _))

end GPFilament
