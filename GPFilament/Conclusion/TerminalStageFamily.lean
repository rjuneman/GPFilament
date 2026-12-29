/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Conclusion.TerminalStageFamilyDistance
public import GPFilament.Conclusion.TerminalStageFamilyTurn
public import GPFilament.Conclusion.TerminalStageFamilyData
public import GPFilament.Conclusion.TerminalStageFamilyProfile
public import GPFilament.Conclusion.TerminalStageFamilyZeros
import GPFilament.Conclusion.TerminalField
import GPFilament.Approximation.TubeStepSize
import GPFilament.Approximation.TubeStepStage
import GPFilament.Approximation.CycleWaveBounds
import GPFilament.Approximation.StageResidualFamilyBackground
import GPFilament.Approximation.TubeStepFamilyJets
import GPFilament.Approximation.CurveStepFamilySource
import GPFilament.Approximation.InnerFieldBackground

/-! # The curves, frames, phase and core profile of the terminal family -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament

open TerminalStageFamily PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 6000000 in
set_option maxSynthPendingDepth 14 in
/-- A11: the curves, the frames, the phase at the curve and the profile of a family of stages, with the derivatives in the parameter (`terminal_curve` and `terminal_field` for families). -/
theorem terminal_stage_family {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀) {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T₀ R 𝔞 δ 𝔠 b) (hc₀ : ∀ r ≥ 1, |coreConstant w r| ≤ c₀) :
    ∃ r₁ > 0, ∀ r₀ ∈ Ioc 0 r₁, ∀ N : ℕ → ℝ, ∀ ρ₀ > 0, ∀ C₀ : ℕ → ℝ, ∃ d > 0, ∀ ϱ ∈ Ioc 0 d, ∀ n : ℕ, ∃ (m k : ℕ) (C : ℝ), ∀ {V : Set P} {S : SettingFamily P} {G A : ℝ} {X : StageFamily P}
      {u₀ : ℝ → ℝ × P → ℝ² × ℝ} {g₀ : ℝ → ℝ × P → ℝ} {lam₀ : ℝ × P → ℝ}, IsOpen V → Convex ℝ V → V.Nonempty → S.ϱ = ϱ → S.δ ≤ d → 0 < A → A ≤ S.ε ^ (5 / 4 : ℝ) → C * G ^ k * S.ε ^ (1 / 4 : ℝ) ≤ 1 →
      IsSettingFamily V L T₀ r₀ ρ₁ N b m G S → IsStageFamily hw V L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m G A X →
      IsGraphFamily L r₀ (Icc 0 T₀ ×ˢ V) u₀ → IsChartFamily L ρ₁ (Icc 0 T₀ ×ˢ V) (fun v ↦ b v.1) u₀ g₀ lam₀ → IsBoundedFamily m N (Icc 0 T₀ ×ˢ V) u₀ → IsBoundedFamily m (fun _ ↦ G * S.ε) (Icc 0 T₀ ×ˢ V) (S.u - u₀) →
        ∃ βₐ : ℝ → ℝ × P → ℝ, let D : P → TerminalStage := fun p ↦ stageTerminal L b (S.member p) (X.member p) (fun s τ ↦ βₐ s (τ, p))
          IsSmoothStageFamily V T₀ D ∧ (∀ p ∈ V, IsConstantSpeedFamily L T₀ (D p).Γ ∧ IsOrientedNormalFrame L T₀ (D p).Γ (D p).e₁ (D p).e₂ ∧ (∀ t ∈ Icc 0 T₀, Periodic ((D p).β · t) L) ∧
            ∀ t ∈ Icc 0 T₀, (∀ s, (D p).U ((D p).Γ s t) t = 0) ∧ ∀ x, (D p).U x t = 0 ↔ x ∈ range ((D p).Γ · t)) ∧
          (∀ t ∈ Icc 0 T₀, IsBoundedFamily n (fun _ ↦ C * G ^ k * S.ε) V (fun s p ↦ (D p).Γ s t - (chartGeometry L (fun v : ℝ × P ↦ b v.1) u₀ g₀ lam₀ s (t, p)).1)) ∧
          HasProfileBound w V T₀ (ϱ / 4) n S.ε (C * G ^ k * S.ε) D := by
  classical
  have hL : 0 < L := Fact.out
  obtain ⟨rD,hrD,hDist⟩ := TerminalStageFamily.chart_distance (P := P) hT₀ h𝔾 hb hc₀
  obtain ⟨rT,hrT,m₀,hm₀,hChart⟩ := stage_turned_chart_geometry (P := P) hT₀ h𝔾 hb hc₀
  obtain ⟨rZ,hrZ,hScalar⟩ := terminal_field hw hT₀ h𝔾 hb hc₀
  refine ⟨min rD (min rT rZ),lt_min hrD (lt_min hrT hrZ),?_⟩
  intro r₀ hr₀ N ρ₀ hρ C₀
  have hr₀D := hr₀.2.trans (min_le_left rD (min rT rZ))
  have hr₀T := hr₀.2.trans ((min_le_right rD (min rT rZ)).trans (min_le_left rT rZ))
  have hr₀Z := hr₀.2.trans ((min_le_right rD (min rT rZ)).trans (min_le_right rT rZ))
  obtain ⟨M,_,hChart⟩ := hChart N
  obtain ⟨dZ,hdZ,hScalar⟩ := hScalar r₀ ⟨hr₀.1,hr₀Z⟩ N ρ₀ hρ C₀
  let d := min dZ (min (1/2) ρ₀)
  have hd : 0 < d := lt_min hdZ (lt_min (by norm_num) hρ)
  have hdZ' : d ≤ dZ := min_le_left _ _
  have hdH : d ≤ 1/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hdρ : d ≤ ρ₀ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨d,hd,?_⟩
  intro ϱ hϱ n
  let q := max 1 n
  let j := max 7 (q+5)
  obtain ⟨mZ,kZ,CZ,hScalar⟩ := hScalar ϱ ⟨hϱ.1,hϱ.2.trans hdZ'⟩ 1
  let m := max (j+10) mZ
  obtain ⟨BZ,hBZ,hZero⟩ := scalar_zeros hw hL
  obtain ⟨CD,hCD,hDist⟩ := hDist N n
  obtain ⟨CB,hCB,pB,hBg⟩ := StageResidualFamily.stage_family_background (P := P) (L := L) hw hm₀ M C₀ ρ₀ q
  obtain ⟨BI,hBI,pI,hInner⟩ := InnerField.inner_background (P := ℝ × P) (L := L)
    hw hm₀ M (C₀ (q+5)) ρ₀ q
  obtain ⟨CP,hCP,hProfile⟩ := TerminalStageFamily.profile_bound (P := P) (L := L) (m₀ := m₀) hw M n
  let Dβ : ℝ := (2:ℝ)^(q+2)
  let H (g : ℝ) := 1+CB*g^pB+BI*g^pI+(1+Dβ)*g
  let Z (g : ℝ) := (1+BZ)*max 0 CZ*g^kZ
  let E (g : ℝ) := CP*(H g*g)^n*H g
  let D (g : ℝ) := CD*g
  let All (g : ℝ) := 20+H g+Z g+E g+D g
  let cst : ∀ {a : ℝ}, 0 ≤ a → TubeStep.PolynomialBound (fun _ ↦ a) :=
    @TubeStep.PolynomialBound.const
  let pol := TubeStep.PolynomialBound.id
  have hCB₀ := zero_le_one.trans hCB
  have hβ₁ : 1 ≤ Dβ := one_le_pow₀ (by norm_num)
  have hβ₀ := zero_le_one.trans hβ₁
  have hH : TubeStep.PolynomialBound H :=
    (((cst zero_le_one).add ((cst hCB₀).mul (pol.pow pB))).add ((cst hBI).mul (pol.pow pI))).add
      ((cst (by positivity : 0 ≤ 1+Dβ)).mul pol)
  have hZ : TubeStep.PolynomialBound Z :=
    (cst (by positivity [le_max_left 0 CZ] : 0 ≤ (1+BZ)*max 0 CZ)).mul (pol.pow kZ)
  have hE : TubeStep.PolynomialBound E := ((cst hCP).mul ((hH.mul pol).pow n)).mul hH
  have hD : TubeStep.PolynomialBound D := (cst hCD).mul pol
  have hAll := ((((cst (by norm_num : (0:ℝ) ≤ 20)).add hH).add hZ).add hE).add hD
  change TubeStep.PolynomialBound All at hAll
  obtain ⟨C,p,hC,hAll⟩ := hAll
  let k := max p 1
  refine ⟨m,k,C,?_⟩
  intro V S G A X u₀ g₀ lam₀ ho hv hne hϱS hδ hA hA' hGate hS hX hGraph hChart₀ hu₀ hDiff
  obtain ⟨p₀,hp₀⟩ := hne
  have hs := hS.member p₀ hp₀
  have hG := hs.logs.1
  have hG₀ := zero_le_one.trans hG
  have hZG := TubeStep.PolynomialBound.nonneg hZ hG
  have hEG := TubeStep.PolynomialBound.nonneg hE hG
  have hDG := TubeStep.PolynomialBound.nonneg hD hG
  have hHG := TubeStep.PolynomialBound.nonneg hH hG
  have hAllG := (hAll G hG).2.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hG (le_max_left p 1)) hC)
  have hAll₁ := (hAll 1 le_rfl).2
  rw [one_pow,mul_one] at hAll₁
  have hC20 : 20 ≤ C := by
    dsimp only [All] at hAll₁
    linarith only [hAll₁,TubeStep.PolynomialBound.nonneg hH le_rfl,
      TubeStep.PolynomialBound.nonneg hZ le_rfl,TubeStep.PolynomialBound.nonneg hE le_rfl,
      TubeStep.PolynomialBound.nonneg hD le_rfl]
  have hHle : H G ≤ C*G^k := (show H G ≤ All G by dsimp only [All]; linarith only [hZG,hEG,hDG]).trans hAllG
  have hZle : Z G ≤ C*G^k := (show Z G ≤ All G by dsimp only [All]; linarith only [hHG,hEG,hDG]).trans hAllG
  have hEle : E G ≤ C*G^k := (show E G ≤ All G by dsimp only [All]; linarith only [hHG,hZG,hDG]).trans hAllG
  have hDle : D G ≤ C*G^k := (show D G ≤ All G by dsimp only [All]; linarith only [hHG,hZG,hEG]).trans hAllG
  obtain ⟨hScale,heR,_,_⟩ := StageResidual.stage_scales hs (hδ.trans hdH)
    (le_max_right _ _) hC20 (le_rfl : (0:ℝ) ≤ 0) (by linarith) hGate
  obtain ⟨hc,_,he,he₁,_,_,_,_,_,he54⟩ := CurveStep.curve_scales hs
  change 0 < S.c at hc
  change 0 < S.ε at he
  change S.ε < 1 at he₁
  change S.ε*S.R = 5*S.ϱ/4 at heR
  change S.ε^(5/4:ℝ) ≤ S.ε at he54
  have hT : 0 < S.T := hs.scale.2.2.1
  have hce : S.c*S.T = T₀ := hs.scale.2.2.2.1
  have hϱ₀ : 0 < S.ϱ := hs.scale.2.2.2.2.1
  have hδ₀ : 5*S.ϱ/4 ≤ S.δ := hs.scale.2.2.2.2.2
  have hδρ : S.δ ≤ min 1 ρ₀ := le_min (hδ.trans (hdH.trans (by norm_num))) (hδ.trans hdρ)
  have hεRδ : S.ε*S.R ≤ S.δ := heR ▸ hδ₀
  have hRδ : S.R ≤ S.δ/S.ε := (le_div_iff₀ he).mpr (by simpa only [mul_comm] using hεRδ)
  have hδ' : S.ε*(S.δ/S.ε) ≤ min 1 ρ₀ := by rwa [mul_comm,div_mul_cancel₀ _ he.ne']
  have hR : 20 ≤ S.R := hScale.scales.2.2.2.1
  have hR' : 0 < S.R := (by norm_num : (0:ℝ) < 20).trans_le hR
  have hGR : S.ε*(1+S.R) ≤ G := hScale.scales.2.2.2.2.1
  have hεq : S.ε ≤ S.ε^(1/4:ℝ) := by
    nth_rw 1 [← Real.rpow_one S.ε]
    exact Real.rpow_le_rpow_of_exponent_ge he he₁.le (by norm_num)
  have hGateH : S.ε*H G ≤ 1 :=
    (mul_le_mul hεq hHle hHG (by positivity)).trans (by rwa [mul_comm])
  have hGateZ : S.ε*Z G ≤ 1 :=
    (mul_le_mul hεq hZle hZG (by positivity)).trans (by rwa [mul_comm])
  have hGateZ' : Z G*S.ε^(1/4:ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hZle (by positivity)).trans hGate
  have hCBG : 0 ≤ CB*G^pB := by positivity
  have hBIG : 0 ≤ BI*G^pI := by positivity
  have hβG : 0 ≤ (1+Dβ)*G := by positivity
  have hH₁ : 1 ≤ H G := by dsimp only [H]; linarith only [hCBG,hBIG,hβG]
  have hBH : CB*G^pB ≤ H G := by dsimp only [H]; linarith only [hBIG,hβG]
  have hIH : BI*G^pI ≤ H G := by dsimp only [H]; linarith only [hCBG,hβG]
  have hβH : (1+Dβ)*G ≤ H G := by dsimp only [H]; linarith only [hCBG,hBIG]
  have h2H : 2*G ≤ H G :=
    (mul_le_mul_of_nonneg_right (by linarith only [hβ₁] : (2:ℝ) ≤ 1+Dβ) hG₀).trans hβH
  have hGates : 2*G*S.ε ≤ 1 :=
    (mul_le_mul_of_nonneg_right h2H he.le).trans (by rwa [mul_comm])
  have hGateB := (mul_le_mul_of_nonneg_left hBH he.le).trans hGateH
  let K := Icc 0 S.T ×ˢ V
  have hKu : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc hT).prod ho.uniqueDiffOn
  have hScale' : IsStageScale G S.ε S.R K := ⟨(convex_Icc 0 S.T).prod hv,hKu,hScale.scales⟩
  let γ (s : ℝ) (v : ℝ × P) := (familyGeometry L b S X s v).1
  let e₁ (s : ℝ) (v : ℝ × P) := (familyGeometry L b S X s v).2.1
  let e₂ (s : ℝ) (v : ℝ × P) := (familyGeometry L b S X s v).2.2
  have hJm : j+10 ≤ m := le_max_left _ _
  have hZₘ : mZ ≤ m := le_max_right _ _
  have hQj : q+5 ≤ j := le_max_right _ _
  have hTube : IsTubeFamily L j M m₀ K X.lam γ e₁ e₂ :=
    hChart ho hv ⟨p₀,hp₀⟩ hr₀T hρ (le_max_left _ _) hJm hS hX
  have hTube' := IsTubeFamily.of_le hTube hQj
  obtain ⟨Φ,βₐ,hPhase,hField,_,_⟩ := hX.tube
  obtain ⟨_,β₀,_,_,_,_,hβ₀',_,hβ,_,_⟩ := hX.wave
  have hβcut : OnJets V (q+2) X.β (HasSlabBound S.T (q+2) (S.ε^2*G)) :=
    fun i hi p hp v hv₀ ↦ CycleWave.slab_mono
      (hβ i (by omega) p hp v hv₀) (by omega) hβ₀'
  have hPhase' : IsFamilyPhase V L ρ₀ b C₀ S (q+5) X Φ βₐ :=
    ⟨hPhase.1,fun i hi ↦ hPhase.2 i (by omega)⟩
  have hα := hX.outer.1.1
  have hβSm := hX.outer.1.2
  have hαb : ∀ i, 1 ≤ i → i ≤ q+2 → ∀ z ∈ V ×ˢ (univ : Set ℝ³) ×ˢ Icc 0 S.T,
      ‖iteratedFDerivWithin ℝ i (fun z : P × ℝ³ × ℝ ↦ X.α z.1 z.2.1 z.2.2)
        (V ×ˢ univ ×ˢ Icc 0 S.T) z‖ ≤ S.ε^(5/4:ℝ)*G :=
    fun i hi hi' ↦ hX.outer.2 i hi (by omega)
  have hBg' := hBg ho hT (hs.scale.2.1.trans (by norm_num)) hs.logs.2.1 hϱ₀ hδ₀ hδρ
    hScale' hGateB hTube' hPhase' hα hβSm hαb hβcut
    (TubeComparison.field_mono hX.correction (by omega) le_rfl)
  have hΞ := TubeComparison.field_mono hBg'.correction (le_max_right _ _)
    (mul_le_mul_of_nonneg_left hBH he.le)
  have hIn := hInner (hs.scale.2.1.trans (by norm_num)) hs.logs.2.1 hRδ hδ' hScale'
    hTube' hPhase'.1 (hPhase'.2 _ le_rfl)
  have hΘ : IsSymbol n (S.ε*H G) 1 (univ ×ˢ K) (ball 0 S.R) (phaseRemainder S.ε Φ βₐ) :=
    hIn.2.mono ((le_max_right 1 n).trans (Nat.le_succ q)) (mul_le_mul_of_nonneg_left hIH he.le)
  have hβJ := CurveStep.ambient_phase_jet hT ho.uniqueDiffOn
    (TubeStep.joint_jet_of_onJets ho hT hβSm (q+2) (show 0 ≤ S.ε^2*G by positivity) hβcut)
  obtain ⟨hO,hRe,hDer⟩ := StageResidualFamily.outer_ambient (n := q) hT ho.uniqueDiffOn hα hαb hβJ
  have he2 : S.ε^2 ≤ S.ε := by nlinarith [mul_nonneg he.le (sub_nonneg.mpr he₁.le)]
  have heβ : Dβ*(S.ε^2*G) ≤ S.ε*(Dβ*G) := by
    nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he2 hG₀) hβ₀]
  have hβH' : Dβ*G ≤ H G := by
    have H₀ := mul_nonneg zero_le_one hG₀
    linarith only [H₀,hβH]
  have hORe (z : ℝ³ × (ℝ × P)) (hz : z ∈ univ ×ˢ K) :
      |(ambientExponent X z).re| ≤ S.ε*H G := by
    have H₀ := (hRe 0 (Nat.zero_le _) z hz).trans (heβ.trans (mul_le_mul_of_nonneg_left hβH' he.le))
    simpa only [norm_iteratedFDerivWithin_zero,Real.norm_eq_abs,uncurry,ambientExponent] using H₀
  have hOD i (hi : 1 ≤ i) (hi' : i ≤ q) z hz :=
    (hDer i hi (by omega) z hz).trans (show S.ε^(5/4:ℝ)*G+Dβ*(S.ε^2*G) ≤ S.ε*H G by
      have H₀ := mul_le_mul_of_nonneg_left hβH he.le
      nlinarith only [H₀,mul_le_mul_of_nonneg_right he54 hG₀,heβ])
  let D₀ (p : P) := stageTerminal L b (S.member p) (X.member p) (fun s τ ↦ βₐ s (τ,p))
  obtain ⟨hSm,hData⟩ := physical_stage_data hL hm₀ hc hce hX.field.1.1 hα hTube hPhase.1
  refine ⟨βₐ,hSm,?_,?_,?_⟩
  · intro p hp
    obtain ⟨hFrame,hOr,hPer,hF⟩ := hData p hp
    refine ⟨hFrame,hOr,hPer,?_⟩
    let CZ' := max 0 CZ*G^kZ
    have hCZ' : 0 ≤ CZ' := by positivity [le_max_left 0 CZ]
    have hCZle : CZ*G^kZ ≤ CZ' := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have hCZleZ : CZ' ≤ Z G := by
      change CZ' ≤ (1+BZ)*max 0 CZ*G^kZ
      rw [mul_assoc]
      exact le_mul_of_one_le_left hCZ' (by linarith)
    have hGZ : CZ*G^kZ*S.ε^(1/4:ℝ) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (hCZle.trans hCZleZ) (by positivity)).trans hGateZ'
    obtain ⟨βz,hβz,hAxis,hPr,hMod,_⟩ := hScalar (S := S.member p) (X := X.member p)
      hϱS (hδ.trans hdZ') hA hA' hGZ (CurveStep.setting_mono (hS.member p hp) hZₘ)
      (TubeStep.stage_mono (hX.member p hp) hZₘ)
    let Dz := stageTerminal L b (S.member p) (X.member p) βz
    have hBZ' : BZ*CZ'*S.ε ≤ 1 := by
      have H₀ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) :
        BZ ≤ 1+BZ) (mul_nonneg hCZ' he.le)
      change BZ*CZ'*S.ε ≤ 1
      dsimp [CZ',Z] at *
      nlinarith only [H₀,hGateZ]
    have hU : ContDiffOn ℝ ∞ (uncurry Dz.U) (univ ×ˢ Icc 0 T₀) := by
      rw [← hce]
      exact (hX.member p hp).field.1.1
    have hZeros := hZero (D := Dz) he hR hCZ' hBZ' hU hβz.1 hF hFrame.embedded.periodic hAxis
      (fun t ht x ↦ (sub_le_sub_left (mul_le_mul_of_nonneg_right hCZle he.le) _).trans (hMod t ht x))
      (fun t ht s y hy ↦ (hPr 1 le_rfl t ht s y hy).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCZle he.le) (by positivity)))
    exact fun t ht ↦ ⟨hAxis t ht,hZeros t ht⟩
  · intro t ht
    have H₀ := hDist ho hv ⟨p₀,hp₀⟩ hr₀D (by omega : n+9 ≤ m) hGates hS hX.toIsFamilyBase
      hGraph hChart₀ hu₀ hDiff t ht
    exact CurveStep.finite_family_mono H₀ le_rfl
      (fun _ _ ↦ mul_le_mul_of_nonneg_right hDle he.le)
  · have H₀ := hProfile ho hv hT hc hce he he₁.le hR (hεRδ.trans (hδρ.trans (min_le_left _ _)))
      (heR.trans (congrArg (fun x : ℝ ↦ 5*x/4) hϱS)) hGR hG hH₁ hGateH
      (IsTubeFamily.of_le hTube (by omega)) hΞ hΘ hO hOD hORe hField
    intro t ht s p hp y hy i hi
    exact (H₀ t ht s p hp y hy i hi).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hEle he.le) (by positivity))

end GPFilament
