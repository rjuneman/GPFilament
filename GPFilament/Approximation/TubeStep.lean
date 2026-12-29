/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module
public import GPFilament.Approximation.TubeStepEndpoints
public import GPFilament.Approximation.TubeStepCancel
public import GPFilament.Approximation.TubeStepWaveOperator
public import GPFilament.Approximation.TubeStepFinish
public import GPFilament.Approximation.InnerResidual
/-! # Inserting the wave and correcting the residual in the new tube -/

@[expose] public noncomputable section
open Set Metric Function GLSolvability
open scoped ContDiff InnerProductSpace Real
namespace GPFilament
open TubeStep PhaseKernel ProfileUpdate InnerField SymbolCalculus TubeComparison WaveResidual ContinuousLinearMap
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × (ℝ × Unit)
set_option maxHeartbeats 6000000 in
/-- A7 (Lemma 6.4), second part of one step: the wave is inserted, the curve moves, and a batch of `J` inner corrections removes the residual in the tube. Every field with the new form in the tube has
the small residual. -/
theorem tube_step {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀) {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T₀ R 𝔞 δ 𝔠 b) (hc₀ : ∀ r ≥ 1, |coreConstant w r| ≤ c₀) :
    ∃ r₁ > 0, ∀ r₀ ∈ Ioc 0 r₁, ∀ N : ℕ → ℝ, ∃ ρₘ > 0, ∀ ρ₀ ∈ Ioc 0 ρₘ, ∃ C₁ : ℕ → ℝ, ∀ C₀ : ℕ → ℝ, (∀ n, C₁ n ≤ C₀ n) → ∃ d > 0, ∀ (J m : ℕ), 2 ≤ J → ∃ (m' p : ℕ) (C : ℝ), ∀ {S : StageSetting} {G A : ℝ} {X : StageData},
      S.δ ≤ d → IsStageSetting L T₀ r₀ ρ₁ N b m' G S → C * G ^ p * S.ε ^ (1 / 4 : ℝ) ≤ 1 → 0 < A → A ≤ S.ε ^ (5 / 4 : ℝ) → IsStage hw L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m' G A X →
      ∃ (X' : StageData) (Φ : ℝ → ℝ → ℝ² → ℝ) (βₐ : ℝ → ℝ → ℝ),
        IsStageBase w L r₀ ρ₁ 𝔾 b S m (C * G ^ p) (S.ε ^ (1 / 4 : ℝ) * A) X' ∧ X'.α = X.α + X.a ∧ X'.β = X.β + X.b ∧
        IsBoundedFamily m (fun _ ↦ C * A) (Icc 0 S.T) (X'.z - X.z) ∧ IsBoundedFamily m (fun _ ↦ C * S.c * A) (Icc 0 S.T) (fun s ↦ derivWithin ((X'.z - X.z) s) (Icc 0 S.T)) ∧
        IsSplitSymbol w m (C * G ^ p * S.ε * A) S.ε (univ ×ˢ Icc 0 S.T) S.R (fun v y ↦ X'.Θ v y - X.Θ v y) ∧ IsStagePhase L ρ₀ b C₀ S m X' Φ βₐ ∧
        IsSmallBackground w m (C * G ^ p) S.ε (Icc 0 S.T) S.R (stageExponent w L b S X' Φ βₐ) (stageCorrection hw L b S X') ∧
        ∀ V : ℝ³ → ℝ → ℂ, ContDiffOn ℝ ∞ (uncurry V) (univ ×ˢ Icc 0 (S.c * S.T)) → IsStageField hw L b S X' Φ βₐ V →
          IsFieldSymbol w m (C * G ^ p * S.ε ^ (J + 1) * A) (J - 2) (J - 1) (univ ×ˢ Icc 0 S.T) S.R (fieldResidual hw L b S X' Φ βₐ V) := by
  classical
  have hL : 0 < L := Fact.out
  obtain ⟨r₁,hr₁,hCurve⟩ := curve_step hw hT₀ h𝔾 hb hc₀
  refine ⟨r₁,hr₁,?_⟩
  intro r₀ hr₀ N
  obtain ⟨m₀,hm₀,M,ρₘ,hρₘ,hCurve⟩ := hCurve r₀ hr₀ N
  refine ⟨ρₘ,hρₘ,?_⟩
  intro ρ₀ hρ₀
  obtain ⟨C₁,hCurve⟩ := hCurve ρ₀ hρ₀
  refine ⟨C₁,?_⟩
  intro C₀ hC₀
  obtain ⟨dI,hdI,hInner⟩ := inner_field_properties (P := CurveStep.Parameter) hw hL hm₀ M C₀ hρ₀.1
  obtain ⟨dC,hdC,hCompare⟩ := tube_comparison (P := Unit) hw hL hm₀ M C₀ hρ₀.1
  obtain ⟨dW,hdW,hWave⟩ := wave_in_tube hw hL hm₀ M
  obtain ⟨dO,hdO,_,hOperator⟩ := inner_operator_model (P := Unit) hL hm₀ M
  let dF := m₀^2/(4*(m₀^2+|M 2|))
  have hdF : 0 < dF := by dsimp [dF]; positivity
  let d := min (min (1/2) ρ₀) (min dI (min dC (min dW (min dO dF))))
  have hd : 0 < d := lt_min (lt_min (by norm_num) hρ₀.1) (lt_min hdI (lt_min hdC (lt_min hdW (lt_min hdO hdF))))
  have hd₁ : d ≤ 1/2 := (min_le_left _ _).trans (min_le_left _ _)
  have hdρ : d ≤ ρ₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hdI' : d ≤ dI := (min_le_right _ _).trans (min_le_left _ _)
  have hdC' : d ≤ dC := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hdW' : d ≤ dW := (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hdO' : d ≤ dO := ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hdF' : d ≤ dF := ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  refine ⟨d,hd,?_⟩
  intro J m hJ
  obtain ⟨nB,pB,CB,hBatch⟩ := radiative_batch_split hw hJ m
  obtain ⟨Csum,hSum⟩ := IsSplitSymbol.sum (w := w) m
  let nR := max nB m
  obtain ⟨nC,pC,CC,hCompare⟩ := hCompare nR
  obtain ⟨nW,pW,CW,hWave⟩ := hWave nR
  obtain ⟨pI,CI,hInner⟩ := hInner nW
  obtain ⟨CA,hCA,hAxis⟩ := axis_symbol M nR
  obtain ⟨CD,hCD,hDefect⟩ := defect_error hw nR
  let nO := max nW nR
  obtain ⟨_,_,CO,hOperator⟩ := hOperator nO
  let nμ := max nC nW
  obtain ⟨Cμ,hCμ,hOuter⟩ := outer_symbol (P := CurveStep.Parameter) hL hm₀ M nμ
  let nΓ := max (m+7) (max (nμ+3) (max (nW+5) (nO+3)))
  obtain ⟨nX,pX,CX,hCurve⟩ := hCurve C₀ hC₀ nΓ
  let n := max nX (nΓ+3)
  let U₀ (G : ℝ) := (4*Cμ+1)*G
  let U₁ (G : ℝ) := max 0 CI*U₀ G^pI + U₀ G^2 + U₀ G
  let U₂ (G : ℝ) := max 0 CC*U₀ G^pC
  let U₃ (G : ℝ) := (max 0 CW*U₁ G^pW+U₁ G)+U₂ G+CD*(max 0 CX*G^pX)+
    max 0 CO*G+U₀ G+U₁ G+U₂ G+max 0 CX*G^pX+CA*G
  let U₄ (G : ℝ) := max 0 CB*U₃ G^pB
  let U₅ (G : ℝ) := (1+max 0 Csum*U₃ G)*U₄ G
  let All (G : ℝ) := 16*G+U₀ G+U₁ G+U₂ G+U₃ G+U₄ G+U₅ G+
    max 0 CW*U₁ G^pW+max 0 CX*G^pX+max 0 CX
  have uG := PolynomialBound.id
  have h₀ : PolynomialBound U₀ := (PolynomialBound.const (by linarith : 0 ≤ 4*Cμ+1)).mul uG
  have h₁ : PolynomialBound U₁ := (((PolynomialBound.const (le_max_left 0 CI)).mul (h₀.pow pI)).add (h₀.pow 2)).add h₀
  have h₂ : PolynomialBound U₂ := (PolynomialBound.const (le_max_left 0 CC)).mul (h₀.pow pC)
  have hW := (PolynomialBound.const (le_max_left 0 CW)).mul (h₁.pow pW)
  have hX := (PolynomialBound.const (le_max_left 0 CX)).mul (uG.pow pX)
  have hD := (PolynomialBound.const hCD).mul hX
  have hO := (PolynomialBound.const (le_max_left 0 CO)).mul uG
  have h₃ : PolynomialBound U₃ :=
    ((((((((hW.add h₁).add h₂).add hD).add hO).add h₀).add h₁).add h₂).add hX).add
      ((PolynomialBound.const hCA).mul uG)
  have h₄ : PolynomialBound U₄ := (PolynomialBound.const (le_max_left 0 CB)).mul (h₃.pow pB)
  have h₅ : PolynomialBound U₅ :=
    ((PolynomialBound.const zero_le_one).add ((PolynomialBound.const (le_max_left 0 Csum)).mul h₃)).mul h₄
  have hBaseRate := (PolynomialBound.const (by norm_num : (0:ℝ) ≤ 16)).mul uG
  have hAll : PolynomialBound All :=
    hBaseRate.add h₀ |>.add h₁ |>.add h₂ |>.add h₃ |>.add h₄ |>.add h₅ |>.add hW |>.add hX
      |>.add (PolynomialBound.const (le_max_left 0 CX))
  obtain ⟨C,p,hC,hAll⟩ := hAll
  refine ⟨n,p,C,?_⟩
  intro S G A X hδ hS hSmall hA hA' hStage
  let ε := S.ε
  let T := S.T
  let R := S.R
  let c := S.c
  let U := C*G^p
  have hG := hS.logs.1
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  have hε := hS.scale.1
  have hT := hS.scale.2.2.1
  obtain ⟨hc,_,_,hε₁,_,_,_,_,_,hPow⟩ := CurveStep.curve_scales hS
  have hεQ : ε ≤ ε^(1/4:ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hε hε₁.le (by norm_num : (1/4:ℝ) ≤ 1)
  have hA₁ : A ≤ 1 := (hA'.trans hPow).trans hε₁.le
  have hU₀ := h₀.nonneg hG
  have hU₁ := h₁.nonneg hG
  have hU₂ := h₂.nonneg hG
  have hU₃ := h₃.nonneg hG
  have hU₄ := h₄.nonneg hG
  have hU₅ := h₅.nonneg hG
  have hWB := hW.nonneg hG
  have hXB := hX.nonneg hG
  have hAllB : All G ≤ U := (hAll G hG).2
  have hBig : 16*G ≤ U := by apply le_trans _ hAllB; unfold All; linarith [le_max_left 0 CX]
  have hεU : U*ε ≤ 1 := (mul_le_mul_of_nonneg_left hεQ (by positivity)).trans hSmall
  have hεG : ε*G ≤ 1/16 := by nlinarith only [hεU,mul_le_mul_of_nonneg_right hBig hε.le]
  obtain ⟨hs,hεR,hRR₁⟩ := stage_scales hS hδ hd₁ hεG
  have hR : 5 ≤ R := by linarith [hs.scales.2.2.2.1]
  have hRε : ε*R ≤ 1 := (hεR.trans hd₁).trans (by norm_num)
  have hδeq : ε*(S.δ/ε) = S.δ := by change S.ε*(S.δ/S.ε)=S.δ; field_simp [hε.ne']
  have hδI : ε*(S.δ/ε) ≤ dI := by rw [hδeq]; exact hδ.trans hdI'
  have hδC : ε*(S.δ/ε) ≤ dC := by rw [hδeq]; exact hδ.trans hdC'
  have enterSmall {s : ℝ} (hs' : s ≤ U) : s*ε^(1/4:ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hs' (Real.rpow_nonneg hε.le _)).trans hSmall
  have εSmall {s : ℝ} (hs' : s ≤ U) : s*ε ≤ 1 :=
    (mul_le_mul_of_nonneg_right hs' hε.le).trans hεU
  have hA_curve : CX*G^pX ≤ U := by
    apply (mul_le_mul_of_nonneg_right (le_max_right 0 CX) (by positivity)).trans
    apply le_trans _ hAllB
    unfold All
    linarith [le_max_left 0 CX]
  have hStageCurve : IsStage hw L r₀ ρ₀ ρ₁ 𝔾 b C₀ S nX G A X := by
    exact stage_mono hStage (by dsimp [n]; omega)
  obtain ⟨Y,gₛ,lamₛ,Φ,βₐ,hY,hα,hβ,hΘ,hz,hz',hEnd,hTube,hVel,hΦ,hΦB,hDef⟩ :=
    hCurve (CurveStep.setting_mono hS (by dsimp [n]; omega)) (enterSmall hA_curve) hA hA' hStageCurve
  let K := CurveStep.params T A
  let Γ := turnedGeometry L S.n (fun v : CurveStep.Parameter ↦ b (c*v.1))
    (fun s v ↦ X.z s v.1 + (v.2.2/A) • (Y.z s v.1-X.z s v.1)) gₛ lamₛ
  let γ (s : ℝ) (v : CurveStep.Parameter) := (Γ s v).1
  let e₁ (s : ℝ) (v : CurveStep.Parameter) := (Γ s v).2.1
  let e₂ (s : ℝ) (v : CurveStep.Parameter) := (Γ s v).2.2
  let f (s : ℝ) (v : CurveStep.Parameter) :=
    curveDefect w L (lamₛ v) ε (S.δ/ε) (γ · v) (e₁ · v) (e₂ · v)
      (fun s ↦ c⁻¹ • fderivWithin ℝ (γ s) K v (1,0)) s
  have hnΓ : nμ+3 ≤ nΓ := (le_max_left _ _).trans (le_max_right _ _)
  have hnΦ : nW+5 ≤ nΓ := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hnOp : nO+3 ≤ nΓ := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hK := CurveStep.params_convex T A
  have hKu := CurveStep.params_unique hT hA
  have hTUnit := time_unique hT
  have hsUnit : IsStageScale G ε R (tubeTimes T) := ⟨(convex_Icc 0 T).prod convex_univ,hTUnit,hs.scales⟩
  let V₀ := U₀ G
  let V₁ := U₁ G
  let V₂ := U₂ G
  let V₃ := U₃ G
  let V₄ := U₄ G
  let V₅ := U₅ G
  have hb₀ : G ≤ V₀ := by
    exact (le_mul_of_one_le_left hG₀ (by linarith : 1 ≤ 4*Cμ+1))
  have hb₁ : V₀ ≤ V₁ := by
    unfold V₀ V₁ U₁
    linarith [show 0 ≤ max 0 CI * U₀ G ^ pI by positivity, sq_nonneg (U₀ G)]
  have hwBig : max 0 CW * V₁^pW ≤ U := by
    apply le_trans _ hAllB
    unfold All V₁
    linarith [le_max_left 0 CX]
  have hTotal : V₀ ≤ U ∧ V₁ ≤ U ∧ V₂ ≤ U ∧ V₃ ≤ U ∧ V₄ ≤ U ∧ V₅ ≤ U := by
    unfold V₀ V₁ V₂ V₃ V₄ V₅
    have H := hAllB
    unfold All at H
    exact ⟨by linarith [le_max_left 0 CX],by linarith [le_max_left 0 CX],by linarith [le_max_left 0 CX],
      by linarith [le_max_left 0 CX],by linarith [le_max_left 0 CX],by linarith [le_max_left 0 CX]⟩
  have hs₀ : IsStageScale V₀ ε R (tubeTimes T) :=
    stageScale_of_larger hsUnit hb₀ (by rw [mul_comm]; exact εSmall hTotal.1)
  have hs₁ : IsStageScale V₁ ε R (tubeTimes T) :=
    stageScale_of_larger hs₀ hb₁ (by rw [mul_comm]; exact εSmall hTotal.2.1)
  have hb₃ : V₀ ≤ V₃ := by
    unfold V₀ V₃ U₃
    linarith [show 0 ≤ max 0 CO * G by positivity,show 0 ≤ CD*(max 0 CX*G^pX) by positivity,mul_nonneg hCA hG₀]
  have hs₃ : IsStageScale V₃ ε R (tubeTimes T) :=
    stageScale_of_larger hs₀ hb₃ (by rw [mul_comm]; exact εSmall hTotal.2.2.2.1)
  let κ := innerExponent w ε R Φ βₐ
  let Ξ := cutProfile R (innerCorrection hw L ε (S.δ/ε) lamₛ γ e₁ e₂)
  let Θ : Family (ℝ × Unit) := fun v y ↦ X.Θ (leave v) y
  let Ptime := ContinuousLinearMap.fst ℝ ℝ (Unit × ℝ)
  have hPtime (p : CurveStep.Parameter) : Ptime p = p.1 := rfl
  let F₀ (x : ℝ³) (p : CurveStep.Parameter) := Complex.I * X.α x p.1 - X.β x p.1
  let F₁ (x : ℝ³) (p : CurveStep.Parameter) := Complex.I * (X.α+X.a) x (Ptime p) - (X.β+X.b) x (Ptime p)
  let μ₀ := WaveResidual.pulled ε γ e₁ e₂ F₀
  let μ₁ := WaveResidual.pulled ε γ e₁ e₂ F₁
  rcases hStage.wave.2.2 with ⟨B,β₀,hB,hBε,hBA,hβ₀,hβ₀ε,hβProd,hβBounds,hOuterWave⟩
  have hnm : nμ+2 ≤ n := by dsimp [n]; omega
  have hεle : ε^2 ≤ ε^(5/4:ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε₁.le (by norm_num)
  obtain ⟨hβ₁,hα₀,hα₁⟩ := stage_outer_ambient hT hε hG hA' hβ₀ε hBε hnm
    hStage.toIsStageBase hβBounds hOuterWave
  have hMap : MapsTo Ptime K (Icc 0 T) := fun _ hz ↦ hz.1
  have hAmbient₀ := outer_ambient (n := nμ) hT hKu (norm_fst_le _ _ _) hMap
    hStage.outer.1.1 hStage.outer.1.2 hα₀ (slab_mono hβBounds hnm)
    (hβ₀ε.trans (mul_le_mul_of_nonneg_right hεle hG₀))
  have hAmbient₁ := outer_ambient (n := nμ) (α := X.α+X.a) (β := X.β+X.b) hT hKu (norm_fst_le _ _ _) hMap
    (hStage.outer.1.1.add hOuterWave.smooth.1) (hStage.outer.1.2.add hOuterWave.smooth.2) hα₁ hβ₁
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hεle (by norm_num : (0:ℝ) ≤ 2)) hG₀)
  have hOuter₀ := hOuter hK hKu hε hε₁.le hRε hβ₀
    (show 0 ≤ ε^(5/4:ℝ)*G+ε^(5/4:ℝ)*G by positivity)
    (IsTubeFamily.of_le hTube hnΓ) hAmbient₀.1 hAmbient₀.2.1 hAmbient₀.2.2
  have hOuter₁ := hOuter hK hKu hε hε₁.le hRε (show 0 ≤ 2*ε^2*G by positivity)
    (show 0 ≤ 2*ε^(5/4:ℝ)*G+2*ε^(5/4:ℝ)*G by positivity)
    (IsTubeFamily.of_le hTube hnΓ) hAmbient₁.1 hAmbient₁.2.1 hAmbient₁.2.2
  have hBμ : Cμ*(2*ε^2*G) ≤ ε^2*V₀ := by
    unfold V₀ U₀
    nlinarith only [show 0 ≤ Cμ*ε^2*G by positivity,show 0 ≤ ε^2*G by positivity]
  have hDμ : Cμ*(2*ε^(5/4:ℝ)*G+2*ε^(5/4:ℝ)*G) ≤ ε*V₀ := by
    have H := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPow hG₀) (show 0 ≤ Cμ by linarith)
    unfold V₀ U₀
    nlinarith only [H,show 0 ≤ ε*G by positivity]
  have hDμn : Cμ*ε*(2*ε^(5/4:ℝ)*G+2*ε^(5/4:ℝ)*G) ≤ ε^2*V₀ := by
    convert mul_le_mul_of_nonneg_left hDμ hε.le using 1 <;> ring
  have hΘ₀ : IsFieldSymbol w nμ (ε^2*V₀) 0 0 (uSet (tubeTimes T)) R Θ :=
    leave_field hT (TubeComparison.field_mono hStage.correction.2.2.2 (by omega)
      (mul_le_mul_of_nonneg_left hb₀ (sq_nonneg _)))
  have hσ₀ : (0:ℝ) ∈ Icc 0 A := ⟨le_rfl,hA.le⟩
  have hσ₁ : A ∈ Icc 0 A := ⟨hA.le,le_rfl⟩
  let lamE (σ : ℝ) := lamₛ ∘ TubeComparison.endpointParam (P := Unit) σ
  let γE (σ : ℝ) (s : ℝ) (v : ℝ × Unit) := γ s (TubeComparison.endpointParam σ v)
  let eE₁ (σ : ℝ) (s : ℝ) (v : ℝ × Unit) := e₁ s (TubeComparison.endpointParam σ v)
  let eE₂ (σ : ℝ) (s : ℝ) (v : ℝ × Unit) := e₂ s (TubeComparison.endpointParam σ v)
  have hEnds (σ : ℝ) (hσ : σ ∈ Icc 0 A) :
      IsTubeFamily L (nO+3) M m₀ (tubeTimes T) (lamE σ) (γE σ) (eE₁ σ) (eE₂ σ) :=
    tube_endpoint hT hA hσ (IsTubeFamily.of_le hTube hnOp)
  have hVels (σ : ℝ) (hσ : σ ∈ Icc 0 A) : ∀ F ∈ ({γE σ,eE₁ σ,eE₂ σ} : Set (ℝ → ℝ × Unit → ℝ³)),
      IsBoundedFamily nO M (tubeTimes T) fun s v ↦ c⁻¹ • fderivWithin ℝ (F s) (tubeTimes T) v (1,0) := by
    exact endpoint_velocities hT hA hσ (by dsimp [nO,nΓ]; omega : nO ≤ nΓ)
      hTube.curve.smooth hTube.fst.smooth hTube.snd.smooth hVel
  let op (σ : ℝ) := TubeOperator.coefficients ε c (TubeOperator.sample c (tubeTimes T) (γE σ) (eE₁ σ) (eE₂ σ))
  have hOps (σ : ℝ) (hσ : σ ∈ Icc 0 A) :
      IsSmallOperator nO (CO*G) ε (tubeTimes T) R (op σ) ∧
        IsCurveOperator ε c R T univ (γE σ) (eE₁ σ) (eE₂ σ) (op σ) := by
    obtain ⟨_,hSmall,hOp,_,_⟩ := hOperator uniqueDiffOn_univ hT hε (by linarith [hS.scale.2.1])
      (hεR.trans hdO') hS.logs.2.1 (Or.inr rfl) (hEnds σ hσ) (hVels σ hσ)
    exact ⟨hSmall,hOp⟩
  let atEnd (σ : ℝ) := TubeComparison.endpoint (P := Unit) σ
  let κE (σ : ℝ) (v : Q) (y : ℝ²) := κ (atEnd σ v) y + μ₁ (atEnd σ v) y
  let ΞE (σ : ℝ) (v : Q) (y : ℝ²) := Ξ (atEnd σ v) y + Θ v y
  have hCompareOut := hCompare (a := c) (G := V₀) (μ := μ₁) (Θ := Θ) hT hA hA₁ (by linarith [hS.scale.2.1]) (hS.logs.2.1.trans hb₀) hRR₁ hδC (Or.inr rfl) hs₀ convex_univ uniqueDiffOn_univ
    (εSmall ((mul_le_mul_of_nonneg_right (le_max_right 0 CC) (by positivity)).trans hTotal.2.2.1))
    (IsTubeFamily.of_le hTube (by omega)) (fun f hf ↦ boundedFamily_order (hVel f hf) (by omega))
    hΦ (hΦB nC (by omega)) (hOps 0 hσ₀).2 (hOps A hσ₁).2 hOuter₁.1
    (hOuter₁.2.1.mono (le_max_left _ _) hBμ)
    (fun j ↦ (hOuter₁.2.2.1 j).mono (le_max_left _ _) hDμn)
    (hOuter₁.2.2.2.1.mono (le_max_left _ _) hDμ)
    (fun u hu ↦ (hOuter₁.2.2.2.2 u hu).mono (le_max_left _ _) hDμ)
    (TubeComparison.field_mono hΘ₀ (le_max_left _ _) le_rfl)
  have hErrC : IsFieldSymbol w nR (V₂*ε^2*A) (-1) 0 (uSet (tubeTimes T)) R
        (fun v y ↦ stageResidual w (op A) (tubeTimes T) (κE A) (ΞE A) v y -
          stageResidual w (op 0) (tubeTimes T) (κE 0) (ΞE 0) v y -
          Complex.I*ε*fderiv ℝ (vortex w) y (f v.1 (TubeComparison.endpointParam A v.2) -
            f v.1 (TubeComparison.endpointParam 0 v.2))) := by
    exact field_mono hCompareOut.2.2 le_rfl
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right 0 CC) (by positivity)) (sq_nonneg _)) hA.le)
  let Xold := WaveResidual.pulled ε (γE 0) (eE₁ 0) (eE₂ 0) (fun x _ ↦ x)
  have hGeom₀ : ∀ τ ∈ Icc 0 T, lamₛ (endTime 0 τ) = X.lam τ ∧
      ∀ s, (γ s (endTime 0 τ),e₁ s (endTime 0 τ),e₂ s (endTime 0 τ)) = stageGeometry L b S X s τ :=
    fun τ hτ ↦ ⟨(hEnd τ hτ).1.1,fun s ↦ ((hEnd τ hτ).2 s).1⟩
  have hGeom₁ : ∀ τ ∈ Icc 0 T, lamₛ (endTime A τ) = Y.lam τ ∧
      ∀ s, (γ s (endTime A τ),e₁ s (endTime A τ),e₂ s (endTime A τ)) = stageGeometry L b S Y s τ :=
    fun τ hτ ↦ ⟨(hEnd τ hτ).1.2,fun s ↦ ((hEnd τ hτ).2 s).2⟩
  have hPoint₀ {v : Q} (hv : v ∈ uSet (tubeTimes T)) (y : ℝ²) :=
    endpoint_point (σ := 0) (fun t ht ↦ (hGeom₀ t ht).2) hv y
  have hPoint₁ {v : Q} (hv : v ∈ uSet (tubeTimes T)) (y : ℝ²) :=
    endpoint_point (σ := A) (fun t ht ↦ (hGeom₁ t ht).2) hv y
  rcases hStage.tube with ⟨Φold,βold,hPhaseOld,hFieldOld,hCutOld,hCoreOld,A',hA'₀,hA'₁,hAA,hH₂old⟩
  obtain ⟨j,hj⟩ := old_phase_shift hL hm₀ hρ₀.1 hT hA
    (IsTubeFamily.of_le hTube (by dsimp [nΓ]; omega : 7 ≤ nΓ)) hΦ (hΦB 0 (Nat.zero_le _))
    ⟨hPhaseOld.1,fun k hk ↦ hPhaseOld.2 k (hk.trans (Nat.zero_le _))⟩ hGeom₀
  let κold (v : Q) (y : ℝ²) := κ (atEnd 0 v) y + μ₀ (atEnd 0 v) y
  obtain ⟨hκexp,hFieldPhys⟩ := old_profile hw hε (hεR.trans hdρ) hFieldOld hGeom₀ hj
  have hField₀ (v : Q) (hv : v ∈ uSet (tubeTimes T)) (y : ℝ²) (hy : y ∈ ball 0 R) :
      X.U (Xold v y) (c*v.2.1) = Complex.exp (κold v y)*innerFactor w (ΞE 0 v) y :=
    (congrArg (fun x ↦ X.U x (c*v.2.1)) (hPoint₀ hv y)).trans (hFieldPhys v hv y hy)
  have hsFull : IsStageScale V₀ ε R K := ⟨hK,hKu,hs₀.scales⟩
  have hBg₀ := (hInner (G := V₀) (by linarith [hS.scale.2.1]) (hS.logs.2.1.trans hb₀) hRR₁ hδI hsFull
    (IsTubeFamily.of_le hTube hnΦ) hΦ (hΦB (nW+5) hnΦ)).1
  let forget := TubeComparison.forget (P := Unit)
  let forgetA := forget.toContinuousAffineMap
  have hForget : MapsTo forgetA (uSet K) (uSet (tubeTimes T)) := fun _ hz ↦ ⟨hz.1,hz.2.1,hz.2.2.1⟩
  have hΘfull : IsFieldSymbol w nW (ε^2*V₀) 0 0 (uSet K) R (fun v y ↦ Θ (forget v) y) :=
    pull_field forgetA (show ‖forgetA.contLinear‖ ≤ 1 from TubeComparison.forget_norm)
      hForget (uniqueDiffOn_univ.prod hKu) (uniqueDiffOn_univ.prod hTUnit)
      (field_mono hΘ₀ (le_max_right _ _) le_rfl)
  have hBμ₀ : Cμ*β₀ ≤ ε^2*V₀ :=
    (mul_le_mul_of_nonneg_left (hβ₀ε.trans (by linarith [show 0 ≤ ε^2*G by positivity])) (by linarith)).trans hBμ
  have hDμ₀ : Cμ*(ε^(5/4:ℝ)*G+ε^(5/4:ℝ)*G) ≤ ε*V₀ :=
    (mul_le_mul_of_nonneg_left (by linarith [show 0 ≤ ε^(5/4:ℝ)*G by positivity]) (by linarith)).trans hDμ
  have hDμ₀n : Cμ*ε*(ε^(5/4:ℝ)*G+ε^(5/4:ℝ)*G) ≤ ε^2*V₀ := by
    convert mul_le_mul_of_nonneg_left hDμ₀ hε.le using 1 <;> ring
  have hBgOldAll := dressed_background hsFull hBg₀ hOuter₀.1
    (hOuter₀.2.1.mono (le_max_right _ _) hBμ₀)
    (fun j ↦ (hOuter₀.2.2.1 j).mono (le_max_right _ _) hDμ₀n)
    (hOuter₀.2.2.2.1.mono (le_max_right _ _) hDμ₀)
    (fun u hu ↦ (hOuter₀.2.2.2.2 u hu).mono (le_max_right _ _) hDμ₀) hΘfull
  have hBgOld : IsSmallBackground w nW V₁ ε (tubeTimes T) R κold (ΞE 0) := by
    have H := endpoint_background hT hA uniqueDiffOn_univ hσ₀ hBgOldAll
    refine small_background_mono le_rfl ?_ hε.le H
    change CI*V₀^pI + V₀^2 ≤ max 0 CI*V₀^pI + V₀^2 + V₀
    exact (add_le_add (mul_le_mul_of_nonneg_right (le_max_right 0 CI) (pow_nonneg hU₀ pI)) le_rfl).trans
      (le_add_of_nonneg_right hU₀)
  let hPull (n : ℕ) (D p : ℝ) (φ : (ℝ × ℝ) → ℝ² → ℝ)
      (h : IsSymbol n D p (uSet (Icc 0 T)) (ball 0 R) φ) :=
    pull_symbol leave.toContinuousAffineMap (show ‖leave.toContinuousAffineMap.contLinear‖ ≤ 1 from norm_leave)
      (leave_maps T) (uniqueDiffOn_univ.prod hTUnit) (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)) isOpen_ball h
  have hH₂U : IsSymbol nW (ε^4*A'*V₁) 2 (uSet (tubeTimes T)) (ball 0 R)
      (fun v y ↦ (cutResidual ε (c*T) X.χ X.U (Xold v y) (c*v.2.1)).im) := by
    have H := hPull nW _ _ _ (hH₂old.mono (by omega)
      (mul_le_mul_of_nonneg_left (hb₀.trans hb₁) (by positivity)))
    exact symbol_congr H (fun z hz ↦ by
      change (cutResidual ε (c*T) X.χ X.U (stagePoint L b S X (leave z.1) z.2) (c*z.1.2.1)).im = _
      rw [← hPoint₀ hz.1 z.2]; rfl)
  have hCutU (v : Q) (hv : v ∈ uSet (tubeTimes T)) (y : ℝ²) (hy : y ∈ ball 0 R) :
      X.χ (Xold v y) (c*v.2.1) = matchingCutoff 8 y := by
    exact (congrArg (fun x ↦ X.χ x (c*v.2.1)) (hPoint₀ hv y)).trans (hCutOld _ (leave_maps T hv) y hy)
  have hCoreU : IsFieldSymbol w nR (ε^2*A*V₁) (-1) 0 (uSet (tubeTimes T)) R
      (fun v y ↦ matchingCutoff 8 y * gpResidual ε (c*T) X.U (Xold v y) (c*v.2.1) /
        Complex.exp (κold v y+logPart w (ΞE 0 v) y)) := by
    have H := leave_field hT (field_mono (n := nR) hCoreOld (by dsimp [n]; omega)
      (mul_le_mul_of_nonneg_left (hb₀.trans hb₁) (by positivity)))
    refine field_congr H hR (fun v hv y hy ↦ ?_)
    change _ * (_ / _) = _ * _ / _
    rw [hκexp v hv y hy,← hPoint₀ hv y,mul_div_assoc]; rfl
  have hVel₀ (F) (hF : F ∈ ({γE 0,eE₁ 0,eE₂ 0} : Set (ℝ → ℝ × Unit → ℝ³))) :=
    boundedFamily_order (hVels 0 hσ₀ F hF) (le_max_left nW nR)
  have hWaveErr := hWave (G := V₁) rfl hT (by linarith [hS.scale.2.1]) (hεR.trans hdW') (hS.logs.2.1.trans (hb₀.trans hb₁)) hs₁
    (εSmall ((mul_le_mul_of_nonneg_right (le_max_right 0 CW) (by positivity)).trans hwBig))
    hA.le hA₁ hA'₀ hA'₁ hAA (IsTubeFamily.of_le (hEnds 0 hσ₀) (by dsimp [nO]; omega))
    hVel₀ hBgOld hStage.field.1.1 hStage.field.1.2 hStage.field.2
    (wave_order hOuterWave (by dsimp [n]; omega)) hField₀ hCutU hH₂U hCoreU
  let fRad (v : Q) := slabRate T X.a (γE 0 v.1 v.2) v.2.1
  have hκWave (v : Q) (_hv : v ∈ uSet (tubeTimes T)) (y : ℝ²) (_hy : y ∈ ball 0 R) :
      κE 0 v y = κold v y + (Complex.I*X.a (Xold v y) v.2.1-X.b (Xold v y) v.2.1) := by
    have he : TubeComparison.endpointParam 0 v.2 = (v.2.1,v.2.2,0) := rfl
    simp only [κE,κold,μ₀,μ₁,F₀,F₁,WaveResidual.pulled,atEnd,Xold,γE,eE₁,eE₂,TubeComparison.endpoint_apply,he,Pi.add_apply,hPtime]
    push_cast
    ring
  have hWaveNorm := wave_operator (κ := κE 0) (Ξ := ΞE 0) (ε := ε) hw hL hm₀ hc hT hε hR (hEnds 0 hσ₀) (hεR.trans hdF')
    hStage.field.1.1 hOuterWave.smooth.1 hOuterWave.smooth.2 (hOps 0 hσ₀).2
    hCompareOut.1 hField₀ hκWave (field_mono (C := (max 0 CW*V₁^pW+V₁)*ε^2*A) hWaveErr le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_right (le_max_right 0 CW) (pow_nonneg hU₁ pW)) le_rfl) (sq_nonneg _)) hA.le))
  let e (v : Q) :=
    f v.1 (TubeComparison.endpointParam A v.2) - f v.1 (TubeComparison.endpointParam 0 v.2) +
      (2:ℝ) • normalComponents (eE₁ 0 · v.2) (eE₂ 0 · v.2) v.1
        (gradient (X.a · v.2.1) (γE 0 v.1 v.2))
  have hJetE : JetBound nR (uSet (tubeTimes T)) e (max 0 CX*G^pX*ε*A) := by
    have H := ModulationTime.family_comp (V := tubeTimes T) (n := nR) (ContinuousLinearMap.fst ℝ ℝ Unit)
      (ContinuousLinearMap.norm_fst_le ..) (fun _ hv ↦ hv.1) (uniqueDiffOn_Icc hT) hTUnit (by positivity)
      (CurveStep.finite_family_mono hDef (by dsimp [nΓ,nO]; omega)
        (fun _ _ ↦ mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right 0 CX) (by positivity)) hε.le) hA.le))
    exact ModulationTime.jet_of_family (by positivity) H
  have hErrD := hDefect (ε := ε) hT hR hε.le hJetE
  have hCEq : CD * ε * (max 0 CX*G^pX*ε*A) = (CD*(max 0 CX*G^pX))*ε^2*A := by ring
  rw [hCEq] at hErrD
  have hSumErr := field_add (uniqueDiffOn_univ.prod hTUnit)
    (field_add (uniqueDiffOn_univ.prod hTUnit) hErrC hWaveNorm) hErrD
  have hErr : IsFieldSymbol w nR (ε^2*A*V₃) (-1) 0 (uSet (tubeTimes T)) R
      (fun v y ↦ stageResidual w (op A) (tubeTimes T) (κE A) (ΞE A) v y - waveRadial ε w fRad v y) := by
    have hCsum : V₂ + (max 0 CW*V₁^pW+V₁) + CD*(max 0 CX*G^pX) ≤ V₃ := by
      unfold V₃ U₃ V₂ V₁
      linarith [show 0 ≤ max 0 CO * G by positivity,mul_nonneg hCA hG₀]
    have hB : V₂*ε^2*A + (max 0 CW*V₁^pW+V₁)*ε^2*A + CD*(max 0 CX*G^pX)*ε^2*A ≤ ε^2*A*V₃ := by
      calc
        _ = (V₂ + (max 0 CW*V₁^pW+V₁) + CD*(max 0 CX*G^pX))*ε^2*A := by ring
        _ ≤ V₃*ε^2*A := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCsum (sq_nonneg _)) hA.le
        _ = _ := by ring
    refine field_congr (field_mono hSumErr le_rfl hB) hR (fun v _ y _ ↦ ?_)
    dsimp only [Pi.add_apply,e,waveNormal,fRad,T]
    rw [map_add,map_sub,map_smul]
    simp only [Complex.real_smul,Complex.ofReal_ofNat,vortex_eq]
    ring
  have hBgNew : IsSmallBackground w nR V₂ ε (tubeTimes T) R (κE A) (ΞE A) :=
    small_background_mono le_rfl (mul_le_mul_of_nonneg_right (le_max_right 0 CC) (by positivity)) hε.le hCompareOut.2.1
  have hBgB := small_background_mono (le_max_left nB m) (show V₂ ≤ V₃ by
    unfold V₂ V₃ U₃
    linarith [show 0 ≤ CD*(max 0 CX*G^pX) by positivity,show 0 ≤ max 0 CO*G by positivity,mul_nonneg hCA hG₀])
    hε.le hBgNew
  have hAxis' : IsSymbol nR (CA*A) 0 (uSet (tubeTimes T)) univ (fun v _ ↦ fRad v) :=
    hAxis hT (boundedFamily_order (hEnds 0 hσ₀).curve (by dsimp [nO]; omega))
      (CutSource.rate_smooth hT hOuterWave.smooth.1) (slab_mono hOuterWave.rate.1 (by dsimp [n]; omega))
  have hAxisB : CA ≤ V₃ := by
    have H := le_mul_of_one_le_right hCA hG
    unfold V₃ U₃
    linarith [show 0 ≤ CD*(max 0 CX*G^pX) by positivity,show 0 ≤ max 0 CO*G by positivity]
  obtain ⟨ψ,hψS,hψ₀,hψP,hψ,hψCut,hψErr⟩ :=
    hBatch hs₃ (εSmall ((mul_le_mul_of_nonneg_right (le_max_right 0 CB) (by positivity)).trans hTotal.2.2.2.2.1))
      hA.le hA₁ (small_operator_mono (by dsimp [nO,nR]; omega) (by
        have H := mul_le_mul_of_nonneg_right (le_max_right 0 CO) hG₀
        unfold V₃ U₃
        linarith [show 0 ≤ CD*(max 0 CX*G^pX) by positivity,mul_nonneg hCA hG₀])
        hε.le (hOps A hσ₁).1)
      hBgB (hAxis'.mono (le_max_left nB m) (by
        rw [mul_comm A]; exact mul_le_mul_of_nonneg_right hAxisB hA.le))
      (field_mono hErr (le_max_left nB m) le_rfl)
  let Δ := cutProfile R ψ
  let Z := insertBatch S Y ψ
  let Φ₁ (s t : ℝ) (y : ℝ²) := Φ s (endTime A t) y
  let β₁ (s t : ℝ) := βₐ s (endTime A t)
  have hPhaseNew : IsStagePhase L ρ₀ b C₀ S m Y Φ₁ β₁ := by
    have hPhase (k : ℕ) (hk : k ≤ m) := phase_affine (endTime A) (endTime_norm A) (endTime_maps hσ₁)
      hKu (uniqueDiffOn_Icc hT) hΦ (hΦB k (hk.trans (by dsimp [nΓ]; omega)))
    have hEq : ∀ τ ∈ Icc 0 T, Z.lam τ = lamₛ (endTime A τ) ∧
        (fun s ↦ (stageGeometry L b S Y s τ).1) = (γ · (endTime A τ)) ∧
        (fun s ↦ (stageGeometry L b S Y s τ).2.1) = (e₁ · (endTime A τ)) ∧
        (fun s ↦ (stageGeometry L b S Y s τ).2.2) = (e₂ · (endTime A τ)) := by
      intro τ hτ
      have H := hGeom₁ τ hτ
      exact ⟨H.1.symm,funext fun s ↦ (congrArg Prod.fst (H.2 s)).symm,
        funext fun s ↦ (congrArg (fun z : ℝ³ × ℝ³ × ℝ³ ↦ z.2.1) (H.2 s)).symm,
        funext fun s ↦ (congrArg (fun z : ℝ³ × ℝ³ × ℝ³ ↦ z.2.2) (H.2 s)).symm⟩
    exact ⟨(phase_congr hEq (hPhase 0 (Nat.zero_le _)).1 (hPhase 0 (Nat.zero_le _)).2).1,
      fun k hk ↦ (phase_congr hEq (hPhase k hk).1 (hPhase k hk).2).2⟩
  have hPeriodic : IsStagePeriodic (op A) (tubeTimes T) R L (κE A) (ΞE A) :=
    endpoint_periodic hw (R₁ := S.δ/ε) hε (hεR.trans hdρ) hσ₁ hTube hΦ
      (fun s v y ↦ hStage.correction.2.1 s v.1 y)
  have hSplitCut : IsSplitSymbol w m (V₄*ε*A) ε (uSet (tubeTimes T)) R Δ := by
    obtain ⟨F,H,he,hF,hH⟩ := hψCut
    have Hrate : CB*V₃^pB*ε*A ≤ V₄*ε*A :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right 0 CB) (by positivity)) hε.le) hA.le
    exact ⟨F,H,he,field_mono hF le_rfl Hrate,
      field_mono hH le_rfl (mul_le_mul_of_nonneg_left Hrate hε.le)⟩
  have hΔSum := hSum hs₃ (show 0 ≤ V₄*ε*A by positivity) hSplitCut
  have hΔBound : IsFieldSymbol w m (V₅*ε*A) 0 (-1) (uSet (tubeTimes T)) R Δ := by
    refine field_mono hΔSum le_rfl ?_
    unfold V₅ U₅
    have H : Csum*V₃ ≤ 1+max 0 Csum*V₃ := by linarith [mul_le_mul_of_nonneg_right (le_max_right 0 Csum) hU₃]
    calc
      _ = (Csum*V₃)*(V₄*ε*A) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right H (by positivity)).trans_eq (by ring)
  have heκ (v : ℝ × ℝ) (hv : v ∈ uSet (Icc 0 T)) (y : ℝ²) :
      stageExponent w L b S Y Φ₁ β₁ v y = κE A (enter v) y := by
    have H := endpoint_exponent (w := w) (σ := A) (Φ := Φ) (β := βₐ) (fun t ht ↦ (hGeom₁ t ht).2) v hv y
    simpa only [κE,κ,μ₁,F₁,atEnd,hα,hβ,Pi.add_apply,hPtime] using H
  have heΞ (v : ℝ × ℝ) (hv : v ∈ uSet (Icc 0 T)) (y : ℝ²) :
      stageCorrection hw L b S Y v y = ΞE A (enter v) y := by
    rw [endpoint_correction hw (σ := A) hGeom₁ v hv y]
    change Ξ (atEnd A (enter v)) y + Y.Θ v y = Ξ (atEnd A (enter v)) y + X.Θ v y
    rw [hΘ]
  have hUpper : CX*G^pX + V₅ ≤ U := by
    apply le_trans _ hAllB
    unfold All V₅
    linarith [mul_le_mul_of_nonneg_right (le_max_right 0 CX) (pow_nonneg hG₀ pX),le_max_left 0 CX]
  have hUpperBg : V₂+V₅ ≤ U := by
    apply le_trans _ hAllB
    unfold V₂ V₅ All
    linarith [le_max_left 0 CX]
  have HE := finish_stage hw hm₀ hT hc hε hR (hεR.trans hdF') hA.le hA₁ (hA'.trans hPow)
    hU₅ hUpper hUpperBg hTotal.2.2.2.2.1
    (CurveStep.base_mono hY (by dsimp [nΓ]; omega : m ≤ nΓ)) hPhaseNew (hEnds A hσ₁) (hOps A hσ₁).2
    (small_background_mono (le_max_right nB m) le_rfl hε.le hBgNew)
    heκ heΞ (fun v hv y ↦ hPoint₁ hv y) hψ₀ (hψP L hPeriodic) hSplitCut hΔBound
    (field_mono hψErr le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (le_max_right 0 CB) (by positivity)).trans hTotal.2.2.2.2.1)
      (by positivity)) hA.le))
  obtain ⟨hZ,hSplitZ,hZPhase,hZBg,hZRes⟩ := HE
  have hCX : CX ≤ C := by
    have H : All 1 ≤ C := by simpa only [one_pow,mul_one] using (hAll 1 le_rfl).2
    refine (le_max_right 0 CX).trans (le_trans ?_ H)
    unfold All
    linarith [h₀.nonneg (x := 1) le_rfl,h₁.nonneg (x := 1) le_rfl,h₂.nonneg (x := 1) le_rfl,
      h₃.nonneg (x := 1) le_rfl,h₄.nonneg (x := 1) le_rfl,h₅.nonneg (x := 1) le_rfl,
      hW.nonneg (x := 1) le_rfl,hX.nonneg (x := 1) le_rfl]
  refine ⟨Z,Φ₁,β₁,hZ,hα,hβ,?_,?_,?_,hZPhase,hZBg,hZRes⟩
  · exact CurveStep.finite_family_mono hz (by dsimp [nΓ]; omega)
      (fun _ _ ↦ mul_le_mul_of_nonneg_right hCX hA.le)
  · exact CurveStep.finite_family_mono hz' (by dsimp [nΓ]; omega)
      (fun _ _ ↦ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCX hc.le) hA.le)
  · simpa only [hΘ] using hSplitZ
end GPFilament
