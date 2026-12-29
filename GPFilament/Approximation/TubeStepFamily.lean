/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module
public import GPFilament.Approximation.TubeStepFamilyFinish
import GPFilament.Approximation.CurveStepFamilyPhase
import GPFilament.Approximation.TubeStepFamilyEndpoints
import GPFilament.Approximation.TubeStepFamilyBounds
import GPFilament.Approximation.TubeStepFamilyWaveOperator
import GPFilament.Approximation.TubeStep
import GPFilament.Approximation.ParamJetCalculus

/-! # Inserting the wave and correcting the residual in the new tube -/

@[expose] public noncomputable section
open Set Metric Function GLSolvability
open scoped ContDiff InnerProductSpace Real
namespace GPFilament
open TubeStep PhaseKernel ProfileUpdate InnerField SymbolCalculus TubeComparison WaveResidual ContinuousLinearMap CurveStep
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 10000000 in
/-- A11 (Lemma 6.4 with the variations), second part of one step for a family of initial curves: the wave is inserted, the curves move, and a batch of `J` inner corrections removes the residual in the tube. Every
family of fields with the new form in the tube has the small residual, with all derivatives in the parameter. -/
theorem tube_step_family {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀) {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T₀ R 𝔞 δ 𝔠 b) (hc₀ : ∀ r ≥ 1, |coreConstant w r| ≤ c₀) :
    ∃ r₁ > 0, ∀ r₀ ∈ Ioc 0 r₁, ∀ N : ℕ → ℝ, ∃ ρₘ > 0, ∀ ρ₀ ∈ Ioc 0 ρₘ, ∃ C₁ : ℕ → ℝ, ∀ C₀ : ℕ → ℝ, (∀ n, C₁ n ≤ C₀ n) → ∃ d > 0, ∀ (J m : ℕ), 2 ≤ J → ∃ (m' n : ℕ) (C : ℝ),
      ∀ {V : Set P} {S : SettingFamily P} {G A : ℝ} {X : StageFamily P}, IsOpen V → Convex ℝ V → V.Nonempty →
      S.δ ≤ d → IsSettingFamily V L T₀ r₀ ρ₁ N b m' G S → C * G ^ n * S.ε ^ (1 / 4 : ℝ) ≤ 1 → 0 < A → A ≤ S.ε ^ (5 / 4 : ℝ) → IsStageFamily hw V L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m' G A X →
      ∃ (X' : StageFamily P) (Φ : ℝ → ℝ × P → ℝ² → ℝ) (βₐ : ℝ → ℝ × P → ℝ),
        IsFamilyBase w V L r₀ ρ₁ 𝔾 b S m (C * G ^ n) (S.ε ^ (1 / 4 : ℝ) * A) X' ∧ X'.α = X.α + X.a ∧ X'.β = X.β + X.b ∧
        IsBoundedFamily m (fun _ ↦ C * A) (Icc 0 S.T ×ˢ V) (X'.z - X.z) ∧ IsBoundedFamily m (fun _ ↦ C * S.c * A) (Icc 0 S.T ×ˢ V) (fun s v ↦ derivWithin (fun τ ↦ (X'.z - X.z) s (τ, v.2)) (Icc 0 S.T) v.1) ∧
        IsSplitSymbol w m (C * G ^ n * S.ε * A) S.ε (univ ×ˢ (Icc 0 S.T ×ˢ V)) S.R (fun v y ↦ X'.Θ v y - X.Θ v y) ∧ IsFamilyPhase V L ρ₀ b C₀ S m X' Φ βₐ ∧
        IsSmallBackground w m (C * G ^ n) S.ε (Icc 0 S.T ×ˢ V) S.R
          (fun v y ↦ stageExponent w L b (S.member v.2.2) (X'.member v.2.2) (fun s τ ↦ Φ s (τ, v.2.2)) (fun s τ ↦ βₐ s (τ, v.2.2)) (v.1, v.2.1) y)
          (fun v y ↦ stageCorrection hw L b (S.member v.2.2) (X'.member v.2.2) (v.1, v.2.1) y) ∧
        ∀ W : P → ℝ³ → ℝ → ℂ, ContDiffOn ℝ ∞ (fun z : P × ℝ³ × ℝ ↦ W z.1 z.2.1 z.2.2) (V ×ˢ univ ×ˢ Icc 0 (S.c * S.T)) →
          (∀ p ∈ V, IsStageField hw L b (S.member p) (X'.member p) (fun s τ ↦ Φ s (τ, p)) (fun s τ ↦ βₐ s (τ, p)) (W p)) →
          IsFieldSymbol w m (C * G ^ n * S.ε ^ (J + 1) * A) (J - 2) (J - 1) (univ ×ˢ (Icc 0 S.T ×ˢ V)) S.R
            (fun v y ↦ fieldResidual hw L b (S.member v.2.2) (X'.member v.2.2) (fun s τ ↦ Φ s (τ, v.2.2)) (fun s τ ↦ βₐ s (τ, v.2.2)) (W v.2.2) (v.1, v.2.1) y) := by
  classical
  have hL : 0 < L := Fact.out
  obtain ⟨r₁,hr₁,hCurve⟩ := curve_step_family (P := P) hw hT₀ h𝔾 hb hc₀
  refine ⟨r₁,hr₁,?_⟩
  intro r₀ hr₀ N
  obtain ⟨m₀,hm₀,M,ρₘ,hρₘ,hCurve⟩ := hCurve r₀ hr₀ N
  refine ⟨ρₘ,hρₘ,?_⟩
  intro ρ₀ hρ₀
  obtain ⟨C₁,hCurve⟩ := hCurve ρ₀ hρ₀
  refine ⟨C₁,?_⟩
  intro C₀ hC₀
  obtain ⟨dI,hdI,hInner⟩ := inner_field_properties (P := ℝ × (P × ℝ)) hw hL hm₀ M C₀ hρ₀.1
  obtain ⟨dC,hdC,hCompare⟩ := tube_comparison (P := P) hw hL hm₀ M C₀ hρ₀.1
  obtain ⟨dW,hdW,hWave⟩ := wave_in_family_tube (P := P) hw hL hm₀ M
  obtain ⟨dO,hdO,_,hOperator⟩ := inner_operator_model (P := P) hL hm₀ M
  let dF := m₀^2/(4*(m₀^2+|M 2|))
  have hdF : 0 < dF := by dsimp [dF]; positivity
  obtain ⟨d,hd,hd₁,hdρ,hdI',hdC',hdW',hdO',hdF'⟩ :=
    family_tube_radius hρ₀.1 hdI hdC hdW hdO hdF
  refine ⟨d,hd,?_⟩
  intro J m hJ
  obtain ⟨nB,pB,CB,hBatch⟩ := radiative_batch_split hw hJ m
  obtain ⟨Csum,hSum⟩ := IsSplitSymbol.sum (w := w) m
  let nR := max nB m
  obtain ⟨nC,pC,CC,hCompare⟩ := hCompare nR
  obtain ⟨nW,pW,CW,hWave⟩ := hWave nR
  obtain ⟨pI,CI,hInner⟩ := hInner nW
  obtain ⟨CA,hCA,hAxis⟩ := family_axis_symbol (P := P) M nR
  obtain ⟨CD,hCD,hDefect⟩ := family_defect_error (P := P) hw nR
  let nO := max nW nR
  obtain ⟨_,_,CO,hOperator⟩ := hOperator nO
  let nμ := max nC nW
  obtain ⟨Cμ,hCμ,hOuter⟩ := outer_symbol (P := ℝ × (P × ℝ)) hL hm₀ M nμ
  let nΓ := max (m+7) (max (nμ+3) (max (nW+5) (nO+3)))
  obtain ⟨nX,pX,CX,hCurve⟩ := hCurve C₀ hC₀ nΓ
  let n := max nX (nΓ+3)
  have hCμ₀ : 0 ≤ Cμ := zero_le_one.trans hCμ
  let Dμ := (2:ℝ)^(nμ+2)
  let DW := (2:ℝ)^(nW+3)
  have hDW : 1 ≤ DW := one_le_pow₀ (by norm_num)
  let U₀ (G : ℝ) := ((3*Dμ+1)*Cμ+1)*G
  let U₁ (G : ℝ) := max 0 CI*U₀ G^pI + U₀ G^2 + U₀ G
  let U₂ (G : ℝ) := max 0 CC*U₀ G^pC
  let U₃ (G : ℝ) := DW*(max 0 CW*U₁ G^pW+U₁ G)+U₂ G+CD*(max 0 CX*G^pX)+
    max 0 CO*G+U₀ G+U₁ G+U₂ G+max 0 CX*G^pX+CA*G
  let U₄ (G : ℝ) := max 0 CB*U₃ G^pB
  let U₅ (G : ℝ) := (1+max 0 Csum*U₃ G)*U₄ G
  let All (G : ℝ) := 16*G+U₀ G+U₁ G+U₂ G+U₃ G+U₄ G+U₅ G+
    max 0 CW*U₁ G^pW+max 0 CX*G^pX+max 0 CX+DW
  have uG := PolynomialBound.id
  have h₀ : PolynomialBound U₀ := (PolynomialBound.const (by positivity : 0 ≤ (3*Dμ+1)*Cμ+1)).mul uG
  have h₁ : PolynomialBound U₁ := (((PolynomialBound.const (le_max_left 0 CI)).mul (h₀.pow pI)).add (h₀.pow 2)).add h₀
  have h₂ : PolynomialBound U₂ := (PolynomialBound.const (le_max_left 0 CC)).mul (h₀.pow pC)
  have hW := (PolynomialBound.const (le_max_left 0 CW)).mul (h₁.pow pW)
  have hX := (PolynomialBound.const (le_max_left 0 CX)).mul (uG.pow pX)
  have hD := (PolynomialBound.const hCD).mul hX
  have hO := (PolynomialBound.const (le_max_left 0 CO)).mul uG
  have h₃ : PolynomialBound U₃ :=
    (((((((((PolynomialBound.const (by positivity : 0 ≤ DW)).mul (hW.add h₁)).add h₂).add hD).add hO).add h₀).add h₁).add h₂).add hX).add
      ((PolynomialBound.const hCA).mul uG)
  have h₄ : PolynomialBound U₄ := (PolynomialBound.const (le_max_left 0 CB)).mul (h₃.pow pB)
  have h₅ : PolynomialBound U₅ :=
    ((PolynomialBound.const zero_le_one).add ((PolynomialBound.const (le_max_left 0 Csum)).mul h₃)).mul h₄
  have hBaseRate := (PolynomialBound.const (by norm_num : (0:ℝ) ≤ 16)).mul uG
  have hAll : PolynomialBound All :=
    hBaseRate.add h₀ |>.add h₁ |>.add h₂ |>.add h₃ |>.add h₄ |>.add h₅ |>.add hW |>.add hX
      |>.add (PolynomialBound.const (le_max_left 0 CX)) |>.add (PolynomialBound.const (by positivity : 0 ≤ DW))
  obtain ⟨C,p,hC,hAll⟩ := hAll
  refine ⟨n,p,C,?_⟩
  intro V S G A X ho hv hne hδ hSetting hSmall hA hA' hStage
  obtain ⟨p₀,hp₀⟩ := hne
  have hS := hSetting.member p₀ hp₀
  let ε := S.ε
  let T := S.T
  let R := S.R
  let c := S.c
  let U := C*G^p
  have hG := hS.logs.1
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  have hε : 0 < ε := hS.scale.1
  have hT : 0 < T := hS.scale.2.2.1
  obtain ⟨hc,_,_,hε₁,_,_,_,_,_,hPow⟩ := CurveStep.curve_scales hS
  have hεHalf : ε ≤ 1/2 := (show ε ≤ 1/3 from hS.scale.2.1).trans (by norm_num)
  have hεQ := tube_quarter_ge hε hε₁.le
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
  have hR : 5 ≤ R := (by norm_num : (5:ℝ) ≤ 20).trans hs.scales.2.2.2.1
  have hRε : ε*R ≤ 1 := (hεR.trans hd₁).trans (by norm_num)
  have ⟨hδI,hδC⟩ := And.intro (tube_scaled_delta hε (hδ.trans hdI')) (tube_scaled_delta hε (hδ.trans hdC'))
  have enterSmall {s : ℝ} (hs' : s ≤ U) : s*ε^(1/4:ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hs' (Real.rpow_nonneg hε.le _)).trans hSmall
  have εSmall {s : ℝ} (hs' : s ≤ U) : s*ε ≤ 1 :=
    (mul_le_mul_of_nonneg_right hs' hε.le).trans hεU
  have hA_curve : CX*G^pX ≤ U := by
    apply (mul_le_mul_of_nonneg_right (le_max_right 0 CX) (by positivity)).trans
    apply le_trans _ hAllB
    unfold All
    linarith [le_max_left 0 CX]
  obtain ⟨Y,gₛ,lamₛ,Φ,βₐ,hY,hα,hβ,hΘ,hz,hz',hEnd,hTube,hVel,hΦ,hΦB,hDef⟩ :=
    hCurve (by dsimp [n]; omega) ho hv ⟨p₀,hp₀⟩ hSetting (enterSmall hA_curve) hA hA' hStage
  let K := familyParams V T A
  let Tset := Icc 0 T ×ˢ V
  let Γ := turnedGeometry L S.n (fun v : ℝ × (P × ℝ) ↦ b (c*v.1))
    (fun s v ↦ X.z s (v.1,v.2.1) + (v.2.2/A) • (Y.z s (v.1,v.2.1)-X.z s (v.1,v.2.1))) gₛ lamₛ
  let γ (s : ℝ) (v : ℝ × (P × ℝ)) := (Γ s v).1
  let e₁ (s : ℝ) (v : ℝ × (P × ℝ)) := (Γ s v).2.1
  let e₂ (s : ℝ) (v : ℝ × (P × ℝ)) := (Γ s v).2.2
  let f (s : ℝ) (v : ℝ × (P × ℝ)) :=
    curveDefect w L (lamₛ v) ε (S.δ/ε) (γ · v) (e₁ · v) (e₂ · v)
      (fun s ↦ c⁻¹ • fderivWithin ℝ (γ s) K v (1,0)) s
  have hnΓ : nμ+3 ≤ nΓ := (le_max_left _ _).trans (le_max_right _ _)
  have hnΦ : nW+5 ≤ nΓ := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hnOp : nO+3 ≤ nΓ := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hK := (convex_Icc 0 T).prod (hv.prod (convex_Icc 0 A))
  have hKu := (uniqueDiffOn_Icc hT).prod (ho.uniqueDiffOn.prod (uniqueDiffOn_Icc hA))
  have hTset := (uniqueDiffOn_Icc hT).prod ho.uniqueDiffOn
  have hsFamily : IsStageScale G ε R Tset := ⟨(convex_Icc 0 T).prod hv,hTset,hs.scales⟩
  let V₀ := U₀ G
  let V₁ := U₁ G
  let V₂ := U₂ G
  let V₃ := U₃ G
  let V₄ := U₄ G
  let V₅ := U₅ G
  have hb₀ : G ≤ V₀ := by
    exact (le_mul_of_one_le_left hG₀ (le_add_of_nonneg_left (by positivity : 0 ≤ (3*Dμ+1)*Cμ)))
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
  have hs₀ : IsStageScale V₀ ε R Tset :=
    stageScale_of_larger hsFamily hb₀ (by rw [mul_comm]; exact εSmall hTotal.1)
  have hs₁ : IsStageScale V₁ ε R Tset :=
    stageScale_of_larger hs₀ hb₁ (by rw [mul_comm]; exact εSmall hTotal.2.1)
  have hWaveBudget : 0 ≤ DW*(max 0 CW*U₁ G^pW+U₁ G) := mul_nonneg (by positivity) (add_nonneg hWB hU₁)
  have hb₃ : V₀ ≤ V₃ := by
    unfold V₀ V₃ U₃
    linarith [show 0 ≤ max 0 CO * G by positivity,show 0 ≤ CD*(max 0 CX*G^pX) by positivity,mul_nonneg hCA hG₀]
  have hs₃ : IsStageScale V₃ ε R Tset :=
    stageScale_of_larger hs₀ hb₃ (by rw [mul_comm]; exact εSmall hTotal.2.2.2.1)
  let κ := innerExponent w ε R Φ βₐ
  let Ξ := cutProfile R (innerCorrection hw L ε (S.δ/ε) lamₛ γ e₁ e₂)
  let Θ : Family (ℝ × P) := X.Θ
  let F₀ (x : ℝ³) (p : ℝ × (P × ℝ)) := Complex.I * X.α p.2.1 x p.1 - X.β p.2.1 x p.1
  let F₁ (x : ℝ³) (p : ℝ × (P × ℝ)) := Complex.I * (X.α+X.a) p.2.1 x p.1 - (X.β+X.b) p.2.1 x p.1
  let μ₀ := WaveResidual.pulled ε γ e₁ e₂ F₀
  let μ₁ := WaveResidual.pulled ε γ e₁ e₂ F₁
  rcases hStage.wave with ⟨B,β₀,hB,hBε,hBA,hβ₀,hβ₀ε,hβProd,hβBounds,hSm,hOuterWave⟩
  have haSm : IsSmoothSlabFamily V T X.a := hSm _ (by simp)
  have hbSm : IsSmoothSlabFamily V T X.b := hSm _ (by simp)
  have hnm : nμ+2 ≤ n := by dsimp [n]; omega
  have hb₀J := family_wave_jet (n := nμ+2) hT ho hβ₀ hStage.outer.1.2
    (fun j hj p hp v hv ↦ slab_mono (hβBounds j (hj.trans hnm) p hp v hv) hnm)
  have hbJ := family_wave_jet (n := nμ+2) hT ho hB hbSm
    (fun j hj p hp v hv ↦ slab_mono (hOuterWave j (hj.trans hnm) p hp v hv).size.1 hnm)
  have hβJ : JetBound (nμ+2) (univ ×ˢ Tset) (uncurry (ambientPhase (X.β+X.b))) (2*Dμ*ε^2*G) :=
    ((hb₀J.add hbJ (uniqueDiffOn_univ.prod hTset)).mono (by
      change Dμ*β₀+Dμ*B ≤ _
      nlinarith only [mul_le_mul_of_nonneg_left hβ₀ε (by positivity : 0 ≤ Dμ),
        mul_le_mul_of_nonneg_left hBε (by positivity : 0 ≤ Dμ)])).congr (fun _ _ ↦ rfl)
  let η := ε^(5/4:ℝ)*G
  have hα₀ : ∀ j, 1 ≤ j → j ≤ nμ+2 → ∀ x ∈ V ×ˢ univ ×ˢ Icc 0 T,
      ‖iteratedFDerivWithin ℝ j (fun z : P × ℝ³ × ℝ ↦ X.α z.1 z.2.1 z.2.2)
          (V ×ˢ univ ×ˢ Icc 0 T) x‖ ≤ η :=
    fun j hj hj' ↦ hStage.outer.2 j hj (hj'.trans hnm)
  have haRaw := TubeStep.joint_jet_of_onJets ho hT haSm (nμ+2) hA.le
    (fun j hj p hp v hv ↦ slab_mono (hOuterWave j (hj.trans hnm) p hp v hv).value hnm)
  have hα₁ := family_outer_phase_add hT ho (hA'.trans (le_mul_of_one_le_right (Real.rpow_nonneg hε.le _) hG))
    hStage.outer.1.1 hα₀ haRaw
  have hAmbient₀ := family_outer_ambient hT ho.uniqueDiffOn hA hStage.outer.1.1 hα₀ hb₀J
  have hAmbient₁ := family_outer_ambient hT ho.uniqueDiffOn hA (show IsSmoothSlabFamily V T (X.α+X.a) from hStage.outer.1.1.add haSm) hα₁ hβJ
  have hεle := tube_square_le hε hε₁.le
  have hOuter₀ := hOuter hK hKu hε hε₁.le hRε (show 0 ≤ Dμ*β₀ by positivity)
    (show 0 ≤ η+Dμ*β₀ by positivity) (IsTubeFamily.of_le hTube hnΓ)
    hAmbient₀.1 hAmbient₀.2.1 hAmbient₀.2.2
  have hOuter₁ := hOuter hK hKu hε hε₁.le hRε (show 0 ≤ 2*Dμ*ε^2*G by positivity)
    (show 0 ≤ (Dμ+1)*η+2*Dμ*ε^2*G by positivity) (IsTubeFamily.of_le hTube hnΓ)
    hAmbient₁.1 hAmbient₁.2.1 hAmbient₁.2.2
  obtain ⟨hBμ,hDμ₀aux,hDμ,hDμn⟩ :=
    family_outer_budget hε.le hεle hPow hG₀ hCμ₀ (by positivity : 0 ≤ Dμ) hβ₀ε
  have hΘ₀ : IsFieldSymbol w nμ (ε^2*V₀) 0 0 (uSet Tset) R Θ :=
    TubeComparison.field_mono hStage.correction (by omega) (mul_le_mul_of_nonneg_left hb₀ (sq_nonneg _))
  have hσ₀ : (0:ℝ) ∈ Icc 0 A := ⟨le_rfl,hA.le⟩
  have hσ₁ : A ∈ Icc 0 A := ⟨hA.le,le_rfl⟩
  let lamE (σ : ℝ) := lamₛ ∘ TubeComparison.endpointParam (P := P) σ
  let γE (σ : ℝ) (s : ℝ) (v : ℝ × P) := γ s (TubeComparison.endpointParam σ v)
  let eE₁ (σ : ℝ) (s : ℝ) (v : ℝ × P) := e₁ s (TubeComparison.endpointParam σ v)
  let eE₂ (σ : ℝ) (s : ℝ) (v : ℝ × P) := e₂ s (TubeComparison.endpointParam σ v)
  have hEnds (σ : ℝ) (hσ : σ ∈ Icc 0 A) :
      IsTubeFamily L (nO+3) M m₀ Tset (lamE σ) (γE σ) (eE₁ σ) (eE₂ σ) :=
    family_tube_endpoint hTset hKu hσ (IsTubeFamily.of_le hTube hnOp)
  have hVels (σ : ℝ) (hσ : σ ∈ Icc 0 A) : ∀ F ∈ ({γE σ,eE₁ σ,eE₂ σ} : Set (ℝ → ℝ × P → ℝ³)),
      IsBoundedFamily nO M Tset fun s v ↦ c⁻¹ • fderivWithin ℝ (F s) Tset v (1,0) := by
    exact family_endpoint_velocities hTset hKu hσ (by dsimp [nO,nΓ]; omega : nO ≤ nΓ)
      hTube.curve.smooth hTube.fst.smooth hTube.snd.smooth hVel
  let op (σ : ℝ) := TubeOperator.coefficients ε c (TubeOperator.sample c Tset (γE σ) (eE₁ σ) (eE₂ σ))
  have hOps (σ : ℝ) (hσ : σ ∈ Icc 0 A) :
      IsSmallOperator nO (CO*G) ε Tset R (op σ) ∧
        IsCurveOperator ε c R T V (γE σ) (eE₁ σ) (eE₂ σ) (op σ) := by
    obtain ⟨_,hSmall,hOp,_,_⟩ := hOperator ho.uniqueDiffOn hT hε hεHalf
      (hεR.trans hdO') hS.logs.2.1 (Or.inr rfl) (hEnds σ hσ) (hVels σ hσ)
    exact ⟨hSmall,hOp⟩
  let atEnd (σ : ℝ) := TubeComparison.endpoint (P := P) σ
  let κE (σ : ℝ) (v : (ℝ × (ℝ × P))) (y : ℝ²) := κ (atEnd σ v) y + μ₁ (atEnd σ v) y
  let ΞE (σ : ℝ) (v : (ℝ × (ℝ × P))) (y : ℝ²) := Ξ (atEnd σ v) y + Θ v y
  have hCompareOut := hCompare (a := c) (G := V₀) (μ := μ₁) (Θ := Θ) hT hA hA₁ hεHalf (hS.logs.2.1.trans hb₀) hRR₁ hδC (Or.inr rfl) hs₀ hv ho.uniqueDiffOn
    (εSmall ((mul_le_mul_of_nonneg_right (le_max_right 0 CC) (by positivity)).trans hTotal.2.2.1))
    (IsTubeFamily.of_le hTube (by omega)) (fun f hf ↦ boundedFamily_order (hVel f hf) (by omega))
    hΦ (hΦB nC (by omega)) (hOps 0 hσ₀).2 (hOps A hσ₁).2 hOuter₁.1
    (hOuter₁.2.1.mono (le_max_left _ _) hBμ)
    (fun j ↦ (hOuter₁.2.2.1 j).mono (le_max_left _ _) hDμn)
    (hOuter₁.2.2.2.1.mono (le_max_left _ _) hDμ)
    (fun u hu ↦ (hOuter₁.2.2.2.2 u hu).mono (le_max_left _ _) hDμ)
    (TubeComparison.field_mono hΘ₀ (le_max_left _ _) le_rfl)
  have hErrC : IsFieldSymbol w nR (V₂*ε^2*A) (-1) 0 (uSet Tset) R
        (fun v y ↦ stageResidual w (op A) Tset (κE A) (ΞE A) v y -
          stageResidual w (op 0) Tset (κE 0) (ΞE 0) v y -
          Complex.I*ε*fderiv ℝ (vortex w) y (f v.1 (TubeComparison.endpointParam A v.2) -
            f v.1 (TubeComparison.endpointParam 0 v.2))) := by
    exact field_mono hCompareOut.2.2 le_rfl
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right 0 CC) (by positivity)) (sq_nonneg _)) hA.le)
  let Xold := WaveResidual.pulled ε (γE 0) (eE₁ 0) (eE₂ 0) (fun x _ ↦ x)
  have hGeom₀ : ∀ τ ∈ Tset, lamₛ (TubeComparison.endpointParam 0 τ) = X.lam τ ∧
      ∀ s, (γ s (TubeComparison.endpointParam 0 τ),e₁ s (TubeComparison.endpointParam 0 τ),e₂ s (TubeComparison.endpointParam 0 τ)) = familyGeometry L b S X s τ :=
    fun τ hτ ↦ ⟨(hEnd τ hτ).1.1,fun s ↦ ((hEnd τ hτ).2 s).1⟩
  have hGeom₁ : ∀ τ ∈ Tset, lamₛ (TubeComparison.endpointParam A τ) = Y.lam τ ∧
      ∀ s, (γ s (TubeComparison.endpointParam A τ),e₁ s (TubeComparison.endpointParam A τ),e₂ s (TubeComparison.endpointParam A τ)) = familyGeometry L b S Y s τ :=
    fun τ hτ ↦ ⟨(hEnd τ hτ).1.2,fun s ↦ ((hEnd τ hτ).2 s).2⟩
  have hPoint₀ {v : (ℝ × (ℝ × P))} (hv : v ∈ uSet Tset) (y : ℝ²) : Xold v y =
      stagePoint L b (S.member v.2.2) (X.member v.2.2) (v.1,v.2.1) y :=
    family_endpoint_point (σ := 0) (fun t ht ↦ (hGeom₀ t ht).2) hv y
  rcases hStage.tube with ⟨Φold,βold,hPhaseOld,hFieldOld,hCoreOld,A',hA'₀,hA'₁,hAA,hH₂old⟩
  have hOld := phase_congr (family_endpoint_geometry hGeom₀) hPhaseOld.1 (hPhaseOld.2 0 (Nat.zero_le _))
  obtain ⟨j,hj⟩ := family_old_phase_shift hL hm₀ hρ₀.1 hA ((convex_Icc 0 T).prod hv)
    (show Tset.Nonempty from ⟨(0,p₀),⟨le_rfl,hT.le⟩,hp₀⟩) hTset hKu
    (IsTubeFamily.of_le hTube (by dsimp [nΓ]; omega : 7 ≤ nΓ)) hΦ (hΦB 0 (Nat.zero_le _))
    hOld.1 hOld.2
  let κold (v : (ℝ × (ℝ × P))) (y : ℝ²) := κ (atEnd 0 v) y + μ₀ (atEnd 0 v) y
  obtain ⟨hκexp,hField₀⟩ := family_old_profile hw hε (hεR.trans hdρ) hFieldOld hGeom₀ hj
  have hsFull : IsStageScale V₀ ε R K := ⟨hK,hKu,hs₀.scales⟩
  have hBg₀ := (hInner (G := V₀) hεHalf (hS.logs.2.1.trans hb₀) hRR₁ hδI hsFull
    (IsTubeFamily.of_le hTube hnΦ) hΦ (hΦB (nW+5) hnΦ)).1
  let forgetA := (TubeComparison.forget (P := P)).toContinuousAffineMap
  have hForget : MapsTo forgetA (uSet K) (uSet Tset) := fun _ hz ↦ ⟨hz.1,hz.2.1,hz.2.2.1⟩
  have hΘfull : IsFieldSymbol w nW (ε^2*V₀) 0 0 (uSet K) R (fun v y ↦ Θ (forgetA v) y) :=
    pull_field forgetA (show ‖forgetA.contLinear‖ ≤ 1 from TubeComparison.forget_norm)
      hForget (uniqueDiffOn_univ.prod hKu) (uniqueDiffOn_univ.prod hTset)
      (field_mono hΘ₀ (le_max_right _ _) le_rfl)
  have hBμ₀ : Cμ*(Dμ*β₀) ≤ ε^2*V₀ :=
    (mul_le_mul_of_nonneg_left (by nlinarith only [mul_le_mul_of_nonneg_left hβ₀ε (by positivity : 0 ≤ Dμ),
      (show 0 ≤ Dμ*ε^2*G by positivity)]) (by linarith)).trans hBμ
  have hDμ₀n : Cμ*ε*(η+Dμ*β₀) ≤ ε^2*V₀ := by
    convert mul_le_mul_of_nonneg_left hDμ₀aux hε.le using 1 <;> ring
  have hBgOldAll := dressed_background hsFull hBg₀ hOuter₀.1
    (hOuter₀.2.1.mono (le_max_right _ _) hBμ₀)
    (fun j ↦ (hOuter₀.2.2.1 j).mono (le_max_right _ _) hDμ₀n)
    (hOuter₀.2.2.2.1.mono (le_max_right _ _) hDμ₀aux)
    (fun u hu ↦ (hOuter₀.2.2.2.2 u hu).mono (le_max_right _ _) hDμ₀aux) hΘfull
  have hBgOld : IsSmallBackground w nW V₁ ε Tset R κold (ΞE 0) := by
    have H := endpoint_background hT hA ho.uniqueDiffOn hσ₀ hBgOldAll
    refine small_background_mono le_rfl ?_ hε.le H
    change CI*V₀^pI + V₀^2 ≤ max 0 CI*V₀^pI + V₀^2 + V₀
    exact (add_le_add (mul_le_mul_of_nonneg_right (le_max_right 0 CI) (pow_nonneg hU₀ pI)) le_rfl).trans
      (le_add_of_nonneg_right hU₀)
  have hH₂U : IsSymbol nW (ε^4*A'*V₁) 2 (uSet Tset) (ball 0 R)
      (fun v y ↦ (cutResidual ε (c*T) (X.χ v.2.2) (X.U v.2.2) (Xold v y) (c*v.2.1)).im) := by
    have H := hH₂old.mono (by omega : nW ≤ n)
      (mul_le_mul_of_nonneg_left (hb₀.trans hb₁) (by positivity))
    exact symbol_congr H (fun z hz ↦ congrArg
      (fun x ↦ (cutResidual ε (c*T) (X.χ z.1.2.2) (X.U z.1.2.2) x (c*z.1.2.1)).im)
      (hPoint₀ hz.1 z.2).symm)
  have hCutU (v : (ℝ × (ℝ × P))) (h : v ∈ uSet Tset) (y : ℝ²) (hy : y ∈ ball 0 R) :
      X.χ v.2.2 (Xold v y) (c*v.2.1) = matchingCutoff 8 y := by
    rw [hPoint₀ h y]
    obtain ⟨_,_,_,_,H,_⟩ := (hStage.member _ h.2.2).tube
    exact H (v.1,v.2.1) ⟨mem_univ _,h.2.1⟩ y hy
  have hWide : A ≤ DW*A := le_mul_of_one_le_left hA.le hDW
  have hWide₁ : DW*A ≤ 1 :=
    (mul_le_mul_of_nonneg_left (hA'.trans (hPow.trans hεQ)) (by positivity)).trans
      (enterSmall (le_trans (by unfold All; linarith [le_max_left 0 CX]) hAllB))
  have hCoreU : IsFieldSymbol w nR (ε^2*(DW*A)*V₁) (-1) 0 (uSet Tset) R
      (fun v y ↦ matchingCutoff 8 y * gpResidual ε (c*T) (X.U v.2.2) (Xold v y) (c*v.2.1) /
        Complex.exp (κold v y+logPart w (ΞE 0 v) y)) := by
    have H := field_mono (n := nR) hCoreOld (by dsimp [n]; omega)
      (mul_le_mul (mul_le_mul_of_nonneg_left hWide (sq_nonneg _)) (hb₀.trans hb₁) hG₀ (by positivity))
    refine field_congr H hR (fun v h y hy ↦ ?_)
    change _ * (_ / _) = _ * _ / _
    rw [show Complex.exp (κold v y+logPart w (ΞE 0 v) y) = _ from hκexp v h y hy,
      hPoint₀ h y,mul_div_assoc]; rfl
  have hWaveOrder : nW+3 ≤ n := by dsimp [n,nΓ]; omega
  have hAJ := family_wave_jet (n := nW+3) hT ho hA.le haSm
    (fun j hj p hp v hv ↦ slab_mono (hOuterWave j (hj.trans hWaveOrder) p hp v hv).value hWaveOrder)
  have hUS (p : P) (hp : p ∈ V) := (hStage.member p hp).field.1.1
  have hχS (p : P) (hp : p ∈ V) := (hStage.member p hp).field.1.2
  have hχ₀ (p : P) (hp : p ∈ V) := (hStage.member p hp).field.2
  have hWaveSlice (p : P) (hp : p ∈ V) :=
    wave_value_mono (wave_order (family_wave_zero hOuterWave p hp) hWaveOrder) hWide
  have hVel₀ (F) (hF : F ∈ ({γE 0,eE₁ 0,eE₂ 0} : Set (ℝ → ℝ × P → ℝ³))) :=
    boundedFamily_order (hVels 0 hσ₀ F hF) (le_max_left nW nR)
  have hWaveErr := hWave (G := V₁) rfl hT hεHalf (hεR.trans hdW') (hS.logs.2.1.trans (hb₀.trans hb₁)) hs₁
    (εSmall ((mul_le_mul_of_nonneg_right (le_max_right 0 CW) (by positivity)).trans hwBig))
    (by positivity : 0 ≤ DW*A) hWide₁ hA'₀ hA'₁ (hAA.trans hWide) (IsTubeFamily.of_le (hEnds 0 hσ₀) (by dsimp [nO]; omega))
    hVel₀ hBgOld hUS hχS hχ₀ hWaveSlice hAJ.smooth
    (fun j hj v hv y _ ↦ hAJ.bound j hj _ ⟨mem_univ _,hv.2⟩) hField₀ hCutU hH₂U hCoreU
  let fRad (v : (ℝ × (ℝ × P))) := slabRate T (X.a v.2.2) (γE 0 v.1 v.2) v.2.1
  have hκWave (v : (ℝ × (ℝ × P))) (_hv : v ∈ uSet Tset) (y : ℝ²) (_hy : y ∈ ball 0 R) :
      κE 0 v y = κold v y + (Complex.I*X.a v.2.2 (Xold v y) v.2.1-X.b v.2.2 (Xold v y) v.2.1) := by
    have he : TubeComparison.endpointParam 0 v.2 = (v.2.1,v.2.2,0) := rfl
    simp only [κE,κold,μ₀,μ₁,F₀,F₁,WaveResidual.pulled,atEnd,Xold,γE,eE₁,eE₂,TubeComparison.endpoint_apply,he,Pi.add_apply]
    push_cast
    ring
  have hWaveNorm := family_wave_operator (κ := κE 0) (Ξ := ΞE 0) (ε := ε) hw hL hm₀ hc hT hε hR ho.uniqueDiffOn (hEnds 0 hσ₀) (hεR.trans hdF')
    hUS (fun _ hp ↦ haSm.slice hp) (fun _ hp ↦ hbSm.slice hp) (hOps 0 hσ₀).2
    hCompareOut.1 hField₀ hκWave (field_mono (C := DW*(max 0 CW*V₁^pW+V₁)*ε^2*A) hWaveErr le_rfl (by
      calc
        _ ≤ (max 0 CW*V₁^pW+V₁)*ε^2*(DW*A) := by gcongr; exact le_max_right _ _
        _ = _ := by ring))
  let e (v : (ℝ × (ℝ × P))) :=
    f v.1 (TubeComparison.endpointParam A v.2) - f v.1 (TubeComparison.endpointParam 0 v.2) +
      (2:ℝ) • normalComponents (eE₁ 0 · v.2) (eE₂ 0 · v.2) v.1
        (gradient (fun x ↦ X.a v.2.2 x v.2.1) (γE 0 v.1 v.2))
  have hJetE : JetBound nR (uSet Tset) e (max 0 CX*G^pX*ε*A) := by
    exact ModulationTime.jet_of_family (by positivity)
      (CurveStep.finite_family_mono hDef (by dsimp [nΓ,nO]; omega)
        (fun _ _ ↦ mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right 0 CX) (by positivity)) hε.le) hA.le))
  have hErrD := hDefect (ε := ε) hTset hR hε.le hJetE
  have hCEq : CD * ε * (max 0 CX*G^pX*ε*A) = (CD*(max 0 CX*G^pX))*ε^2*A := by ring
  rw [hCEq] at hErrD
  have hSumErr := field_add (uniqueDiffOn_univ.prod hTset)
    (field_add (uniqueDiffOn_univ.prod hTset) hErrC hWaveNorm) hErrD
  have hErr : IsFieldSymbol w nR (ε^2*A*V₃) (-1) 0 (uSet Tset) R
      (fun v y ↦ stageResidual w (op A) Tset (κE A) (ΞE A) v y - familyWaveRadial ε w fRad v y) := by
    have hCsum : V₂ + DW*(max 0 CW*V₁^pW+V₁) + CD*(max 0 CX*G^pX) ≤ V₃ := by
      unfold V₃ U₃ V₂ V₁
      linarith [show 0 ≤ max 0 CO * G by positivity,mul_nonneg hCA hG₀]
    have hB : V₂*ε^2*A + DW*(max 0 CW*V₁^pW+V₁)*ε^2*A + CD*(max 0 CX*G^pX)*ε^2*A ≤ ε^2*A*V₃ := by
      calc
        _ = (V₂ + DW*(max 0 CW*V₁^pW+V₁) + CD*(max 0 CX*G^pX))*ε^2*A := by ring
        _ ≤ V₃*ε^2*A := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCsum (sq_nonneg _)) hA.le
        _ = _ := by ring
    refine field_congr (field_mono hSumErr le_rfl hB) hR (fun v _ y _ ↦ ?_)
    dsimp only [Pi.add_apply,e,familyWaveNormal,fRad,T]
    rw [map_add,map_sub,map_smul]
    simp only [Complex.real_smul,Complex.ofReal_ofNat,vortex_eq]
    ring
  have hBgNew : IsSmallBackground w nR V₂ ε Tset R (κE A) (ΞE A) :=
    small_background_mono le_rfl (mul_le_mul_of_nonneg_right (le_max_right 0 CC) (by positivity)) hε.le hCompareOut.2.1
  have hBgB := small_background_mono (le_max_left nB m) (show V₂ ≤ V₃ by
    unfold V₂ V₃ U₃
    linarith [show 0 ≤ CD*(max 0 CX*G^pX) by positivity,show 0 ≤ max 0 CO*G by positivity,mul_nonneg hCA hG₀])
    hε.le hBgNew
  have hAxis' : IsSymbol nR (CA*A) 0 (uSet Tset) univ (fun v _ ↦ fRad v) :=
    hAxis ho hT (boundedFamily_order (hEnds 0 hσ₀).curve (by dsimp [nO]; omega))
      (haSm.slabRate ho.uniqueDiffOn hT) hA.le
      (slab_family_rate_bound ho hT haSm (fun j hj p hp v hv ↦
        slab_mono (hOuterWave j (by dsimp [n]; omega) p hp v hv).rate.1 (by dsimp [n]; omega)))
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
  let Z := insertFamilyBatch V S Y ψ
  let Φ₁ (s : ℝ) (t : ℝ × P) (y : ℝ²) := Φ s (TubeComparison.endpointParam A t) y
  let β₁ (s : ℝ) (t : ℝ × P) := βₐ s (TubeComparison.endpointParam A t)
  have hPhaseNew := family_endpoint_phase hσ₁ hKu hTset hΦ
    (fun k (hk : k ≤ m) ↦ hΦB k (hk.trans (by dsimp [nΓ]; omega))) hGeom₁
  have hPeriodic : IsStagePeriodic (op A) Tset R L (κE A) (ΞE A) :=
    family_endpoint_periodic hw (R₁ := S.δ/ε) (F := F₁) (Θ := Θ) hε (hεR.trans hdρ) hσ₁ hTube hΦ
      (fun s v hv y ↦ (hStage.base v.2 hv.2).correction.2.1 s v.1 y)
  have hSplitCut : IsSplitSymbol w m (V₄*ε*A) ε (uSet Tset) R (cutProfile R ψ) := by
    obtain ⟨F,H,he,hF,hH⟩ := hψCut
    have Hrate : CB*V₃^pB*ε*A ≤ V₄*ε*A :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right 0 CB) (by positivity)) hε.le) hA.le
    exact ⟨F,H,he,field_mono hF le_rfl Hrate,
      field_mono hH le_rfl (mul_le_mul_of_nonneg_left Hrate hε.le)⟩
  have hΔSum := hSum hs₃ (show 0 ≤ V₄*ε*A by positivity) hSplitCut
  have hΔBound : IsFieldSymbol w m (V₅*ε*A) 0 (-1) (uSet Tset) R (cutProfile R ψ) := by
    refine field_mono hΔSum le_rfl ?_
    unfold V₅ U₅
    have H : Csum*V₃ ≤ 1+max 0 Csum*V₃ := by linarith [mul_le_mul_of_nonneg_right (le_max_right 0 Csum) hU₃]
    calc
      _ = (Csum*V₃)*(V₄*ε*A) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right H (by positivity)).trans_eq (by ring)
  have heκ (v : (ℝ × (ℝ × P))) (h : v ∈ uSet Tset) (y : ℝ²) :
      stageExponent w L b (S.member v.2.2) (Y.member v.2.2) (fun s t ↦ Φ₁ s (t,v.2.2))
        (fun s t ↦ β₁ s (t,v.2.2)) (v.1,v.2.1) y = κE A v y := by
    have H := family_endpoint_exponent (w := w) (σ := A) (Φ := Φ) (β := βₐ)
      (fun t ht ↦ (hGeom₁ t ht).2) v h y
    simpa only [κE,κ,μ₁,F₁,atEnd,hα,hβ,Pi.add_apply,Φ₁,β₁] using H
  have heΞ (v : (ℝ × (ℝ × P))) (h : v ∈ uSet Tset) (y : ℝ²) :
      stageCorrection hw L b (S.member v.2.2) (Y.member v.2.2) (v.1,v.2.1) y = ΞE A v y := by
    rw [family_endpoint_correction hw (σ := A) hGeom₁ v h y]
    change Ξ (atEnd A v) y + Y.Θ v y = Ξ (atEnd A v) y + X.Θ v y
    rw [hΘ]
  have hUpper : CX*G^pX + V₅ ≤ U := by
    apply le_trans _ hAllB
    unfold All V₅
    linarith [mul_le_mul_of_nonneg_right (le_max_right 0 CX) (pow_nonneg hG₀ pX),le_max_left 0 CX]
  have hUpperBg : V₂+V₅ ≤ U := by
    apply le_trans _ hAllB
    unfold V₂ V₅ All
    linarith [le_max_left 0 CX]
  have HE := finish_family_stage hw ho.uniqueDiffOn hm₀ hT hc hε hR (hεR.trans hdF') hA.le hA₁ (hA'.trans hPow)
    hU₅ hUpper hUpperBg hTotal.2.2.2.2.1
    (CurveStep.family_base_mono hY (by dsimp [nΓ]; omega : m ≤ nΓ)) hPhaseNew (hEnds A hσ₁) (hOps A hσ₁).2
    (small_background_mono (le_max_right nB m) le_rfl hε.le hBgNew)
    heκ heΞ (fun _ hv y ↦ family_endpoint_point (σ := A) (fun t ht ↦ (hGeom₁ t ht).2) hv y) hψ₀ (hψP L hPeriodic) hSplitCut hΔBound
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
  · exact finite_family_mono hz (by dsimp [nΓ]; omega) (fun _ _ ↦ mul_le_mul_of_nonneg_right hCX hA.le)
  · exact finite_family_mono hz' (by dsimp [nΓ]; omega) (fun _ _ ↦ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCX hc.le) hA.le)
  · simpa only [hΘ] using hSplitZ
end GPFilament
