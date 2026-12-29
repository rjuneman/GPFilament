/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageResidualFamilyGlue
public import GPFilament.Approximation.StageResidualFamilyTurn
public import GPFilament.Approximation.StageResidualFamilySlices
public import GPFilament.Approximation.StageResidualFamilyCut
import GPFilament.Approximation.TubeStepSize
import GPFilament.Approximation.CycleWaveBounds

/-! # The stage family residual and field in the physical norms -/

@[expose] public noncomputable section

open Set Metric Function MeasureTheory GLSolvability
open scoped ContDiff

namespace GPFilament

open StageResidualFamily PhaseKernel
open ModulationTime (jet_of_family)

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 6000000 in
set_option maxSynthPendingDepth 14 in
/-- A11 (Theorem 3 with the variations of the initial curve): the residual and the field of a family of stages in the physical norms. The derivatives of the residual in the parameter and in the time up to the order
`n` are square integrable with their derivatives in the point and have the bounds of `stage_residual`. The derivatives of the field in the parameter and in the point are bounded at every time. A derivative in the
parameter costs no power of `ε`, a derivative in the point or the time costs `ε⁻¹`. -/
theorem stage_residual_family {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀) {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T₀ R 𝔞 δ 𝔠 b) (hc₀ : ∀ r ≥ 1, |coreConstant w r| ≤ c₀) :
    ∃ r₁ > 0, ∀ r₀ ∈ Ioc 0 r₁, ∀ N : ℕ → ℝ, ∀ ρ₀ > 0, ∀ C₀ : ℕ → ℝ, ∃ d > 0, ∀ ϱ ∈ Ioc 0 d, ∀ n : ℕ, ∃ (m k : ℕ) (C : ℝ), ∀ {V : Set P} {S : SettingFamily P} {G A : ℝ} {X : StageFamily P}, IsOpen V → Convex ℝ V → V.Nonempty →
      S.ϱ = ϱ → S.δ ≤ d → 0 < A → A ≤ S.ε ^ (5 / 4 : ℝ) → IsSettingFamily V L T₀ r₀ ρ₁ N b m G S → HasSlowVariation V T₀ m (S.ε * G) S.u → C * G ^ k * S.ε ^ (1 / 4 : ℝ) ≤ 1 → IsStageFamily hw V L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m G A X →
        ∀ i ≤ n, ∀ p ∈ V, ∀ v : Fin i → P, (∀ l, ‖v l‖ ≤ 1) → ∀ t ∈ Icc 0 T₀,
          (∀ j ≤ n, let F : ℝ³ → ℂ := fun x ↦ iteratedFDerivWithin ℝ i (fun q ↦ iteratedDerivWithin j (gpResidual S.ε T₀ (X.U q) x) (Icc 0 T₀) t) V p v
            ContDiff ℝ ∞ F ∧ (∀ l ≤ n, Integrable fun x ↦ ‖iteratedFDeriv ℝ l F x‖ ^ 2) ∧ hNorm n F ≤ C * G ^ k * A / S.ε ^ (n + j + 2)) ∧
          ∀ l ≤ n, ∀ x, ‖iteratedFDeriv ℝ l (fun x ↦ iteratedFDerivWithin ℝ i (fun q ↦ X.U q x t) V p v) x‖ ≤ C * G ^ k / S.ε ^ l := by
  classical
  have hL : 0 < L := Fact.out
  obtain ⟨r,hr,m₀,hm₀,hChart⟩ := stage_turned_chart_rates (P := P) hT₀ h𝔾 hb hc₀
  obtain ⟨r',hr',hScalar⟩ := scalar_stage_data hw hT₀ h𝔾 hb hc₀
  refine ⟨min r r',lt_min hr hr',?_⟩
  intro r₀ hr₀ N ρ₀ hρ C₀
  obtain ⟨M,hM,hChart⟩ := hChart N
  obtain ⟨d₀,hd₀,M₀,hM₀,B₀,hB₀,k₀,hScalar⟩ := hScalar N ρ₀ hρ C₀
  obtain ⟨d₁,hd₁,hNear⟩ := near_family_jet (Q := ℝ × P) (F := ℂ) hL hm₀ M
  let d := min d₀ (min d₁ (min (1/2) ρ₀))
  have hd : 0 < d := lt_min hd₀ (lt_min hd₁ (lt_min (by norm_num) hρ))
  have hd₁' : d ≤ d₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hdHalf : d ≤ 1/2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hdρ : d ≤ ρ₀ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨d,hd,?_⟩
  intro ϱ hϱ n
  -- The residual uses n parameter slots, 2n slab slots and one additional spatial derivative in the drift.
  let q := 3*n+2
  let j₀ := max 7 (q+5)
  let m := j₀+10
  let M' := CurveStep.orderBound M (q+1)
  have hM' : 0 ≤ M' := CurveStep.orderBound_nonneg _ _
  obtain ⟨J,hJ,E,hE,hGlue⟩ := glue_family_jets (P := P) hL hm₀ hϱ.1 hM' M q (hNear q)
  obtain ⟨CB,hCB,pB,hBg⟩ := stage_family_background (P := P) (L := L) hw hm₀ M C₀ ρ₀ q
  obtain ⟨CP,hCP,hProfile⟩ := small_background_family_profile (Q := ℝ × P) hw q
  obtain ⟨CR,hCR,hCore⟩ := family_residual_symbol_jet (Q := ℝ × P) hw q
  obtain ⟨CC,hCC,hCoresq⟩ := core_family_square (P := P) (R := M₀+1)
  have hwMin : 0 < w 2*Real.exp (-2) := mul_pos (hw.pos (by norm_num)) (Real.exp_pos _)
  obtain ⟨CW,hCW,hWave⟩ := cut_family_square (P := P) (Bmax := 2*Real.exp 2)
    (sq_pos_of_pos hwMin) (2*n) n
  -- One polynomial controls the smallness conditions and both physical estimates.
  let Cmul := ‖(ContinuousLinearMap.mul ℝ ℂ)‖*(2:ℝ)^q
  let Cprod := (4:ℝ)^n*(‖(ContinuousLinearMap.mul ℝ ℂ)‖*(2:ℝ)^(2*n))
  let Cw := 2*(‖Complex.ofRealCLM‖+‖(Complex.I • Complex.ofRealCLM)‖)
  let A₁ (g : ℝ) := CP*(CB*g^pB)^q
  let D (g : ℝ) := 1+J*A₁ g*g^q+E
  let K (g : ℝ) := CC*(J*(Cmul*A₁ g*(CR*g^2))*g^q)
  let W (g : ℝ) := CW*(D g)^(n+2*n+2)*g
  let H (g : ℝ) := 2*(K g+Cprod*D g*(Cw*W g))
  let Bβ : ℝ := (2:ℝ)^(q+2)
  let Cfix : ℝ := 20+32*M₀+Bβ
  let All (g : ℝ) := Cfix + (B₀*g^k₀+CP*(CB*g^pB)) + D g + (n+1)*(2:ℝ)^(2*n)*H g
  let cst : ∀ {a : ℝ}, 0 ≤ a → TubeStep.PolynomialBound (fun _ ↦ a) :=
    @TubeStep.PolynomialBound.const
  let pol := TubeStep.PolynomialBound.id
  have hA₁ : TubeStep.PolynomialBound A₁ := (cst (zero_le_one.trans hCP)).mul
    (((cst (zero_le_one.trans hCB)).mul (pol.pow pB)).pow q)
  have hD : TubeStep.PolynomialBound D := ((cst zero_le_one).add
    (((cst hJ).mul hA₁).mul (pol.pow q))).add (cst hE)
  have hK : TubeStep.PolynomialBound K := (cst hCC).mul
    (((cst hJ).mul (((cst (by dsimp [Cmul]; positivity)).mul hA₁).mul
      ((cst hCR).mul (pol.pow 2)))).mul (pol.pow q))
  have hW : TubeStep.PolynomialBound W := ((cst hCW).mul (hD.pow _)).mul pol
  have hH : TubeStep.PolynomialBound H :=
    (cst (by norm_num)).mul (hK.add (((cst (by dsimp [Cprod]; positivity)).mul hD).mul
      ((cst (by dsimp [Cw]; positivity)).mul hW)))
  have hFix : 0 ≤ Cfix := by dsimp [Cfix,Bβ]; positivity
  have hSmall : TubeStep.PolynomialBound (fun g ↦ B₀*g^k₀+CP*(CB*g^pB)) :=
    ((cst (zero_le_one.trans hB₀)).mul (pol.pow k₀)).add
      ((cst (zero_le_one.trans hCP)).mul ((cst (zero_le_one.trans hCB)).mul (pol.pow pB)))
  have hAll : TubeStep.PolynomialBound All :=
    (((cst hFix).add hSmall).add hD).add ((cst (by positivity)).mul hH)
  have hAllPos {g : ℝ} (hg : 1 ≤ g) : 0 ≤ All g := TubeStep.PolynomialBound.nonneg hAll hg
  obtain ⟨C,p,hC,hAll⟩ := hAll
  let k := max p 1
  refine ⟨m,k,C,?_⟩
  intro V S G A X ho hv hne hϱS hδ hA hA' hS hSlow hGate hX
  obtain ⟨p₀,hp₀⟩ := hne
  have hs := hS.member p₀ hp₀
  have hG := hs.logs.1
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  have hεG : S.ε*G ≤ 1 := hs.logs.2.2.2.2.2.2
  have hAllow : All G ≤ C*G^k := (hAll G hG).2.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hG (le_max_left _ _)) hC)
  have hAll₁ := (hAll 1 le_rfl).2
  rw [one_pow,mul_one] at hAll₁
  have hD₁ : ∀ g ≥ 1, 1 ≤ D g := by
    intro g hg
    dsimp [D]
    have H₀ := mul_nonneg (mul_nonneg hJ (TubeStep.PolynomialBound.nonneg hA₁ hg))
      (pow_nonneg (zero_le_one.trans hg) q)
    linarith
  have hExtra₁ := TubeStep.PolynomialBound.nonneg hSmall (x := 1) le_rfl
  have hExtra₂ := TubeStep.PolynomialBound.nonneg hH (x := 1) le_rfl
  have hExtra₃ := TubeStep.PolynomialBound.nonneg hH hG
  have hβ₀ : 0 ≤ Bβ := by dsimp [Bβ]; positivity
  have hNorm₁ : 0 ≤ (n+1)*(2:ℝ)^(2*n)*H 1 := by positivity
  have hCG20 : 20 ≤ C := by
    dsimp only [All,Cfix] at hAll₁
    linarith only [hAll₁,hM₀,hβ₀,hExtra₁,hNorm₁,hD₁ 1 le_rfl]
  have hCG32 : 32*M₀ ≤ C := by
    dsimp only [All,Cfix] at hAll₁
    linarith only [hAll₁,hβ₀,hExtra₁,hNorm₁,hD₁ 1 le_rfl]
  obtain ⟨hScale,heR,hClose,hεc⟩ := StageResidual.stage_scales hs (hδ.trans hdHalf)
    (le_max_right _ _) hCG20 hM₀ hCG32 hGate
  obtain ⟨hc,_,he,he₁,_,_,_,_,_,he54⟩ := CurveStep.curve_scales hs
  change 0 < S.c at hc
  change 0 < S.ε at he
  change S.ε < 1 at he₁
  change S.ε*S.R = 5*S.ϱ/4 at heR
  have hT : 0 < S.T := hs.scale.2.2.1
  have hcT : S.c*S.T = T₀ := hs.scale.2.2.2.1
  have hϱ₀ : 0 < S.ϱ := hs.scale.2.2.2.2.1
  have hδ₀ : 5*S.ϱ/4 ≤ S.δ := hs.scale.2.2.2.2.2
  have hδρ : S.δ ≤ min 1 ρ₀ := le_min (hδ.trans (hdHalf.trans (by norm_num))) (hδ.trans hdρ)
  have hRad : ϱ < S.ε*S.R := by rw [heR,hϱS]; linarith [hϱ.1]
  have hR₂₀ : 20 ≤ S.R := hScale.scales.2.2.2.1
  have hSR : 0 < S.R := (by norm_num : (0:ℝ) < 20).trans_le hR₂₀
  have hR₅ : 5 ≤ S.R := (by norm_num : (5:ℝ) ≤ 20).trans hR₂₀
  have heRd : S.ε*S.R ≤ d₁ := (heR.symm ▸ hδ₀).trans (hδ.trans hd₁')
  have heu : S.ε ≤ S.ε^(1/4:ℝ) := by
    nth_rw 1 [← Real.rpow_one S.ε]
    exact Real.rpow_le_rpow_of_exponent_ge he he₁.le (by norm_num)
  have hSmallG : S.ε*All G ≤ 1 :=
    (mul_le_mul heu hAllow (hAllPos hG) (by positivity)).trans
        (by rwa [mul_comm])
  have hB₀₀ : 0 ≤ B₀ := zero_le_one.trans hB₀
  have hCP₀ : 0 ≤ CP := zero_le_one.trans hCP
  have hCB₀ : 0 ≤ CB := zero_le_one.trans hCB
  have hg₀ : 0 ≤ B₀*G^k₀ := by positivity
  have hg₁ : 0 ≤ CP*(CB*G^pB) := by positivity
  have hParts : B₀*G^k₀ ≤ All G ∧ CP*(CB*G^pB) ≤ All G ∧ Bβ ≤ All G ∧ D G ≤ All G ∧
      (n+1)*(2:ℝ)^(2*n)*H G ≤ All G := by
    have H₀ : 0 ≤ (n+1)*(2:ℝ)^(2*n)*H G := by positivity
    dsimp only [All,Cfix]
    constructor
    · linarith [hD₁ G hG]
    constructor
    · linarith [hD₁ G hG]
    constructor
    · linarith [hD₁ G hG]
    constructor
    · linarith
    · linarith [hD₁ G hG]
  have hGate₀ := (mul_le_mul_of_nonneg_left hParts.1 he.le).trans hSmallG
  have hGate₁ := (mul_le_mul_of_nonneg_left hParts.2.1 he.le).trans hSmallG
  have hGateβ := (mul_le_mul_of_nonneg_left hParts.2.2.1 he.le).trans hSmallG
  have hBG : 1 ≤ CB*G^pB := one_le_mul_of_one_le_of_one_le hCB (one_le_pow₀ hG)
  have hGateB := (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (zero_le_one.trans hBG) hCP) he.le).trans hGate₁
  let K₀ := Icc 0 S.T ×ˢ V
  have hKu : UniqueDiffOn ℝ K₀ := (uniqueDiffOn_Icc hT).prod ho.uniqueDiffOn
  have hScale' : IsStageScale G S.ε S.R K₀ := ⟨(convex_Icc 0 S.T).prod hv,hKu,hScale.scales⟩
  have hScalar' (p : P) (hp : p ∈ V) := hScalar
    (hr₀.2.trans (min_le_right _ _)) (hδ.trans (min_le_left _ _)) (by dsimp [m,j₀]; omega : 17 ≤ m)
    (hS.member p hp) (hX.member p hp) hScale hClose hGate₀
  let Γ (p : P) (s t : ℝ) :=
    (chartGeometry L b (S.member p).u (S.member p).gᵤ (S.member p).lamᵤ s t).1
  let F₀ := familyGeometry L b S X
  let γ (s : ℝ) (v : ℝ × P) := (F₀ s v).1
  let e₁ (s : ℝ) (v : ℝ × P) := (F₀ s v).2.1
  let e₂ (s : ℝ) (v : ℝ × P) := (F₀ s v).2.2
  have hGeo := hChart (n := j₀) ho hv ⟨p₀,hp₀⟩ (hr₀.2.trans (min_le_left _ _)) hρ
    (le_max_left _ _) le_rfl hS hSlow hX
  have hTube : IsTubeFamily L j₀ M m₀ K₀ X.lam γ e₁ e₂ := hGeo.1
  obtain ⟨Φ,βₐ,hPhase,hField,hRes,_⟩ := hX.tube
  obtain ⟨B,β₀,hB,_,hBA,_,hβ₀',_,hβ,hSm,hWave'⟩ := hX.wave
  have hβcut : OnJets V (q+2) X.β (HasSlabBound S.T (q+2) (S.ε^2*G)) :=
    fun i hi p hp v htt ↦ CycleWave.slab_mono (hβ i (by dsimp [m,j₀] at *; omega) p hp v htt)
      (by dsimp [m,j₀]; omega) hβ₀'
  have hPhase' : IsFamilyPhase V L ρ₀ b C₀ S (q+5) X Φ βₐ :=
    ⟨hPhase.1,fun j hj ↦ hPhase.2 j (by dsimp [m,j₀] at *; omega)⟩
  have hα := hX.outer.1.1
  have hβSm := hX.outer.1.2
  have hBg' := hBg ho hT (hs.scale.2.1.trans (by norm_num)) hs.logs.2.1 hϱ₀ hδ₀ hδρ hScale' hGateB
    (IsTubeFamily.of_le hTube (le_max_right _ _)) hPhase' hα hβSm
    (fun k hk hk' ↦ hX.outer.2 k hk (by dsimp [m,j₀] at *; omega)) hβcut
    (TubeComparison.field_mono hX.correction (by dsimp [m,j₀]; omega) le_rfl)
  obtain ⟨hExp,hProf⟩ := hProfile hKu he he₁.le hR₅ hBG hGate₁ hBg'
  have hRes' := hCore hKu hR₅ (show 0 ≤ S.ε^2*A*G by positivity)
    (TubeComparison.field_mono hRes (by dsimp [m,j₀]; omega) le_rfl)
  have hCG : S.ε*(1+S.R) ≤ G := hScale.scales.2.2.2.2.1
  have hAcore : CR*((S.ε^2*A*G)*(1+S.R)) ≤ CR*G^2*A := by
    have H₁ := mul_le_mul_of_nonneg_left hCG (show 0 ≤ CR*S.ε*A*G by positivity)
    have H₂ := mul_le_mul_of_nonneg_right he₁.le (show 0 ≤ CR*G^2*A by positivity)
    nlinarith only [H₁,H₂]
  have hD₀ : UniqueDiffOn ℝ (((univ : Set ℝ) ×ˢ K₀) ×ˢ ball (0:ℝ²) S.R) :=
    (uniqueDiffOn_univ.prod hKu).prod isOpen_ball.uniqueDiffOn
  have hTubeCore := hExp.bilinear (ContinuousLinearMap.mul ℝ ℂ) (hRes'.mono hAcore) hD₀
  let f (p : P) := gpResidual S.ε (S.c*S.T) (X.U p)
  let core (p : P) (x : ℝ³) (t : ℝ) : ℂ := (X.χ p x t : ℂ) * f p x t
  let u := compress S.ε S.c X.U
  let e := compress S.ε S.c core
  have hUs : Smooth V (S.c*S.T) X.U := hX.field.1.1
  have hFs := residual_smooth ho.uniqueDiffOn (mul_pos hc hT) hUs (ε := S.ε)
  have hEs : Smooth V (S.c*S.T) core :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hX.field.1.2).mul hFs
  have hUs' := smooth_compress (ε := S.ε) hc hUs
  have hEs' := smooth_compress (ε := S.ε) hc hEs
  have hPull (s : ℝ) (v : ℝ × P) (hvp : v ∈ K₀) (y : ℝ²) (hy : y ∈ ball 0 S.R) :
      let x := S.ε⁻¹ • tubePoint (γ · v) (e₁ · v) (e₂ · v) s (S.ε • y)
      u v.2 x v.1 = Complex.exp (StageResidualFamily.exponent w L b S X Φ βₐ (s,v) y) *
        innerFactor w (StageResidualFamily.correction hw L b S X (s,v)) y ∧
      e v.2 x v.1 = Complex.exp (StageResidualFamily.exponent w L b S X Φ βₐ (s,v) y +
        logPart w (StageResidualFamily.correction hw L b S X (s,v)) y) *
          ((matchingCutoff 8 y : ℂ) * fieldResidual hw L b (S.member v.2) (X.member v.2)
            (fun s τ ↦ Φ s (τ,v.2)) (fun s τ ↦ βₐ s (τ,v.2)) (X.U v.2) (s,v.1) y) := by
    have hpt : S.ε • (S.ε⁻¹ • tubePoint (γ · v) (e₁ · v) (e₂ · v) s (S.ε • y)) =
        stagePoint L b (S.member v.2) (X.member v.2) (s,v.1) y := by
      rw [smul_smul,mul_inv_cancel₀ he.ne',one_smul]
      rfl
    have hf' := hField v.2 hvp.2 (s,v.1) ⟨mem_univ _,hvp.1⟩ y hy
    obtain ⟨_,_,_,_,hCut,_⟩ := (hX.member v.2 hvp.2).tube
    have hCut' := hCut (s,v.1) ⟨mem_univ _,hvp.1⟩ y hy
    have hc' : (S.member v.2).c = S.c := rfl
    have hε' : (S.member v.2).ε = S.ε := rfl
    have hT' : (S.member v.2).T = S.T := rfl
    have hχ' : (X.member v.2).χ = X.χ v.2 := rfl
    have hU' : (X.member v.2).U = X.U v.2 := rfl
    have hCorrection : StageResidualFamily.correction hw L b S X (s,v) =
        stageCorrection hw L b (S.member v.2) (X.member v.2) (s,v.1) := by
      funext y
      rfl
    refine ⟨?_,?_⟩
    · simpa only [u,compress,hpt,StageResidualFamily.exponent,hCorrection,hc'] using hf'
    · simpa only [e,compress,core,f,hpt,StageResidualFamily.exponent,
        hCorrection,hc',hε',hT',hχ',hU'] using StageResidual.core_pullback hw (Φ := fun s τ ↦ Φ s (τ,v.2))
          (βₐ := fun s τ ↦ βₐ s (τ,v.2)) hCut'
  have hγ := jet_of_family hM' (CurveStep.finite_family_mono hTube.curve
    (by dsimp [j₀]; omega : q+1 ≤ j₀) (fun _ hi ↦ CurveStep.le_orderBound M hi))
  -- The slow and actual axes are close enough for strict separation from the actual axis to imply the cutoff condition.
  have hGap (p : P) (hp : p ∈ V) (x : ℝ³) (τ : ℝ) (hτ : τ ∈ Icc 0 S.T)
      (hFar : ∀ s, ϱ < ‖x-γ s (τ,p)‖) : ∀ s, 2/3*S.ϱ ≤ ‖x-Γ p s (S.c*τ)‖ := by
    intro s
    have H := norm_add_le (x-Γ p s (S.c*τ)) (Γ p s (S.c*τ)-γ s (τ,p))
    rw [sub_add_sub_cancel,norm_sub_rev (Γ p s (S.c*τ))] at H
    have hClose' : ‖γ s (τ,p)-Γ p s (S.c*τ)‖ ≤ S.ϱ/32 := (hScalar' p hp).1 s τ hτ
    exact le_of_lt (by linarith only [H,hFar s,hClose',hϱS,hϱ.1])
  let a₀ (z : ℝ³ × (ℝ × P)) : ℂ := Complex.I * X.α z.2.2 z.1 z.2.1 - X.β z.2.2 z.1 z.2.1
  have hβJ := CurveStep.ambient_phase_jet hT ho.uniqueDiffOn
    (TubeStep.joint_jet_of_onJets ho hT hβSm (q+2) (show 0 ≤ S.ε^2*G by positivity) hβcut)
  obtain ⟨ha,hRe,hDer⟩ := outer_ambient (n := q) hT ho.uniqueDiffOn hα
    (fun k hk hk' ↦ hX.outer.2 k hk (by dsimp [m,j₀] at *; omega)) hβJ
  have hRe' : Bβ*(S.ε^2*G) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hGateβ (show 0 ≤ S.ε*G by positivity)
    nlinarith only [h,hεG]
  have hα' : S.ε^(5/4:ℝ)*G ≤ 1 :=
    (mul_le_mul_of_nonneg_right he54 hG₀).trans hεG
  have hExt x (v : ℝ × P) (hv₀ : v ∈ K₀) (hFar : ∀ s, ϱ < ‖S.ε • x - γ s v‖) :
      u v.2 x v.1 = loopPhase L (γ · v) (S.ε • x) * Complex.exp (a₀ (S.ε • x,v)) ∧ e v.2 x v.1 = 0 := by
    have H := (hX.member v.2 hv₀.2).wave.1 (S.ε • x) v.1 hv₀.1 (hGap v.2 hv₀.2 _ _ hv₀.1 hFar)
    have hCut : X.χ v.2 (S.ε • x) (S.c*v.1) = 0 := H.1
    exact ⟨H.2,by simp [e,compress,core,hCut]⟩
  obtain ⟨hUjet,hEjet⟩ := hGlue (γ := γ) (e₁ := e₁) (e₂ := e₂) (f := u) (g := e) (a := a₀)
    ho.uniqueDiffOn hv hT he he₁.le hSR heRd hRad hG
    (IsTubeFamily.of_le hTube (by dsimp [j₀]; omega))
    (fun v hv₀ ↦ ⟨CurveStep.finite_family_mono (hGeo.2 v hv₀).1 (by dsimp [j₀]; omega) (fun _ _ ↦ le_rfl),
      CurveStep.finite_family_mono (hGeo.2 v hv₀).2.1 (by dsimp [j₀]; omega) (fun _ _ ↦ le_rfl),
      CurveStep.finite_family_mono (hGeo.2 v hv₀).2.2 (by dsimp [j₀]; omega) (fun _ _ ↦ le_rfl)⟩)
    hγ hProf hTubeCore hUs' hEs' hPull ha
    (fun z hz ↦ by simpa only [norm_iteratedFDerivWithin_zero,Real.norm_eq_abs,uncurry] using
      (hRe 0 (Nat.zero_le _) z hz).trans hRe')
    (fun k hk hk' z hz ↦ (hDer k hk (by omega) z hz).trans (by linarith)) hExt
  have hEjet' := hEjet.mono (show J*(‖ContinuousLinearMap.mul ℝ ℂ‖*(2:ℝ)^q*(CP*(CB*G^pB)^q)*(CR*G^2*A))*G^q ≤
      J*(Cmul*A₁ G*(CR*G^2))*G^q*A by dsimp [Cmul,A₁]; ring_nf; exact le_rfl)
  have hCoresq' := hCoresq ho he he₁.le hT (q := n) (n := 2*n) (F := e) (hEjet'.of_le_order (by dsimp [q]; omega : n+2*n ≤ q))
    (fun p hp x τ hτ hx ↦ by
      have hh : X.χ p (S.ε • x) (S.c*τ) = 0 := StageResidual.core_zero_of_far (hX.member p hp).wave.1 (hScalar' p hp).2.1 hτ
        (show M₀+2/3*S.ϱ ≤ ‖S.ε • x‖ by linarith [hδ₀,hδ.trans hdHalf])
      simp [e,compress,core,hh])
  let Cut (p : P) := cutResidual S.ε (S.c*S.T) (X.χ p) (X.U p)
  let H₂ (p : P) (x : ℝ³) (τ : ℝ) := (Cut p x (S.c*τ)).im
  let Source (p : P) (x : ℝ³) (τ : ℝ) := cutSource S.ε (S.c*S.T) (X.χ p) (X.U p) x (S.c*τ)
  have hWave'' : IsOuterWaveFamily V n S.ε S.T (2*n+1) A B (S.ε*A*G) Source H₂ X.a X.b :=
    fun i hi p hp v hv₀ ↦ StageResidual.outerWave_order
      (hWave' i (by dsimp [m,j₀,q] at *; omega) p hp v hv₀) (by dsimp [m,j₀,q]; omega)
  obtain ⟨hW₁,hW₂⟩ := hWave (U := X.U) (χ := X.χ) (a := X.a) (b := X.b) ho he he₁ hT hA.le hG (hD₁ G hG) hB hBA
    (fun p hp ↦ (hX.member p hp).field.1) (fun p hp ↦ (hX.member p hp).field.2)
    (fun p hp ↦ (hScalar' p hp).2.2)
    (hUjet.of_le_order (by dsimp [q]; omega : n+2*n+1 ≤ q))
    hWave'' (hSm Source (by simp [Source])) (hSm H₂ (by simp [H₂,Cut]))
  have hU₂ := hUjet.of_le_order (by dsimp [q]; omega : 2*n ≤ q)
  have hU₃ := hUjet.of_le_order (by dsimp [q]; omega : n+2*n ≤ q)
  have hCoresq'' : ComplexJetSquare V S.T n (2*n) (K G*A/S.ε^2) e := by
    convert hCoresq' using 1
    dsimp [K]
    rw [inv_pow,div_eq_mul_inv]
    ring
  have hSq := assemble_family_square ho hT (zero_le_one.trans (hD₁ G hG))
    (by positivity : 0 ≤ W G*A/S.ε^2) (by positivity : 0 ≤ W G*A/S.ε^2)
    hCoresq'' hU₃ hW₁ hW₂ (f := compress S.ε S.c f) (fun p hp x t ht ↦ by
      have hp₁ := (hX.member p hp).field
      have H' := StageResidual.residual_decomposition he (mul_pos hc hT) hp₁.1.1 hp₁.1.2 hp₁.2
        (S.ε • x) (FarResidual.mul_mem hc ht)
      have hEq : (((Cut p (S.ε • x) (S.c*t)).re : ℂ) +
          Complex.I * ((Cut p (S.ε • x) (S.c*t)).im : ℂ)) = Cut p (S.ε • x) (S.c*t) := by
        rw [mul_comm Complex.I]
        exact Complex.re_add_im _
      change f p (S.ε • x) (S.c*t) = core p (S.ε • x) (S.c*t) +
        Complex.I * X.U p (S.ε • x) (S.c*t) *
          (((Cut p (S.ε • x) (S.c*t)).re : ℂ) + Complex.I * ((Cut p (S.ε • x) (S.c*t)).im : ℂ))
      rw [hEq]
      exact H')
  have hSq' : ComplexJetSquare V S.T n (2*n) (H G*A/S.ε^2) (compress S.ε S.c f) := by
    convert hSq using 1
    dsimp [H,Cprod,Cw,W]
    ring
  have hFinal := physical_family_residual ho he he₁.le hc hT hεc (n := n) (F := f) hFs
    (show 0 ≤ H G*A/S.ε^2 by positivity)
    (fun i hi p hp v hv₀ τ hτ ↦ by
      obtain ⟨a,ha,hA,hab⟩ := (hSq'.2 i hi p hp v hv₀).2.2 τ hτ
      exact ⟨a,ha,hA,fun k hk x ↦ (hab k hk x).trans (le_abs_self _)⟩)
  have hField' := physical_family_field ho he hc hT (n := n) (F := X.U) hU₂
  intro i hi p hp v hv₀ t ht
  have ht' : t ∈ Icc 0 (S.c*S.T) := hcT ▸ ht
  rw [← hcT]
  refine ⟨fun j hj ↦ ?_,fun l hl x ↦ ?_⟩
  · obtain ⟨hSmt,hInt,hNorm⟩ := hFinal i hi p hp v hv₀ t ht' j hj
    refine ⟨hSmt,hInt,hNorm.trans ?_⟩
    rw [div_pow]
    have h₂ : (2:ℝ)^(n+j) ≤ 2^(2*n) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [show (n+1:ℝ)*(2^(n+j)/S.ε^(n+j))*(H G*A/S.ε^2) =
      ((n+1)*2^(n+j)*H G)*A/S.ε^(n+j+2) by
      rw [pow_add S.ε (n+j) 2]
      field_simp [he.ne']]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (by positivity)) hExtra₃).trans
        (hParts.2.2.2.2.trans hAllow)) hA.le) (by positivity)
  · exact (hField' i hi p hp v hv₀ t ht' l hl x).trans
      (div_le_div_of_nonneg_right (hParts.2.2.2.1.trans hAllow) (by positivity))

end GPFilament
