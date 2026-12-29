/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageResidual
import GPFilament.Approximation.StageResidualLocal
import GPFilament.Approximation.StageResidualExterior
import GPFilament.Approximation.StageResidualDrift
import GPFilament.Approximation.StageResidualAssembly
import GPFilament.Approximation.TubeStepSize
import GPFilament.Approximation.CycleWaveBounds

/-! # The stage residual estimate with its integrable joint-jet majorant retained -/

@[expose] public noncomputable section

open Set Function Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.ResidualReserve

open StageResidual PhaseKernel FarSource GLSolvability
open scoped Topology

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 4000000 in
set_option maxSynthPendingDepth 12 in
/-- The residual construction in `stage_residual` produces an integrable majorant before
the mixed Sobolev norm is taken. Retaining it controls derivatives along variable fields. -/
theorem stage_majorant {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀) {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T₀ R 𝔞 δ 𝔠 b) (hc₀ : ∀ r ≥ 1, |coreConstant w r| ≤ c₀) :
    ∃ r₁ > 0, ∀ r₀ ∈ Ioc 0 r₁, ∀ N : ℕ → ℝ, ∀ ρ₀ > 0, ∀ C₀ : ℕ → ℝ, ∃ d > 0, ∀ ϱ ∈ Ioc 0 d, ∀ n : ℕ, ∃ (m p : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ {S : StageSetting} {G A : ℝ} {X : StageData}, S.ϱ = ϱ → S.δ ≤ d →
      0 < A → A ≤ S.ε ^ (5 / 4 : ℝ) → IsStageSetting L T₀ r₀ ρ₁ N b m G S → C * G ^ p * S.ε ^ (1 / 4 : ℝ) ≤ 1 → IsStage hw L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m G A X →
        ∀ t ∈ Icc 0 T₀, ∃ a : ℝ³ → ℝ, Integrable (fun x ↦ a x ^ 2) ∧
          (∫ x, a x ^ 2) ≤ (C * G ^ p * A / S.ε ^ (n + 2)) ^ 2 ∧
          ∀ k ≤ n, ∀ x, ‖iteratedFDerivWithin ℝ k (uncurry (gpResidual S.ε T₀ X.U))
            (univ ×ˢ Icc 0 T₀) (x,t)‖ ≤ |a x| := by
  classical
  have hL : 0 < L := Fact.out
  obtain ⟨r₁,hr₁,m₀,hm₀,hGeom⟩ := geometry hT₀ h𝔾 hb hc₀
  refine ⟨r₁,hr₁,?_⟩
  intro r₀ hr₀ N ρ₀ hρ C₀
  obtain ⟨M,hM,hGeom⟩ := hGeom N
  obtain ⟨dTube,hdTube,hTube⟩ := physical_tube_jets hL hm₀ M
  obtain ⟨dRad,hdRad,hRadius⟩ := TubeCutoff.uniform_radius (P := ℝ) hL hm₀ M
  let d := min (min dTube dRad) (min (1/2) ρ₀)
  have hd : 0 < d := lt_min (lt_min hdTube hdRad) (lt_min (by norm_num) hρ)
  have hdT : d ≤ dTube := (min_le_left _ _).trans (min_le_left _ _)
  have hdR : d ≤ dRad := (min_le_left _ _).trans (min_le_right _ _)
  have hdH : d ≤ 1/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hdρ : d ≤ ρ₀ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨d,hd,?_⟩
  intro ϱ hϱ n
  -- Joint jets through order two above the largest mixed Sobolev order.
  let q := 2*n+2
  let j₀ := max 7 (q+5)
  let m := j₀+10
  let M' := CurveStep.orderBound M (q+1)
  have hM' : 0 ≤ M' := CurveStep.orderBound_nonneg _ _
  obtain ⟨CT,hCT,hTube⟩ := hTube q
  obtain ⟨CE,hCE,hFar⟩ := stage_exterior_jets hL hM' hϱ.1 q
  obtain ⟨CB,hCB,pB,hBg⟩ := stage_background (L := L) hw hm₀ M C₀ ρ₀ q
  obtain ⟨CP,hCP,hProfile⟩ := small_background_profile hw q
  obtain ⟨CR,hCR,hCore⟩ := tube_residual_symbol_jet hw q
  obtain ⟨CC,hCC,hCoresq⟩ := core_square_compressed (R := M 0+1)
  let wmin := w 2*Real.exp (-2)
  have hwMin : 0 < wmin := mul_pos (hw.pos (by norm_num)) (Real.exp_pos _)
  obtain ⟨CW,hCW,hWaveBound⟩ := cut_wave_of_carrier (s := wmin^2) (B := 2*Real.exp 2)
    (sq_pos_of_pos hwMin) (2*n)
  let L' := ‖(ContinuousLinearMap.mul ℝ ℂ)‖*(2:ℝ)^(2*n)
  let L₁ := ‖Complex.ofRealCLM‖+‖(Complex.I • Complex.ofRealCLM)‖
  -- Record the polynomial budgets before specializing to a stage.
  let P (g : ℝ) := CP*(CB*g^pB)^q
  let V (g : ℝ) := 1 + CT*P g + CE
  let D (g : ℝ) := V g*g^q
  let X (g : ℝ) := CC*(CT*P g*CR*g^2)*g^q
  let W (g : ℝ) := CW*(D g)^(2*n+2)*g
  let K (g : ℝ) := 2*(X g + L'*D g*(2*L₁*W g))
  let All (g : ℝ) := 20+32*M 0+CP*(CB*g^pB)+V g+D g+(n+1:ℝ)*(2:ℝ)^(2*n)*K g
  let cst : ∀ {a : ℝ}, 0 ≤ a → TubeStep.PolynomialBound (fun _ ↦ a) :=
    @TubeStep.PolynomialBound.const
  let pol := TubeStep.PolynomialBound.id
  have hP : TubeStep.PolynomialBound P :=
    (cst (zero_le_one.trans hCP)).mul (((cst (zero_le_one.trans hCB)).mul (pol.pow pB)).pow q)
  have hV : TubeStep.PolynomialBound V := ((cst zero_le_one).add ((cst hCT).mul hP)).add (cst hCE)
  have hD : TubeStep.PolynomialBound D := hV.mul (pol.pow q)
  have hX : TubeStep.PolynomialBound X :=
    ((cst hCC).mul ((((cst hCT).mul hP).mul (cst hCR)).mul (pol.pow 2))).mul (pol.pow q)
  have hW : TubeStep.PolynomialBound W := ((cst hCW).mul (hD.pow (2*n+2))).mul pol
  have hK : TubeStep.PolynomialBound K :=
    (cst (by norm_num : (0:ℝ) ≤ 2)).mul (hX.add (((cst (by positivity : 0 ≤ L')).mul hD).mul
      ((cst (by positivity : 0 ≤ 2*L₁)).mul hW)))
  have hAll : TubeStep.PolynomialBound All :=
    (((cst (by positivity [hM 0] : 0 ≤ (20:ℝ)+32*M 0)).add
      ((cst (zero_le_one.trans hCP)).mul ((cst (zero_le_one.trans hCB)).mul (pol.pow pB)))).add hV).add hD |>.add
      ((cst (by positivity : 0 ≤ (n+1:ℝ)*2^(2*n))).mul hK)
  obtain ⟨C,p,hC,hAll⟩ := hAll
  let p' := max p 1
  refine ⟨m,p',C,hC,?_⟩
  intro S G A Y hϱS hδ hA _hA' hS hGate hY
  have hG := hS.logs.1
  have hAllG := (hAll G hG).2.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hG (le_max_left p 1)) hC)
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  have hCP₀ : 0 ≤ CP := zero_le_one.trans hCP
  have hCB₀ : 0 ≤ CB := zero_le_one.trans hCB
  have hCPB : 0 ≤ CP*(CB*G^pB) := by positivity
  have hKG := TubeStep.PolynomialBound.nonneg hK hG
  have hPG := TubeStep.PolynomialBound.nonneg hP hG
  have hCo : 0 ≤ (n+1:ℝ)*2^(2*n)*K G := by positivity
  have hCTP : 0 ≤ CT*P G := mul_nonneg hCT hPG
  have hV₁ : 1 ≤ V G := by dsimp only [V]; linarith only [hCTP,hCE]
  have hDG := TubeStep.PolynomialBound.nonneg hD hG
  have hExtra1 : 0 ≤ CP*(CB*(1:ℝ)^pB) := by positivity
  have hExtra2 : 0 ≤ V 1 := TubeStep.PolynomialBound.nonneg hV le_rfl
  have hExtra3 : 0 ≤ D 1 := TubeStep.PolynomialBound.nonneg hD le_rfl
  have hExtra4 : 0 ≤ (n+1:ℝ)*2^(2*n)*K 1 := by
    exact mul_nonneg (by positivity) (TubeStep.PolynomialBound.nonneg hK le_rfl)
  have hAll1 := (hAll 1 le_rfl).2
  rw [one_pow,mul_one] at hAll1
  have hCG20 : 20 ≤ C := by dsimp only [All] at hAll1; linarith only [hAll1,hM 0,hExtra1,hExtra2,hExtra3,hExtra4]
  have hCG32 : 32*M 0 ≤ C := by dsimp only [All] at hAll1; linarith only [hAll1,hExtra1,hExtra2,hExtra3,hExtra4]
  have hp' : 1 ≤ p' := le_max_right _ _
  obtain ⟨hs,hεR,hClose,hεc⟩ :=
    stage_scales hS (hδ.trans hdH) hp' hCG20 (hM 0) hCG32 hGate
  obtain ⟨hc,hc₁,he,he₁,_,_,_,_,_⟩ := CurveStep.curve_scales hS
  have hT := hS.scale.2.2.1
  have hcT := hS.scale.2.2.2.1
  have hϱ₀ := hS.scale.2.2.2.2.1
  let Γ (s t : ℝ) := (chartGeometry L b S.u S.gᵤ S.lamᵤ s t).1
  let γ (s τ : ℝ) := (stageGeometry L b S Y s τ).1
  let e₁ (s τ : ℝ) := (stageGeometry L b S Y s τ).2.1
  let e₂ (s τ : ℝ) := (stageGeometry L b S Y s τ).2.2
  obtain ⟨Φ,βₐ,hPhase,hField,hχ,hRes,_,_,_,_,_⟩ := hY.tube
  obtain ⟨hΓ,hTubeFam,hRate,hNear⟩ := hGeom (n := j₀) hr₀.2 hρ (by dsimp [j₀]; omega)
    hS hY.toIsStageBase hPhase
  obtain ⟨hOut,_,B₀,B₁,_,hB₀ε,hB₀A,_,hB₁ε,_,hB₁,hWave⟩ := hY.wave
  have hTq : q+5 ≤ m := by dsimp [m,j₀]; omega
  have htube : IsTubeFamily L (q+5) M m₀ (Icc 0 S.T) Y.lam γ e₁ e₂ :=
    IsTubeFamily.of_le hTubeFam (le_max_right _ _)
  have heGate : S.ε*(CP*(CB*G^pB)) ≤ 1 := by
    have hle : CP*(CB*G^pB) ≤ All G := by dsimp only [All]; linarith only [hM 0,hV₁,hDG,hCo,hCPB]
    have hq : S.ε ≤ S.ε^(1/4:ℝ) := by
      nth_rw 1 [← Real.rpow_one S.ε]
      exact Real.rpow_le_rpow_of_exponent_ge he he₁.le (by norm_num)
    exact (mul_le_mul hq (hle.trans hAllG) hCPB (by positivity)).trans (by rwa [mul_comm])
  have heBG : S.ε*(CB*G^pB) ≤ 1 := (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (by positivity) hCP) he.le).trans heGate
  have hPhase' : IsStagePhase L ρ₀ b C₀ S (q+5) Y Φ βₐ :=
    ⟨hPhase.1,fun k hk ↦ hPhase.2 k (hk.trans hTq)⟩
  have hβcut : HasSlabBound S.T (q+2) (S.ε^2*G) Y.β :=
    CycleWave.slab_mono hB₁ (by omega) hB₁ε
  have hBg' := hBg hT (hS.scale.2.1.trans (by norm_num)) hS.logs.2.1 hϱ₀
    hS.scale.2.2.2.2.2 (le_min (hδ.trans (hdH.trans (by norm_num))) (hδ.trans hdρ))
    hs heBG htube hPhase' hY.outer.1.1 hY.outer.1.2
    (fun k h1 hk ↦ hY.outer.2 k h1 (by omega)) hβcut
    (TubeComparison.field_mono hY.correction.2.2.2 (by omega) le_rfl)
  have hBG : 1 ≤ CB*G^pB := one_le_mul_of_one_le_of_one_le hCB (one_le_pow₀ hG)
  obtain ⟨hExp,hProf⟩ := hProfile hT he he₁.le (by linarith [hs.scales.2.2.2.1]) hBG heGate hBg'
  have hCore' := hCore hT (by linarith [hs.scales.2.2.2.1]) (by positivity : 0 ≤ S.ε^2*A*G)
    (TubeComparison.field_mono hRes (by omega) le_rfl)
  have hCG : S.ε*(1+S.R) ≤ G := hs.scales.2.2.2.2.1
  have hAcore : CR*((S.ε^2*A*G)*(1+S.R)) ≤ CR*G^2*A := by
    have H := mul_le_mul_of_nonneg_left hCG (show 0 ≤ CR*S.ε*A*G by positivity)
    have H' := mul_le_mul_of_nonneg_right he₁.le (show 0 ≤ CR*G^2*A by positivity)
    nlinarith only [H,H']
  have hCcore := hCore'.mono hAcore
  have heRd : S.ε*S.R ≤ d := (hεR.symm ▸ hS.scale.2.2.2.2.2).trans hδ
  obtain ⟨hUsed, hCoreUsed⟩ := hY.field.1
  have hLoc := hTube hw he he₁.le hc hεc hT (heRd.trans hdT) (IsTubeFamily.of_le htube (by omega))
    (fun f hf ↦ CurveStep.finite_family_mono (hRate f hf) (by dsimp [j₀]; omega) (fun _ _ ↦ le_rfl))
    hField hχ hUsed hCoreUsed hProf hExp hCcore
  have hGamma : ContDiffOn ℝ ∞ (uncurry Γ) (univ ×ˢ Icc 0 (S.c*S.T)) := by
    rw [hcT]
    exact hΓ.curve.smooth
  have hGammaPer (t : ℝ) (ht : t ∈ Icc 0 (S.c*S.T)) : Periodic (Γ · t) L :=
    (hΓ.periodic t (hcT ▸ ht)).1
  have hγJet : JetBound (q+1) (univ ×ˢ Icc 0 S.T) (uncurry γ) M' :=
    CurveStep.family_orderBound (CurveStep.finite_family_mono (l := q+1) htube.curve (by omega) (fun _ _ ↦ le_rfl))
  change IsExteriorField L S.T S.c (2/3*S.ϱ) Γ γ Y.α Y.β Y.χ Y.U at hOut
  have hFar' := hFar he he₁.le hc hεc hT hG hS.logs.2.2.2.2.2.2 hγJet
    (fun τ hτ ↦ (htube.periodic τ hτ).1) hGamma hGammaPer
    (fun s τ hτ ↦ hϱS ▸ (hNear s τ hτ).trans hClose)
    (by simpa only [hϱS] using hOut)
    hY.outer.1.1 hY.outer.1.2 (fun k h1 hk ↦ hY.outer.2 k h1 (by omega))
    (CycleWave.slab_mono hβcut (by omega) le_rfl)
  -- The actual tube and the strict exterior cover the physical slab.
  have hGlob := glue_physical_jets hL hc hϱ₀ hGamma hGammaPer
    (fun s τ hτ ↦ (hNear s τ hτ).trans hClose) hOut
    (show 0 ≤ CT*(P G)*(CR*G^2*A) by dsimp [P]; positivity) he
    (fun x τ hτ hx k hk ↦ hLoc x τ hτ (hεR.symm ▸ hx) k hk)
    (by simpa only [hϱS] using hFar')
  have hΓbound (s τ) (hτ : τ ∈ Icc 0 S.T) : ‖Γ s (S.c*τ)‖ ≤ M 0 := by
    simpa only [norm_iteratedFDerivWithin_zero,uncurry] using
      hΓ.curve.bound 0 (Nat.zero_le _) (s,S.c*τ) ⟨mem_univ _,hcT ▸ FarResidual.mul_mem hc hτ⟩
  let E (p : ℝ³ × ℝ) := (Y.χ p.1 p.2 : ℂ) * gpResidual S.ε (S.c*S.T) Y.U p.1 p.2
  have hCoreSmooth : ContDiffOn ℝ ∞ E (slab (S.c*S.T)) := by
    simpa only [E,Function.comp_apply,Function.uncurry,Complex.ofRealCLM_apply] using
      (Complex.ofRealCLM.contDiff.comp_contDiffOn hCoreUsed).mul
        (CutSource.residual_smooth (ε := S.ε) (mul_pos hc hT) hUsed)
  -- Work on the compressed slab until the field and the residual are assembled.
  have hUcomp : JetBound q (slab S.T) (uncurry fun x τ ↦ Y.U (S.ε • x) (S.c*τ)) (D G) :=
    compressed_jet he hc hT hG (CycleWave.scale_le he hS.logs.2.1)
      (zero_le_one.trans hV₁) hUsed (fun k hk x τ hτ ↦
        (hGlob x τ hτ k hk).1.trans (div_le_div_of_nonneg_right
          (by dsimp only [V]; exact max_le (by linarith only [hCE]) (by linarith only [hCTP])) (by positivity)))
  have hCoreComp := compressed_jet he hc hT hG (CycleWave.scale_le he hS.logs.2.1)
    (show 0 ≤ CT*(P G)*(CR*G^2*A) by dsimp [P]; positivity) hCoreSmooth
    (fun k hk x τ hτ ↦ (hGlob x τ hτ k hk).2)
  have hr₁' : 2/3*S.ϱ ≤ 1 := by linarith only [hS.scale.2.2.2.2.2,hδ.trans hdH]
  have hCoresq' := hCoresq he he₁.le
    (show 0 ≤ CT*(P G)*(CR*G^2*A)*G^q by dsimp [P]; positivity) hCoreComp
    (fun k _ x τ hτ hx ↦ compressed_core_zero hOut hΓbound hr₁' k (x := x) (τ := τ) hτ hx)
  have hRadius' τ (hτ : τ ∈ Icc 0 S.T) := hRadius (by omega : 2 ≤ q+5)
    (uniqueDiffOn_Icc hT) htube τ hτ _ ⟨mul_pos he (by linarith [hs.scales.2.2.2.1]),heRd.trans hdR⟩
  have hε₂ : S.ε^2 ≤ S.ε := by nlinarith only [mul_nonneg he.le (sub_nonneg.mpr he₁.le)]
  have hVal := stage_values hw hL he hc hϱ₀ (show 0 ≤ S.ε*(CB*G^pB) by positivity)
    heBG (show S.ε^2*G ≤ 1 by
      exact (mul_le_mul_of_nonneg_right (hε₂) (by positivity)).trans hS.logs.2.2.2.2.2.2)
    (CycleWave.slab_mono hβcut (by omega) le_rfl)
    (IsTubeFamily.of_le htube (by omega)) hRadius' (fun s τ hτ ↦ (hNear s τ hτ).trans hClose)
    hOut hField hχ (InnerField.small_background_mono (by omega) le_rfl he.le hBg')
  have hUV (p : ℝ³ × ℝ) (hp : p ∈ slab S.T) :
      ‖Y.U (S.ε • p.1) (S.c*p.2)‖ ≤ 2*Real.exp 2 :=
    (hVal _ _ (FarResidual.mul_mem hc hp.2)).1
  -- The uniform lower bound on the active exterior makes the drift smooth there.
  obtain ⟨hReal,hImag⟩ := hWaveBound he he₁ hT hG
    (show 1 ≤ D G from one_le_mul_of_one_le_of_one_le hV₁ (one_le_pow₀ hG))
    hB₀A hUsed hCoreUsed hY.field.2
    (fun x t ht hx ↦ (hVal x t ht).2 hx)
    (hUcomp.of_le_order (by omega)) hUV (outerWave_order hWave (by omega))
  have hCoreBudget : ComplexSquare S.T (2*n) (X G*A/S.ε^2)
      (fun p ↦ (Y.χ (S.ε • p.1) (S.c*p.2) : ℂ) * gpResidual S.ε (S.c*S.T) Y.U (S.ε • p.1) (S.c*p.2)) := by
    rw [show X G*A/S.ε^2 = CC*S.ε⁻¹^2*(CT*P G*(CR*G^2*A)*G^q) by
      dsimp [X]
      rw [inv_pow,div_eq_mul_inv]
      ring]
    exact hCoresq'.mono_order (show 2*n ≤ q by dsimp [q]; omega)
  have hR₁ : Square S.T (2*n) (W G*A/S.ε^2) (scaledSpace S.ε (CycleWave.realResidual S.ε S.T S.c Y.χ Y.U)) := hReal
  have hR₂ : Square S.T (2*n) (W G*A/S.ε^2) (scaledSpace S.ε (CycleWave.imagResidual S.ε S.T S.c Y.χ Y.U)) := hImag
  have hTotalComp := assemble_square (f := uncurry fun x τ ↦
    gpResidual S.ε (S.c*S.T) Y.U (S.ε • x) (S.c*τ)) hT
    hCoreBudget (hUcomp.of_le_order (by omega)) hR₁ hR₂
    (fun p hp ↦ by
      have H := residual_decomposition he (mul_pos hc hT) hUsed hCoreUsed hY.field.2
        (S.ε • p.1) (FarResidual.mul_mem hc hp.2)
      change gpResidual S.ε (S.c*S.T) Y.U (S.ε • p.1) (S.c*p.2) = _
      rw [H]
      have hcut : ((CycleWave.realResidual S.ε S.T S.c Y.χ Y.U (S.ε • p.1) p.2 : ℝ) : ℂ) +
          Complex.I * (CycleWave.imagResidual S.ε S.T S.c Y.χ Y.U (S.ε • p.1) p.2 : ℂ) =
          cutResidual S.ε (S.c*S.T) Y.χ Y.U (S.ε • p.1) (S.c*p.2) := by
        change ((cutResidual _ _ _ _ _ _).re : ℂ) + Complex.I * ((cutResidual _ _ _ _ _ _).im : ℂ) = _
        rw [mul_comm Complex.I]
        exact Complex.re_add_im _
      exact congrArg (fun z ↦ _ + Complex.I * Y.U (S.ε • p.1) (S.c*p.2) * z) hcut.symm)
  have hTotalSize : ComplexSquare S.T (2*n) (K G*A/S.ε^2)
      (uncurry fun x τ ↦ gpResidual S.ε (S.c*S.T) Y.U (S.ε • x) (S.c*τ)) := by
    convert hTotalComp using 1
    dsimp [K,L',L₁]
    ring
  -- Preserve the square majorant when passing to physical coordinates.
  intro t ht
  have htPhys : t ∈ Icc 0 (S.c*S.T) := hcT.symm ▸ ht
  have htNorm := FarResidual.div_mem hc htPhys
  obtain ⟨a,ha,hAint,hmaj⟩ := hTotalSize.2.2 (t/S.c) htNorm
  let J := (2/S.ε)^n
  let a' (x : ℝ³) := a (S.ε⁻¹ • x)
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hi' : Integrable (fun x ↦ a' x ^ 2) := ha.comp_smul (inv_ne_zero he.ne')
  have hI' : (∫ x, a' x ^ 2) ≤ (K G*A/S.ε^2)^2 := by
    change ∫ x, a (S.ε⁻¹ • x)^2 ≤ _
    rw [Measure.integral_comp_smul_of_nonneg volume (fun x ↦ a x ^ 2) S.ε⁻¹ (hR := by positivity),
      finrank_euclideanSpace_fin,smul_eq_mul,inv_pow,inv_inv]
    exact (mul_le_mul_of_nonneg_left hAint (by positivity)).trans
      (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ he.le he₁.le))
  have hcap : J*(K G*A/S.ε^2) ≤ C*G^p'*A/S.ε^(n+2) := by
    have hcst : (n+1:ℝ)*2^(2*n)*K G ≤ C*G^p' :=
      (show (n+1:ℝ)*2^(2*n)*K G ≤ All G by dsimp only [All]; linarith only [hM 0,hV₁,hDG,hCo,hCPB]).trans hAllG
    have hn : (1:ℝ) ≤ n+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hpow : (2:ℝ)^n ≤ 2^(2*n) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hbase : 2^n * K G ≤ C*G^p' :=
      (mul_le_mul_of_nonneg_right (hpow.trans
        (le_mul_of_one_le_left (by positivity) hn)) hKG).trans hcst
    calc
      _ = (2^n*K G)*A / S.ε^(n+2) := by dsimp only [J]; rw [div_pow,pow_add]; field_simp [he.ne']
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hbase hA.le) (by positivity)
  have hB : 0 ≤ K G*A/S.ε^2 := by positivity
  refine ⟨fun x ↦ J*a' x,by simpa only [mul_pow] using hi'.const_mul (J^2),?_,?_⟩
  · simp_rw [mul_pow,integral_const_mul]
    exact ((mul_le_mul_of_nonneg_left hI' (sq_nonneg J)).trans_eq (by ring)).trans
      (pow_le_pow_left₀ (mul_nonneg hJ hB) hcap 2)
  · intro k hk x
    let f := uncurry fun x τ ↦ gpResidual S.ε (S.c*S.T) Y.U (S.ε • x) (S.c*τ)
    have hEq : f ∘ physicalCoordinates S.ε S.c = uncurry (gpResidual S.ε T₀ Y.U) := by
      funext p
      rw [Function.comp_apply,physicalCoordinates_apply]
      change gpResidual S.ε (S.c*S.T) Y.U (S.ε • (S.ε⁻¹ • p.1)) (S.c*(p.2/S.c)) =
        gpResidual S.ε T₀ Y.U p.1 p.2
      rw [hcT,smul_smul,mul_inv_cancel₀ he.ne',one_smul,mul_comm S.c (p.2/S.c),div_mul_cancel₀ _ hc.ne']
    rw [← hEq,← hcT,abs_mul,abs_of_nonneg hJ]
    have h1 : 1 ≤ 2/S.ε := (le_div_iff₀ he).mpr (by linarith)
    refine (physical_jet_le he hc hT hεc (f := f) hTotalSize.1 ⟨mem_univ _,htPhys⟩ k).trans ?_
    rw [physicalCoordinates_apply]
    exact mul_le_mul (pow_le_pow_right₀ h1 hk)
      ((hmaj k (by omega) (S.ε⁻¹ • x)).trans (le_abs_self _)) (norm_nonneg _) hJ

end GPFilament.ResidualReserve

end
