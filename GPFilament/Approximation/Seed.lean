/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.SeedCurve
public import GPFilament.Approximation.SeedBudget
import GPFilament.Approximation.SeedErrors
import GPFilament.Approximation.SeedTime
import GPFilament.Approximation.TubeStepPhase
import GPFilament.Approximation.TubeStepStage
import GPFilament.Approximation.CycleWaveTime
import GPFilament.Approximation.CycleWaveBounds

/-! # The initial stage of the filament iteration -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff Matrix

namespace GPFilament

open Seed ProfileUpdate PhaseKernel TubeComparison TubeStep ModulationTime SymbolCalculus InnerField

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation:74 v:74 " ×ₑ " v':75 => WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp v')

set_option maxHeartbeats 2500000 in
/-- A6: the first stage of the iteration, with a wave of the size `ε^(5/4)`. Its curve is close to the curve `u₀` of the corrected law. -/
theorem second_stage {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀) {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T₀ R 𝔞 δ 𝔠 b) (hflow : ∀ t ∈ Icc 0 T₀, ∀ s, (b t).c' s = deriv (b t).c s ×ₑ deriv (deriv (b t).c) s)
    (hc₀ : ∀ r ≥ 1, |coreConstant w r| ≤ c₀) :
    ∃ r₁ > 0, ∀ r₀ ∈ Ioc 0 r₁, ∃ N : ℕ → ℝ, ∃ ρₘ > 0, ∀ ρ₀ ∈ Ioc 0 ρₘ, ∃ C₁ : ℕ → ℝ, ∀ C₀ : ℕ → ℝ, (∀ n, C₁ n ≤ C₀ n) →
      ∃ d > 0, ∀ δ ∈ Ioc 0 d, ∀ ϱ ∈ Ioc 0 (4 / 5 * δ), ∀ m : ℕ, ∃ (p : ℕ) (C : ℝ), ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
        ∃ (S : StageSetting) (X : StageData) (u₀ : ℝ → ℝ → ℝ² × ℝ) (g₀ : ℝ → ℝ → ℝ) (lam₀ : ℝ → ℝ), S.ε = ε ∧ S.ϱ = ϱ ∧ S.δ = δ ∧ IsStageSetting L T₀ r₀ ρ₁ N b m (C * |Real.log ε| ^ p) S ∧
          IsStage hw L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m (C * |Real.log ε| ^ p) (ε ^ (5 / 4 : ℝ)) X ∧ X.α = 0 ∧ X.β = 0 ∧
          (∃ Θ₀ : ℝ × ℝ → ℝ² → ℂ, (∀ s, ∀ τ ∈ Icc 0 S.T, ∀ y, X.Θ (s, τ) y = Θ₀ (s, S.c * τ) y) ∧ IsFieldSymbol w m (ε ^ 2 * (C * |Real.log ε| ^ p)) 0 0 (univ ×ˢ Icc 0 T₀) S.R Θ₀) ∧
          (∀ s, u₀ s 0 = 0 ∧ S.u s 0 = 0) ∧ IsGraphFamily L r₀ (Icc 0 T₀) u₀ ∧ IsChartFamily L ρ₁ (Icc 0 T₀) b u₀ g₀ lam₀ ∧
          (∀ s, ∀ t ∈ Icc 0 T₀, chartDefect L 1 |Real.log ε|⁻¹ (coreConstant w (δ / ε)) T₀ 𝔾 b u₀ g₀ lam₀ 0 s t = 0) ∧ IsBoundedFamily m (fun _ ↦ C * |Real.log ε| ^ p * ε) (Icc 0 T₀) (S.u - u₀) := by
  classical
  have hL : 0 < L := Fact.out
  obtain ⟨r₁,hr₁,hCurve⟩ := seed_curve hw hT₀ h𝔾 hb hflow hc₀
  refine ⟨r₁,hr₁,?_⟩
  intro r₀ hr₀
  obtain ⟨N,m₀,hm₀,M,ρₘ,hρₘ,hCurve⟩ := hCurve r₀ hr₀
  obtain ⟨dF,hdF,hField⟩ := global_field hw hL hm₀ M
  obtain ⟨dS,hdS,hSource⟩ := slow_source_bounds hw hL hm₀ M
  obtain ⟨dW,hdW,hWave⟩ := seed_wave hL hm₀ M
  refine ⟨N,ρₘ,hρₘ,?_⟩
  intro ρ₀ hρ₀
  obtain ⟨C₁,hCurve⟩ := hCurve ρ₀ hρ₀
  refine ⟨C₁,?_⟩
  intro C₀ hC₀
  obtain ⟨dC,hdC,hCurve⟩ := hCurve C₀ hC₀
  let d := min (1/2) (min ρ₀ (min dC (min dF (min dS dW))))
  have hd : 0 < d := lt_min (by norm_num) (lt_min hρ₀.1 (lt_min hdC (lt_min hdF (lt_min hdS hdW))))
  have hd₁ : d ≤ 1/2 := by dsimp [d]; simp
  have hdρ : d ≤ ρ₀ := by dsimp [d]; simp
  have hdC' : d ≤ dC := by dsimp [d]; simp
  have hdF' : d ≤ dF := by dsimp [d]; simp
  have hdS' : d ≤ dS := by dsimp [d]; simp
  have hdW' : d ≤ dW := by dsimp [d]; simp
  refine ⟨d,hd,?_⟩
  intro δ hδ ϱ hϱ m
  have hϱδ : ϱ ≤ δ := hϱ.2.trans (by linarith [hδ.1])
  obtain ⟨n,pW,CW,hWave⟩ := hWave ϱ hϱ.1 ((hϱδ.trans hδ.2).trans hdW') m
  let J := n+5
  have hJ : 3 ≤ J := by dsimp [J]; omega
  obtain ⟨k,pS,CS,hCS,hSource⟩ := hSource (n+1) J (by dsimp [J]; omega)
  let order := max m (max (n+3) (k+3))
  have hm : m ≤ order := le_max_left _ _
  have hn : n+3 ≤ order := (le_max_left _ _).trans (le_max_right _ _)
  have hk : k+3 ≤ order := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨pₛ,Cₛ,εₛ,hεₛ,hCurve⟩ := hCurve δ ⟨hδ.1,hδ.2.trans hdC'⟩ ϱ hϱ J order (by omega)
  have hCs : 0 ≤ Cₛ := by
    obtain ⟨u,u₀,r,gᵤ,g₀,lamᵤ,lam₀,i,Φ,βₐ,Θ,h⟩ :=
      hCurve (εₛ/2) ⟨half_pos hεₛ,half_lt_self hεₛ⟩
    have H := h.1.logs.1
    by_contra! hC
    exact (not_le_of_gt (zero_lt_one.trans_le H)) (mul_nonpos_of_nonpos_of_nonneg hC.le (by positivity))
  obtain ⟨CC,hCC,hCore⟩ := cut_core_error (w := w) m J
  obtain ⟨CI,hCI,hImag⟩ := imag_cut_error (w := w) m J hJ
  obtain ⟨p,C,η,hη,hBudgets⟩ := seed_budgets (pₛ := pₛ) (psrc := pS) (pwave := pW)
    (Cwave := CW) hCs hCS hCC hCI hεₛ
  refine ⟨p,C,η,hη.1,?_⟩
  intro ε hε
  have he : 0 < ε := hε.1
  obtain ⟨u,u₀,r,gᵤ,g₀,lamᵤ,lam₀,i,Φ,βₐ,Θ,hSetting,hDef,hStart,hGraph,hChart,hLaw,hClose,
    hTube,hPhase,hPhaseB,hΘ₀,hΘP,hΘcut,hΘB,hBg,hError⟩ := hCurve ε ⟨hε.1,hε.2.trans_le hη.2⟩
  let S : StageSetting := ⟨ε,T₀/(ε*|Real.log ε|/√2),ϱ,δ,u,r,gᵤ,lamᵤ,i⟩
  let G₀ := Cₛ*|Real.log ε|^pₛ
  let G := C*|Real.log ε|^p
  let A := ε^(5/4:ℝ)
  let Z := slowGeometry L b S
  let γ : ℝ → ℝ → ℝ³ := fun s t ↦ (Z s t).1
  let e₁ : ℝ → ℝ → ℝ³ := fun s t ↦ (Z s t).2.1
  let e₂ : ℝ → ℝ → ℝ³ := fun s t ↦ (Z s t).2.2
  let κ := innerExponent w ε S.R Φ βₐ
  let Ξ := slowCorrection hw L b S Θ
  let Y := slowPoint L b S
  change IsStageSetting L T₀ r₀ ρ₁ N b order G₀ S at hSetting
  obtain ⟨D,hGD,hVD,hLogVD,hGG,hCoreG,hImagG,hWaveG,hWaveSmall,hεG⟩ := hBudgets ε hε
  have hG₀ : 0 ≤ G₀ := zero_le_one.trans hSetting.logs.1
  have hG : 0 ≤ G := hG₀.trans hGG
  have hD₁ : 1 ≤ D := hSetting.logs.1.trans hGD
  have hD : 0 ≤ D := zero_le_one.trans hD₁
  have hT := hSetting.scale.2.2.1
  have ht := hSetting.scale.2.2.2.1
  have hε₂ : ε ≤ 1/2 := hSetting.scale.2.1.trans (by norm_num)
  have hε₁ : ε < 1 := hε₂.trans_lt (by norm_num)
  have hc : 0 < S.c := FarResidual.scale_pos hε.1 hε₁
  have hc₁ : S.c ≤ 1 := CycleWave.scale_le_one hε.1 hε₁
  have hclog : S.c ≤ ε*|Real.log ε| := CycleWave.scale_le hε.1 le_rfl
  have hεG₀ : ε*G₀ ≤ 1/16 := (mul_le_mul_of_nonneg_left hGG hε.1.le).trans hεG
  obtain ⟨hScale,heRd,_⟩ := stage_scales hSetting hδ.2 hd₁ hεG₀
  have hSlowScale : IsStageScale G₀ ε S.R (Icc 0 T₀) :=
    ⟨convex_Icc 0 T₀,uniqueDiffOn_Icc hT₀,hScale.scales⟩
  have hR : 20 ≤ S.R := hScale.scales.2.2.2.1
  have heR : ε*S.R = 5*ϱ/4 := by
    change ε*(5*ϱ/(4*ε)) = _
    field_simp [he.ne']
  change ε*S.R ≤ d at heRd
  have hεR : ε*(1+S.R) ≤ 1 := by rw [mul_add,mul_one]; linarith [heRd.trans hd₁]
  have hTube' (j : ℕ) (hj : j ≤ order) : IsTubeFamily L j M m₀ (Icc 0 T₀) S.lamᵤ γ e₁ e₂ :=
    CycleWave.tube_family_mono hTube hj
  change IsSmallBackground w order G₀ ε (Icc 0 T₀) S.R κ Ξ at hBg
  obtain ⟨V,χ,hV,hχ,hzero,hVχ,hOutside⟩ := hField (R₁ := δ/ε) (Θ := Θ)
    hT₀ hε.1 hϱ.1 hR heR (heRd.trans hdF') (heRd.trans hdρ)
    (hTube' 3 (by omega)) hPhase hΘcut hΘP hBg
  have hVχ' : ∀ v ∈ uSet (Icc 0 T₀), ∀ y ∈ ball 0 S.R,
      V (Y v y) v.2 = Complex.exp (κ v y)*innerFactor w (Ξ v) y ∧
      χ (Y v y) v.2 = matchingCutoff 8 y := hVχ
  let E : Family ℝ := fun v y ↦ gpResidual ε T₀ V (Y v y) v.2 /
    Complex.exp (κ v y+logPart w (Ξ v) y)
  have hE : IsFieldSymbol w order (G₀*ε^(J+1)) (J-3) (J-1) (uSet (Icc 0 T₀)) S.R E :=
    hError V hV (fun v hv y hy ↦ (hVχ' v hv y hy).1)
  have hEm := field_mono hE hm le_rfl
  have hEk := field_mono hE (show k ≤ order by omega) le_rfl
  have hBgk := small_background_mono (show k ≤ order by omega) (le_refl G₀) hε.1.le hBg
  obtain ⟨hH,hF,hSource⟩ := hSource (κ := κ) (Ξ := Ξ) (U := V) (χ := χ)
    hT₀ hε₂ hϱ.1 heR (heRd.trans hdS') hSetting.logs.2.1 hSlowScale
    (hTube' (k+3) hk) hBgk hV hχ hzero hVχ' hEk
  let H₁ : ℝ³ → ℝ → ℝ := fun x τ ↦ (cutResidual ε T₀ χ V x (S.c*τ)).re
  let H₂ : ℝ³ → ℝ → ℝ := fun x τ ↦ (cutResidual ε T₀ χ V x (S.c*τ)).im
  let F : ℝ³ → ℝ → ℝ := fun x τ ↦ cutSource ε T₀ χ V x (S.c*τ)
  let γ' : ℝ → ℝ → ℝ³ := fun s τ ↦ γ s (S.c*τ)
  have hNear : ∀ j ≤ n, ∀ x, ∀ τ ∈ Icc 0 S.T, (∃ s, ‖x-γ' s τ‖ ≤ ϱ) →
      ‖iteratedFDerivWithin ℝ j (uncurry F) (univ ×ˢ Icc 0 S.T) (x,τ)‖ ≤ ε^2*D ∧
      ‖iteratedFDerivWithin ℝ j (uncurry H₂) (univ ×ˢ Icc 0 S.T) (x,τ)‖ ≤ ε^2*D ∧
      ‖iteratedFDerivWithin ℝ j (uncurry (slabRate S.T H₂)) (univ ×ˢ Icc 0 S.T) (x,τ)‖ ≤ ε^3*D := by
    intro j hj x τ hτ hx
    obtain ⟨f,h,hr⟩ := fast_source_bounds hT₀ hc hc₁ ht hF hH hSource j hj x τ hτ hx
    have hV₀ : 0 ≤ CS*G₀^pS := mul_nonneg (zero_le_one.trans hCS) (pow_nonneg hG₀ _)
    have hFD := mul_le_mul_of_nonneg_left hVD (sq_nonneg ε)
    refine ⟨f.trans hFD,h.trans hFD,hr.trans ?_⟩
    calc
      _ ≤ (ε*|Real.log ε|)*(ε^2*(CS*G₀^pS)) :=
        mul_le_mul_of_nonneg_right hclog (mul_nonneg (sq_nonneg _) hV₀)
      _ = ε^3*(|Real.log ε| * (CS*G₀^pS)) := by ring
      _ ≤ ε^3*D := mul_le_mul_of_nonneg_left hLogVD (pow_nonneg hε.1.le _)
  have hExt : IsExteriorField L S.T S.c (2/3*ϱ) γ γ' 0 0 χ V := by
    intro x τ hτ hx
    simpa only [Pi.zero_apply,Complex.ofReal_zero,mul_zero,sub_zero,Complex.exp_zero,mul_one]
      using hOutside x (S.c*τ) (mul_mem hc ht hτ) hx
  let a := kirchhoff F
  let amp : ℝ³ → ℝ → ℝ := fun x τ ↦ (H₂ x τ+√2*ε*slabRate S.T a x τ)/2
  have hRawWave : IsOuterWave ε S.T m (CW*D^pW*(ε*√ε)) (CW*D^pW*ε^2)
      (CW*D^pW*(ε^2*√ε)) F H₂ a amp ∧ IsExteriorWave L S.T ε (3/4*ϱ) γ γ' 0 0 H₁ H₂ a := by
    have hw' := hWave (ε := ε) (T := S.T) (G := D) (Γ := γ) (f₁ := e₁) (f₂ := e₂)
      (lam := S.lamᵤ) (χ := χ) (U := V) hε.1 hε₂ hT hD₁
      (hSetting.logs.2.1.trans hGD) (hSetting.logs.2.2.1.trans hGD) (hSetting.logs.2.2.2.1.trans hGD)
    dsimp only at hw'
    rw [show ε*|Real.log ε|/√2*S.T = T₀ from ht] at hw'
    obtain ⟨hW,_,he⟩ := hw' (hTube' (n+3) hn) hV hχ hzero hExt hNear
    exact ⟨hW,he⟩
  obtain ⟨B,hB,hBε,hBA,hOuter⟩ := second_stage_wave_bounds hε.1 hε₁.le hD hWaveG hWaveSmall hRawWave.1
  let X := draft S Θ V χ a amp
  have hSett := Seed.setting_mono hSetting hm hGG (hεG.trans (by norm_num))
  have hΘ : IsFieldSymbol w m (ε^2*G) 0 0 (uSet (Icc 0 T₀)) S.R Θ :=
    field_mono hΘB hm (mul_le_mul_of_nonneg_left hGG (sq_nonneg _))
  have hBase : IsStageBase w L r₀ ρ₁ 𝔾 b S m G A X :=
    stage_base hT₀ hc hc₁ (mul_nonneg (Real.rpow_nonneg hε.1.le _) hG) hSett hDef hΘ₀ hΘP hΘcut hΘ
  have hClose' : IsBoundedFamily m (fun _ ↦ G*ε) (Icc 0 T₀) (S.u-u₀) :=
    CurveStep.finite_family_mono hClose hm (fun _ _ ↦ mul_le_mul_of_nonneg_right hGG hε.1.le)
  refine ⟨S,X,u₀,g₀,lam₀,rfl,rfl,rfl,hSett,?_,rfl,rfl,⟨Θ,fun _ _ _ _ ↦ rfl,hΘ⟩,
    hStart,hGraph,hChart,hLaw,hClose'⟩
  refine ⟨hBase,?_,?_,?_⟩
  · change (ContDiffOn ℝ ∞ (uncurry V) (univ ×ˢ Icc 0 (S.c*S.T)) ∧
        ContDiffOn ℝ ∞ (uncurry χ) (univ ×ˢ Icc 0 (S.c*S.T))) ∧ _
    rw [ht]
    exact ⟨⟨hV,hχ⟩,hzero⟩
  · have hβ : HasSlabBound S.T m 0 (0 : ℝ³ → ℝ → ℝ) := by
      refine ⟨le_rfl,?_⟩
      intro j hj x τ hτ
      change ‖iteratedFDerivWithin ℝ j (fun _ : ℝ³ × ℝ ↦ (0:ℝ)) (univ ×ˢ Icc 0 S.T) (x,τ)‖ ≤ 0
      by_cases hj₀ : j = 0
      · subst j
        simp
      · rw [iteratedFDerivWithin_const_of_ne hj₀,Pi.zero_apply,norm_zero]
    have hβB : (0:ℝ)*B ≤ ε^3*A*G := by rw [zero_mul]; positivity
    refine ⟨hExt,?_,B,0,hB,hBε,hBA,le_rfl,by positivity,hβB,hβ,?_⟩
    · change IsExteriorWave L S.T ε (3/4*ϱ) γ γ' 0 0
        (fun x τ ↦ (cutResidual ε (S.c*S.T) χ V x (S.c*τ)).re)
        (fun x τ ↦ (cutResidual ε (S.c*S.T) χ V x (S.c*τ)).im) a
      rw [ht]
      exact hRawWave.2
    · change IsOuterWave ε S.T m A B (ε*A*G)
        (fun x τ ↦ cutSource ε (S.c*S.T) χ V x (S.c*τ))
        (fun x τ ↦ (cutResidual ε (S.c*S.T) χ V x (S.c*τ)).im) a amp
      rw [ht]
      exact hOuter
  · let Φ' := fun s τ y ↦ Φ s (S.c*τ) y
    let β' := fun s τ ↦ βₐ s (S.c*τ)
    have hPhase' : IsStagePhase L ρ₀ b C₀ S m X Φ' β' :=
      stage_time_phase hT₀ hT hc hc₁ ht hPhase (fun j hj ↦ hPhaseB j (hj.trans hm))
    have hField' := stage_time_field hw (S := S) (b := b) (Θ := Θ) (a := a) (d := amp) hc ht hVχ'
    refine ⟨Φ',β',hPhase',hField'.1,hField'.2,?_,1,zero_le_one,le_rfl,?_,?_⟩
    · have hCut := hCore (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT₀)) hR
        (mul_nonneg hG₀ (pow_nonneg hε.1.le _)) hEm
      have hPow : ε^(J+1) ≤ ε^2*A := by
        dsimp [A]
        rw [← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_add hε.1]
        apply Real.rpow_le_rpow_of_exponent_ge hε.1 hε₁.le
        push_cast
        have hJ' : (3:ℝ) ≤ J := by exact_mod_cast hJ
        linarith
      have hCutG : CC*(G₀*ε^(J+1)) ≤ ε^2*A*G := calc
        _ = ε^(J+1)*(CC*G₀) := by ring
        _ ≤ _ := mul_le_mul hPow hCoreG (mul_nonneg hCC hG₀) (by positivity)
      have hFast := stage_time_symbol (S := S) hT₀ hT hc hc₁ ht hCut
      refine field_congr (field_mono hFast le_rfl hCutG) (by linarith) ?_
      intro v hv y hy
      change matchingCutoff 8 y * E (v.1,S.c*v.2) y =
        matchingCutoff 8 y * fieldResidual hw L b S X Φ' β' V v y
      rw [time_residual hw ht]
    · rw [mul_one,← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hε.1 hε₁.le (by norm_num)
    · have hI := hImag hT₀ hR hε.1 hεR hG₀ hVχ' hEm
      have hMap : MapsTo (paramAffine (timeMap S.c).toContinuousAffineMap)
          (uSet (Icc 0 S.T)) (uSet (Icc 0 T₀)) := fun _ hv ↦ ⟨hv.1,mul_mem hc ht hv.2⟩
      have hI' := pull_symbol (paramAffine (timeMap S.c).toContinuousAffineMap)
        (paramAffine_norm (timeMap S.c).toContinuousAffineMap (timeMap_norm hc.le hc₁)) hMap
        (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)) (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT₀))
        isOpen_ball hI
      have hIG : ε^4*(CI*G₀) ≤ ε^4*1*G := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_left hImagG (pow_nonneg hε.1.le _)
      change IsSymbol m (ε^4*1*G) 2 (uSet (Icc 0 S.T)) (ball 0 S.R)
        (fun v y ↦ (cutResidual ε (S.c*S.T) χ V (stagePoint L b S X v y) (S.c*v.2)).im)
      rw [ht]
      exact hI'.mono le_rfl hIG

end GPFilament
