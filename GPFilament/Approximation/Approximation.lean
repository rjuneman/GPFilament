/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.ApproximationFamily
public import GPFilament.Approximation.ApproximationGeometry
import GPFilament.Approximation.ApproximationCoreConstant
import GPFilament.Approximation.ApproximationProfile
import GPFilament.Approximation.ApproximationRates
import GPFilament.Approximation.ApproximationRegular
import GPFilament.Approximation.StageInduction
import GPFilament.Approximation.StageResidual
import GPFilament.Approximation.TubeStepStage
import GPFilament.Approximation.ChartForcingInputs
import GPFilament.Approximation.ModulationTime
import GPFilament.Conclusion.TerminalField
import GPFilament.Curve.CurveExistenceBounds
import GPFilament.Curve.Field
import GPFilament.Linear.TerminalBackground
import GPFilament.Linear.TerminalBackgroundMonotone

/-! # The terminal approximations of arbitrary order -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament

open Approximation

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 2500000 in
set_option maxSynthPendingDepth 12 in
/-- A10 (Theorem 3 of the paper): approximations of every order over a given flow. The radius `δ` of the refined law and the constants `𝒦`, `P`, `d₁` of the background structure are fixed before
the orders `N`, `M`. -/
theorem arbitrary_approximation {L T : ℝ} {γ₀ : ℝ → ℝ → ℝ³} (hγ₀ : IsAdmissibleFlow L T γ₀) {w : ℝ → ℝ} (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Ioo 0 r, ∃ (𝒦 : ℝ) (P : ℕ), ∃ d₁ > 0, ∀ d ∈ Ioc 0 d₁, ∀ (N : ℕ) (M : ℝ), ∃ (B ε₀ : ℝ) (p : ℕ) (D : ℝ → TerminalStage) (γ₁ : ℝ → ℝ → ℝ → ℝ³) (a : ℝ → ℝ → ℝ → ℝ), 0 < ε₀ ∧
      IsConstruction L T γ₀ w N M B p ε₀ D ∧ ∀ ε ∈ Ioo 0 ε₀, (SolvesRefinedLaw L T δ ε w γ₀ (γ₁ ε) (a ε) ∧ ∀ t ∈ Icc 0 T, sobolevNorm L N (fun s ↦ (D ε).Γ s t - γ₁ ε s t) ≤ B * ε * |Real.log ε| ^ p) ∧
        ∃ (F : FilamentData) (μ : ℝ → ℝ² → ℝ → ℂ), F.T = T ∧ F.ε = ε ∧ F.d = d ∧ (∀ x, ∀ t ∈ Icc 0 T, F.V x t = (D ε).U (ε • x) t) ∧
          ∀ t ∈ Icc 0 T, IsLiftBackground w 𝒦 P F μ t ∧ ∀ x, F.c * |F.θ x t| ≤ 𝒦 := by
  let _ : Fact (0 < L) := ⟨hγ₀.length_pos⟩
  have hL := hγ₀.length_pos
  have hT := hγ₀.time_pos
  obtain ⟨c₀,hc₀⟩ := core_constant_from_one hw
  obtain ⟨R,hR,𝔞,b,hbc,hflow,hb⟩ := CurveExistence.exists_background hγ₀ c₀
  obtain ⟨ρ₁,_,ρ,_,U,𝔾,h𝔾⟩ := field_tame (L := L) hR
  obtain ⟨rI,hrI,hInd⟩ := stage_induction hw hT h𝔾 hb hflow hc₀
  obtain ⟨rS,hrS,hRegular⟩ := stage_regular hw hT h𝔾 hb hc₀
  obtain ⟨rR,hrR,hResidual⟩ := stage_residual hw hT h𝔾 hb hc₀
  obtain ⟨rC,hrC,hChart⟩ := corrected_chart hγ₀ hw h𝔾 hbc hb hc₀
  obtain ⟨rT,hrT,hCurve⟩ := terminal_curve hw hT h𝔾 hb hc₀
  obtain ⟨rF,hrF,hField⟩ := terminal_field hw hT h𝔾 hb hc₀
  obtain ⟨rB,hrB,hBackground⟩ := terminal_background hw hT h𝔾 hb hc₀
  let r₀ := min (min (min rI rS) (min rR rC)) (min (min rT rF) rB)
  have hr₀ : 0 < r₀ := lt_min (lt_min (lt_min hrI hrS) (lt_min hrR hrC))
    (lt_min (lt_min hrT hrF) hrB)
  have hr₀I : r₀ ≤ rI := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr₀S : r₀ ≤ rS := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr₀R : r₀ ≤ rR := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr₀C : r₀ ≤ rC := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr₀T : r₀ ≤ rT := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr₀F : r₀ ≤ rF := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr₀B : r₀ ≤ rB := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨N₁,ρI,hρI,hInd⟩ := hInd r₀ ⟨hr₀,hr₀I⟩
  obtain ⟨ρB,hρB,hBackground⟩ := hBackground r₀ ⟨hr₀,hr₀B⟩ N₁
  let ρ₀ := min ρI ρB
  have hρ₀ : 0 < ρ₀ := lt_min hρI hρB
  obtain ⟨C₀,dI,hdI,hInd⟩ := hInd ρ₀ ⟨hρ₀,min_le_left _ _⟩
  obtain ⟨dS,hdS,mS,hRegular⟩ := hRegular r₀ ⟨hr₀,hr₀S⟩ N₁ ρ₀ C₀
  obtain ⟨dR,hdR,hResidual⟩ := hResidual r₀ ⟨hr₀,hr₀R⟩ N₁ ρ₀ hρ₀ C₀
  obtain ⟨dF,hdF,hField⟩ := hField r₀ ⟨hr₀,hr₀F⟩ N₁ ρ₀ hρ₀ C₀
  obtain ⟨dB,hdB,hBackground⟩ := hBackground ρ₀ ⟨hρ₀,min_le_right _ _⟩ C₀
  obtain ⟨m₀,_,MΓ,hCurve⟩ := hCurve r₀ ⟨hr₀,hr₀T⟩ N₁
  let δ := min (r/2) (min (min dI dS) (min dR (min dF dB)))
  have hδ : 0 < δ := lt_min (half_pos hr) (lt_min (lt_min hdI hdS) (lt_min hdR (lt_min hdF hdB)))
  have hδr : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hδI : δ ≤ dI := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδSd : δ ≤ dS := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδR : δ ≤ dR := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδF : δ ≤ dF := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hδB : δ ≤ dB := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  let ϱ := 4/5 * δ
  have hϱ : 0 < ϱ := by positivity
  have hϱδ : ϱ ≤ δ := by dsimp only [ϱ]; linarith
  have hϱ' : ϱ ∈ Ioc 0 (4/5*δ) := ⟨hϱ,le_rfl⟩
  obtain ⟨𝒦,P,d₁,hd₁,K₀,hBackground⟩ := hBackground δ ⟨hδ,hδB⟩ ϱ hϱ'
  obtain ⟨εC,hεC,hChart⟩ := hChart δ hδ
  obtain ⟨εLaw,hεLaw,CLaw,hCLaw,hLawBounds⟩ := refined_curve_cOne hγ₀ hw hδ
  refine ⟨δ,⟨hδ,hδr⟩,𝒦,P,d₁,hd₁,?_⟩
  intro d hd N M
  obtain ⟨k,hk⟩ := exists_nat_ge (4*(M+N+4))
  let K := max K₀ k
  have hK₀ : K₀ ≤ K := le_max_left _ _
  have hK : M+N+4 ≤ (K+5)/4 := by
    have H : (k:ℝ) ≤ K := by exact_mod_cast le_max_right K₀ k
    linarith
  let n := max N 1
  have hnN : N ≤ n := le_max_left _ _
  have hn₁ : 1 ≤ n := le_max_right _ _
  obtain ⟨mR,qR,CR,hResidual⟩ := hResidual ϱ ⟨hϱ,hϱδ.trans hδR⟩ N
  obtain ⟨mT,qT,CT,hCurve⟩ := hCurve n
  obtain ⟨mF,qF,CF,hField⟩ := hField ϱ ⟨hϱ,hϱδ.trans hδF⟩ n
  obtain ⟨mB,hBackground⟩ := hBackground d hd K hK₀
  let m := max (max mR mT) (max (max mF mB) mS)
  have hmR : mR ≤ m := (le_max_left _ _).trans (le_max_left _ _)
  have hmT : mT ≤ m := (le_max_right _ _).trans (le_max_left _ _)
  have hmF : mF ≤ m := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hmB : mB ≤ m := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hmS : mS ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨p,C,εI,hεI,hInd⟩ := hInd δ ⟨hδ,hδI⟩ ϱ hϱ' K m
  obtain ⟨εB,hεB,hBackground⟩ := hBackground p C
  let q := max qR (max qT qF)
  let A₀ := |CR| + |CT| + |CF| + 1
  let H := A₀*(max 1 |C|)^q
  let p' := p*q
  have hA₀ : 0 ≤ A₀ := by dsimp [A₀]; positivity
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hCR : CR ≤ A₀ := by dsimp only [A₀]; linarith [le_abs_self CR,abs_nonneg CT,abs_nonneg CF]
  have hCT : CT ≤ A₀ := by dsimp only [A₀]; linarith [le_abs_self CT,abs_nonneg CR,abs_nonneg CF]
  have hCF : CF ≤ A₀ := by dsimp only [A₀]; linarith [le_abs_self CF,abs_nonneg CR,abs_nonneg CT]
  obtain ⟨η,hη,hGate⟩ := log_reserve H hH p'
  obtain ⟨BW,hBW,hVortex⟩ := vortex_jet_bound hw N
  let BJ := CurveStep.orderBound MΓ n
  let BC := √(N+1:ℝ)*√L
  let B := H + BC*H + (CLaw+1) + BJ + (BW+2)
  have hBJ : 0 ≤ BJ := CurveStep.orderBound_nonneg _ _
  have hBC : 0 ≤ BC*H := by unfold BC; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hBH : H ≤ B := by dsimp only [B]; linarith
  have hBΓ : BJ ≤ B := by dsimp only [B]; linarith
  have hBLaw : CLaw+1 ≤ B := by dsimp only [B]; linarith
  have hBV : BW+2 ≤ B := by dsimp only [B]; linarith
  have hBComp : BC*H ≤ B := by dsimp only [B]; linarith
  let ε₀ := min (min εI εC) (min (min εB εLaw) (min η (ϱ/4)))
  have hε₀ : 0 < ε₀ := lt_min (lt_min hεI hεC)
    (lt_min (lt_min hεB hεLaw) (lt_min hη (by positivity)))
  have hPoint (ε : ℝ) (he : ε ∈ Ioo 0 ε₀) :
      ∃ D γ₁ a, AtParameter L T δ ϱ d 𝒦 P γ₀ w N M B p' ε D γ₁ a := by
    have hepos : 0 < ε := he.1
    have heI : ε ∈ Ioo 0 εI := ⟨he.1,he.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
    have heC : ε ∈ Ioo 0 εC := ⟨he.1,he.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
    have heB : ε < εB := he.2.trans_le ((min_le_right _ _).trans
      ((min_le_left _ _).trans (min_le_left _ _)))
    have heLaw : ε ∈ Ioo 0 εLaw := ⟨he.1,he.2.trans_le ((min_le_right _ _).trans
      ((min_le_left _ _).trans (min_le_right _ _)))⟩
    have heη : ε ∈ Ioo 0 η := ⟨he.1,he.2.trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))⟩
    have heϱ : ε < ϱ/4 := he.2.trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
    obtain ⟨S,X,u₀,g₀,lam₀,hε,hϱS,hδS,hS,hX,hα₀,hβ₀,hStep,hSeed,huInit,hu₀,hChart₀,hDef,hNear⟩ :=
      hInd ε heI
    let G := C*|Real.log ε|^p
    let A (k : ℕ) := ε^((k+5)/4:ℝ)
    have he₁ : ε ≤ 1 := hε ▸ (hS.scale.2.1.trans (by norm_num))
    have hST := hS.scale.2.2.1
    have hcT := hS.scale.2.2.2.1
    have hG : 1 ≤ G := hS.logs.1
    have hLogS := (TerminalTube.fast_time_cost hS).2.1
    have hLog : 1 ≤ |Real.log ε| := hε ▸ hLogS
    have hell := zero_lt_one.trans_le hLog
    have hc : 0 < S.c := (CurveStep.curve_scales hS).1
    have hA (k : ℕ) : 0 < A k := Real.rpow_pos_of_pos he.1 _
    have hAmax : A K ≤ S.ε^(5/4:ℝ) := by
      rw [hε]
      have HH : (5/4:ℝ) ≤ (K+5)/4 := by linarith [Nat.cast_nonneg (α := ℝ) K]
      exact Real.rpow_le_rpow_of_exponent_ge he.1 he₁ HH
    obtain ⟨hsmall,hlogSmall⟩ := hGate heη he₁ hLog
    have hGrowth (J : ℝ) (hJ : J ≤ A₀) (i : ℕ) (hi : i ≤ q) :
        J*G^i ≤ H*|Real.log ε|^p' :=
      log_growth hG rfl hJ hA₀ hi
    have hGR := hGrowth CR hCR qR (le_max_left _ _)
    have hGT := hGrowth CT hCT qT ((le_max_left _ _).trans (le_max_right _ _))
    have hGF := hGrowth CF hCF qF ((le_max_right _ _).trans (le_max_right _ _))
    have hSmall {J : ℝ} (hJ : J ≤ H*|Real.log ε|^p') : J*S.ε^(1/4:ℝ) ≤ 1 := by
      rw [hε]
      exact (mul_le_mul_of_nonneg_right hJ (by positivity)).trans hsmall
    have hStage (i : ℕ) (hi : i ≤ m) (k : ℕ) (hk : k ≤ K) := TubeStep.stage_mono (hX k hk) hi
    have hSetting (i : ℕ) (hi : i ≤ m) := CurveStep.setting_mono hS hi
    have hStep' (k : ℕ) (hk : k < K) :=
      And.intro (hStep k hk).1 (hStep k hk).2.1
    have hU₀ : ContDiffOn ℝ ∞ (uncurry u₀) (univ ×ˢ Icc 0 T) := by
      have HF := hS.slow.smooth.sub hNear.smooth
      exact HF.congr (fun z _ ↦ by
        change u₀ z.1 z.2 = S.u z.1 z.2 - (S.u z.1 z.2 - u₀ z.1 z.2)
        abel)
    obtain ⟨a,hLaw⟩ := hChart ε heC hU₀ (fun s ↦ (huInit s).1)
      (ChartForcing.graph_small_mono hu₀ hr₀C) hChart₀ hDef
    let γ₁ (s t : ℝ) := (chartGeometry L b u₀ g₀ lam₀ s t).1
    have hLawC := hLawBounds ε heLaw hLaw
    obtain ⟨hRegExt,hReg⟩ := regular_chain (T := T) hST hA (hStage mS hmS) hα₀ hβ₀ hStep'
      (fun hAk hXk hExt ↦ by
        have H' := hRegular (hϱS.symm ▸ hϱδ.trans hδSd) (hδS.symm ▸ hδSd) hAk
          (hSetting mS hmS) hXk hExt.1 hExt.2.1 hExt.2.2
        exact ⟨⟨H'.1,H'.2.1,H'.2.2.1⟩,H'.2.2.2⟩)
    obtain ⟨_,hU,hRS,hEnergy⟩ := hReg
    obtain ⟨βₐ,hPhase,hCentre,hProfile,hMod,hExterior⟩ :=
      hField hϱS (hδS.symm ▸ hδF) (hA K) hAmax (hSmall hGF) (hSetting mF hmF)
        (hStage mF hmF K le_rfl)
    let D := stageTerminal L b S (X K) βₐ
    obtain ⟨hEmb,hFrame,hTube,hClose⟩ := hCurve hρ₀ (hA K) hAmax (hSmall hGT)
      (hSetting mT hmT) (hStage mT hmT K le_rfl) hu₀ hChart₀
      (by rw [hε]; exact CurveStep.finite_family_mono hNear hmT (fun _ _ ↦ le_rfl)) βₐ
    have hResidual' := hResidual hϱS (hδS.symm ▸ hδR) (hA K) hAmax (hSetting mR hmR)
      (hSmall hGR) (hStage mR hmR K le_rfl)
    have hGrowthB (J : ℝ) (hJ : J ≤ H*|Real.log ε|^p') : J ≤ B*|Real.log ε|^p' :=
      hJ.trans (mul_le_mul_of_nonneg_right hBH (by positivity))
    have hPε : CF*G^qF*ε ≤ 1 := by
      have HH := (mul_le_mul_of_nonneg_right hGF he.1.le).trans hlogSmall
      exact HH.trans ((inv_le_one₀ hell).mpr hLog)
    have hClose' (k : ℕ) (hk : k ≤ n) (t : ℝ) (ht : t ∈ Icc 0 T) (s : ℝ) :
        ‖iteratedDeriv k (fun z ↦ D.Γ z t - γ₁ z t) s‖ ≤ H*|Real.log ε|^p'*ε :=
      by
        have HH := hClose k hk t ht s
        rw [hε] at HH
        exact HH.trans (mul_le_mul_of_nonneg_right hGT he.1.le)
    have hΓsmooth (t : ℝ) (ht : t ∈ Icc 0 T) : ContDiff ℝ ∞ (D.Γ · t) :=
      ModulationTime.space_slice hEmb.smooth ht
    have hγsmooth (t : ℝ) (ht : t ∈ Icc 0 T) : ContDiff ℝ ∞ (γ₁ · t) :=
      ModulationTime.space_slice hLaw.constant_speed.embedded.smooth ht
    have hCurrent : IsTerminalStage L T γ₀ N M B (B*|Real.log ε|^p') ε D := by
      refine
        { bounded := hU
          residual := hε ▸ hRS
          residual_le := ?_
          field_le := ?_
          finite_energy := hEnergy
          embedded := hEmb
          frame := hFrame
          phase := ⟨hPhase.1,fun t ht ↦ (hPhase.2 t ht).1⟩
          curve_le := ?_
          jets_le := fun k hk t ht s ↦ by
            obtain ⟨h₀,h₁,h₂⟩ := terminal_geometry_jets hc hST hcT hTube k (hk.trans hnN) t ht s
            exact ⟨h₀.trans hBΓ,h₁.trans hBΓ,h₂.trans hBΓ⟩
          phase_le := fun k hk hk₁ t ht s ↦ ((hPhase.2 t ht).2 k (hk.trans hnN) hk₁ s).trans (hGrowthB _ hGF)
          centred := hCentre
          profile_le := ?_ }
      · intro t ht
        have HH := (hResidual' t ht).1 0 (Nat.zero_le _)
        change hNorm N (gpResidual S.ε T D.U · t) ≤ CR*G^qR*A K / S.ε^(N+0+2) at HH
        rw [hε,Nat.add_zero] at HH
        refine HH.trans ?_
        refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hGrowthB _ hGR)
          (hA K).le) (by positivity)).trans ?_
        exact residual_power he.1 he₁ hK (by positivity)
      · intro k hk t ht x
        have HH := (hResidual' t ht).2 k hk x
        change ‖iteratedFDeriv ℝ k (D.U · t) x‖ ≤ CR*G^qR / S.ε^k at HH
        rw [hε] at HH
        exact HH.trans (div_le_div_of_nonneg_right (hGrowthB _ hGR) (by positivity))
      · intro t ht s
        have HH₀ := (hClose' 0 (Nat.zero_le _) t ht s).trans hlogSmall
        have HH₁ := (hClose' 1 hn₁ t ht s).trans hlogSmall
        rw [iteratedDeriv_zero] at HH₀
        rw [iteratedDeriv_one] at HH₁
        change ‖deriv ((D.Γ · t) - (γ₁ · t)) s‖ ≤ _ at HH₁
        rw [deriv_sub ((hΓsmooth t ht).differentiable (by simp) _)
          ((hγsmooth t ht).differentiable (by simp) _)] at HH₁
        have hh₀ := norm_add_le (D.Γ s t - γ₁ s t) (γ₁ s t - γ₀ s t)
        have hh₁ := norm_add_le (deriv (D.Γ · t) s - deriv (γ₁ · t) s)
          (deriv (γ₁ · t) s - deriv (γ₀ · t) s)
        rw [sub_add_sub_cancel] at hh₀ hh₁
        have hbl : |Real.log ε|⁻¹ + CLaw*|Real.log ε|⁻¹ ≤ B/|Real.log ε| := by
          calc
            _ = (CLaw+1)*|Real.log ε|⁻¹ := by ring
            _ ≤ B/|Real.log ε| := by
              rw [div_eq_mul_inv]
              exact mul_le_mul_of_nonneg_right hBLaw (inv_nonneg.mpr (abs_nonneg _))
        exact ⟨(hh₀.trans (add_le_add HH₀ (hLawC t ht s).1)).trans hbl,
          (hh₁.trans (add_le_add HH₁ (hLawC t ht s).2)).trans hbl⟩
      · intro k hk t ht s y hy
        have hy' : ‖y‖ < S.R/4 := by
          refine hy.trans_le ?_
          rw [StageSetting.R,hε,hϱS]
          apply (le_div_iff₀ (by norm_num : (0:ℝ) < 4)).mpr
          apply (le_div_iff₀ (show 0 < 4*ε by positivity)).mpr
          nlinarith only [heϱ,hϱ]
        have HH := hProfile k (hk.trans hnN) t ht s y hy'
        change ‖iteratedFDeriv ℝ k (fun z : ℝ × ℝ² ↦
          D.profile S.ε z.1 t z.2 - vortex w z.2) (s,y)‖ ≤ _ at HH
        rw [hε] at HH
        have hP : ‖iteratedFDeriv ℝ k (fun z : ℝ × ℝ² ↦
            D.profile ε z.1 t z.2 - vortex w z.2) (s,y)‖ ≤ 2 :=
          HH.trans ((mul_le_mul hPε (by linarith : 1+‖y‖ ≤ 2) (by positivity) zero_le_one).trans_eq (one_mul _))
        have hV := hVortex k hk s y hy.le
        let f (z : ℝ × ℝ²) := D.profile ε z.1 t z.2
        let g (z : ℝ × ℝ²) := vortex w z.2
        have hf : ContDiff ℝ ∞ f := profile_smooth ht hU hEmb hFrame hPhase.1
        have hg : ContDiff ℝ ∞ g := hw.toGL.contDiff_vortex.comp contDiff_snd
        have HH' := iteratedFDeriv_sub_apply (f := f) (g := g)
          (hf.contDiffAt (x := (s,y)).of_le (by simp : (k : ℕ∞ω) ≤ ∞))
          (hg.contDiffAt (x := (s,y)).of_le (by simp : (k : ℕ∞ω) ≤ ∞))
        change ‖iteratedFDeriv ℝ k f (s,y)‖ ≤ B
        rw [show iteratedFDeriv ℝ k f (s,y) = iteratedFDeriv ℝ k (f-g) (s,y) +
            iteratedFDeriv ℝ k g (s,y) by rw [HH',sub_add_cancel]]
        exact (((norm_add_le ..).trans (add_le_add hP hV)).trans_eq (add_comm _ _)).trans hBV
    obtain ⟨Θ₀,hΘ₀,hSeed₀⟩ := hSeed
    have hLift := hBackground (show S.ε < εB by rwa [hε]) hϱS hδS
      (by rw [hε]; exact hSetting mB hmB) (by rw [hε]; exact hStage mB hmB) hα₀ hβ₀
      (fun k hk ↦ by
        refine ⟨(hStep' k hk).1,(hStep' k hk).2,TerminalBackground.split_order (S := S) ?_ hmB⟩
        rw [hε]
        exact (hStep k hk).2.2.2)
      hΘ₀ (by rw [hε]; exact TubeComparison.field_mono hSeed₀ hmB le_rfl) hU hRegExt.1
    refine ⟨D,γ₁,a,⟨hCurrent,?_,?_,?_,hLaw,?_,?_⟩⟩
    · intro t ht s y hy
      have hy' : ‖y‖ < S.R/4 := by rw [StageSetting.R,hϱS,hε]; convert hy using 1; ring
      have HH (k : ℕ) (hk : k ≤ n) :
          ‖iteratedFDeriv ℝ k (fun z : ℝ × ℝ² ↦
            D.profile ε z.1 t z.2 - vortex w z.2) (s,y)‖ ≤ B*|Real.log ε|^p'*ε*(1+‖y‖) := by
        have H' := hProfile k hk t ht s y hy'
        change ‖iteratedFDeriv ℝ k (fun z : ℝ × ℝ² ↦
          D.profile S.ε z.1 t z.2 - vortex w z.2) (s,y)‖ ≤ _ at H'
        rw [hε] at H'
        exact H'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (hGrowthB _ hGF) he.1.le) (by positivity))
      have hf := profile_smooth ht hU hEmb hFrame hPhase.1 (ε := ε)
      have hd' := (hf.sub (hw.toGL.contDiff_vortex.comp contDiff_snd)).differentiable (by simp) (s,y)
      have hs := hf.comp (PhaseKernel.freezeLeft (J := ℝ²) s).contDiff
      exact (profile_slice_error hd' (hs.differentiable (by simp) y)
        (hw.toGL.contDiff_vortex.differentiable (by simp) y) (HH 0 (Nat.zero_le _)) (HH 1 hn₁)).trans_eq (by ring)
    · intro t ht x
      have HH := hMod t ht x
      change w (Metric.infDist x (range (D.Γ · t))/S.ε)/2 - CF*G^qF*S.ε ≤ ‖D.U x t‖ at HH
      rw [hε] at HH
      exact (sub_le_sub_left (mul_le_mul_of_nonneg_right (hGrowthB _ hGF) he.1.le) _).trans HH
    · intro r hr t ht x hx
      have HH := hExterior r hr t ht x hx
      refine HH.trans ?_
      rw [hε]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hGrowthB _ hGF) he.1.le) (by positivity [hr.1])
    · intro t ht
      have H' := circle_norm_of_jets hL.le ((hΓsmooth t ht).sub (hγsmooth t ht))
        (show 0 ≤ H*|Real.log ε|^p'*ε by positivity) (fun k hk ↦ hClose' k (hk.trans hnN) t ht)
      refine H'.trans ?_
      change BC*(H*|Real.log ε|^p'*ε) ≤ _
      rw [show BC*(H*|Real.log ε|^p'*ε) = (BC*H)*ε*|Real.log ε|^p' by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBComp he.1.le) (by positivity)
    · obtain ⟨F,μ,_,hFT,hFe,hFd,hFV,_,hFF⟩ := hLift
      refine ⟨F,μ,hFT,hFe.trans hε,hFd,?_,hFF⟩
      intro x t _
      change F.V x t = (X K).U (ε • x) t
      simpa only [hε] using hFV x t
  obtain ⟨D,γ₁,a,hConstruct,hFinal⟩ := assemble_family hw hϱ hB hε₀ hPoint
  exact ⟨B,ε₀,p',D,γ₁,a,hε₀,hConstruct,hFinal⟩

end GPFilament
