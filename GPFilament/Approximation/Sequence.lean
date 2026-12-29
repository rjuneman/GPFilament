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
public import GPFilament.Approximation.SequenceAssembly
import GPFilament.Approximation.SequenceSeed
import GPFilament.Approximation.SequenceFirst
import GPFilament.Approximation.SeedCurveScales

/-! # The sequence of approximations of arbitrary order -/

@[expose] public noncomputable section

open Set Function Metric
open scoped ContDiff

namespace GPFilament

open Approximation Approximation.Sequence

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 4500000 in
set_option maxSynthPendingDepth 16 in
/-- A10 (Theorem 3, without variations of the initial curve): the finite sequence of approximations. `D 0` is the first approximation of section 5, `D k` is the approximation `k + 1` of the paper.
All of them vanish on their curves and start from the given curve, they agree with the vortex near the curve up to `ε` times a power of the logarithm, and the last one has any order. -/
theorem approximation_sequence {L T : ℝ} {γ₀ : ℝ → ℝ → ℝ³} (hγ₀ : IsAdmissibleFlow L T γ₀) {w : ℝ → ℝ} (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Ioo 0 r, ∀ (N : ℕ) (M : ℝ), ∃ (K : ℕ) (B ε₀ : ℝ) (p : ℕ) (D : ℕ → ℝ → TerminalStage) (a : ℝ → ℝ → ℝ → ℝ), 0 < K ∧ 0 < ε₀ ∧ IsConstruction L T γ₀ w N M B p ε₀ (D K) ∧
      (∀ ε ∈ Ioo 0 ε₀, SolvesRefinedLaw L T δ ε w γ₀ (D 0 ε).Γ (a ε) ∧
        (∀ j ≤ N, ∀ t ∈ Icc 0 T, ∀ x, ‖iteratedFDeriv ℝ j (gpResidual ε T (D 0 ε).U · t) x‖ ≤ B * |Real.log ε| ^ p * ε ^ 2 / ε ^ j) ∧
        (∀ k ≤ K, ContDiffOn ℝ ∞ (uncurry (D k ε).U) (univ ×ˢ Icc 0 T) ∧ IsConstantSpeedFamily L T (D k ε).Γ ∧ IsOrientedNormalFrame L T (D k ε).Γ (D k ε).e₁ (D k ε).e₂ ∧
          (∀ s, (D k ε).Γ s 0 = γ₀ s 0) ∧ ∀ t ∈ Icc 0 T, (∀ s, (D k ε).U ((D k ε).Γ s t) t = 0) ∧ sobolevNorm L N (fun s ↦ (D k ε).Γ s t - (D 0 ε).Γ s t) ≤ B * ε * |Real.log ε| ^ p) ∧
        ∀ t ∈ Icc 0 T, ∀ x, (D K ε).U x t = 0 ↔ x ∈ range ((D K ε).Γ · t)) ∧
      ∀ R₀ : ℝ, ∃ (C : ℝ) (q : ℕ), ∃ ε₁ ∈ Ioc 0 ε₀, ∀ ε ∈ Ioo 0 ε₁, ∀ t ∈ Icc 0 T, ∀ s,
        (∀ k ≤ K, ‖fderiv ℝ ((D k ε).profile ε s t) 0 - fderiv ℝ (GLSolvability.vortex w) 0‖ ≤ C * ε * |Real.log ε| ^ q) ∧ ∀ j ≤ N, ∀ y : ℝ², ‖y‖ ≤ R₀ →
          (∀ k ≤ K, ‖iteratedFDeriv ℝ j (fun y ↦ (D k ε).profile ε s t y - GLSolvability.vortex w y) y‖ ≤ C * ε * |Real.log ε| ^ q) ∧
          ∀ k < K, ‖iteratedFDeriv ℝ j (fun y ↦ (D (k + 1) ε).profile ε s t y - (D k ε).profile ε s t y) y‖ ≤ C * ε * |Real.log ε| ^ q := by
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
  obtain ⟨rB,hrB,α₀,hαpos,NS,hSeedBounds⟩ := unforced_bounds hT h𝔾 hb hflow
  obtain ⟨rI₁,hrI₁,hFirst⟩ := first_stage hw hT h𝔾 hb hc₀
  let r₁ := min (min (min rI rS) (min rR rC)) (min (min rT rF) rB)
  let r₀ := min r₁ rI₁
  have hr₀ : 0 < r₀ := lt_min (lt_min (lt_min (lt_min hrI hrS) (lt_min hrR hrC))
    (lt_min (lt_min hrT hrF) hrB)) hrI₁
  have ⟨⟨⟨⟨hr₀I,hr₀S⟩,hr₀R,hr₀C⟩,⟨hr₀T,hr₀F⟩,hr₀B⟩,hr₀I₁⟩ :
      (((r₀ ≤ rI ∧ r₀ ≤ rS) ∧ r₀ ≤ rR ∧ r₀ ≤ rC) ∧ (r₀ ≤ rT ∧ r₀ ≤ rF) ∧ r₀ ≤ rB) ∧ r₀ ≤ rI₁ := by
    have H : r₀ ≤ r₁ := min_le_left _ _
    exact ⟨by simpa only [r₁,le_min_iff] using H,min_le_right _ _⟩
  obtain ⟨N₁,ρI,hρI,hInd⟩ := hInd r₀ ⟨hr₀,hr₀I⟩
  obtain ⟨ρB,hρB,hFirst⟩ := hFirst r₀ ⟨hr₀,hr₀I₁⟩ NS
  let ρ₀ := min ρI ρB
  have hρ₀ : 0 < ρ₀ := lt_min hρI hρB
  obtain ⟨dB,hdB,hFirst⟩ := hFirst ρ₀ ⟨hρ₀,min_le_right _ _⟩
  obtain ⟨C₀,dI,hdI,hInd⟩ := hInd ρ₀ ⟨hρ₀,min_le_left _ _⟩
  obtain ⟨dS,hdS,mS,hRegular⟩ := hRegular r₀ ⟨hr₀,hr₀S⟩ N₁ ρ₀ C₀
  obtain ⟨dR,hdR,hResidual⟩ := hResidual r₀ ⟨hr₀,hr₀R⟩ N₁ ρ₀ hρ₀ C₀
  obtain ⟨dF,hdF,hField⟩ := hField r₀ ⟨hr₀,hr₀F⟩ N₁ ρ₀ hρ₀ C₀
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
  obtain ⟨εC,hεC,hChart⟩ := hChart δ hδ
  obtain ⟨εLaw,hεLaw,CLaw,hCLaw,hLawBounds⟩ := refined_curve_cOne hγ₀ hw hδ
  obtain ⟨pFst,qFst,CFst,HFst,eFst,heFst,hHFst,εFst,hεFst,hFirst⟩ := hFirst δ ⟨hδ,hδB⟩ ϱ hϱ'
  obtain ⟨az,rz,haz,hrz,hslope⟩ := core_slope hw
  have hzsmall : 0 < min az (w rz / 2) := lt_min haz (half_pos (hw.pos hrz))
  obtain ⟨αGate,hαGate,hαSmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (SeedCurve.log_abs_tendsto.eventually_ge_atTop (max 1 α₀⁻¹))
  refine ⟨δ,⟨hδ,hδr⟩,?_⟩
  intro N M
  obtain ⟨K,hk⟩ := exists_nat_ge (4*(M+N+4))
  have hK : M+N+4 ≤ (K+5)/4 := by linarith
  let n := max N 1
  have hnN : N ≤ n := le_max_left _ _
  have hn₁ : 1 ≤ n := le_max_right _ _
  obtain ⟨mR,qR,CR,hResidual⟩ := hResidual ϱ ⟨hϱ,hϱδ.trans hδR⟩ N
  obtain ⟨mT,qT,CT,hCurve⟩ := hCurve n
  obtain ⟨mF,qF,CF,hField⟩ := hField ϱ ⟨hϱ,hϱδ.trans hδF⟩ n
  let m := max (max mR mT) (max mF mS)
  have hmR : mR ≤ m := (le_max_left _ _).trans (le_max_left _ _)
  have hmT : mT ≤ m := (le_max_right _ _).trans (le_max_left _ _)
  have hmF : mF ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hmS : mS ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨p,C,εI,hεI,hInd⟩ := hInd δ ⟨hδ,hδI⟩ ϱ hϱ' K m
  let q := max qR (max qT qF)
  let A₀ := |CR| + |CT| + |CF| + 1
  let H := A₀*(max 1 |C|)^q
  let p' := max (p*q) (pFst n 1)
  have hA₀ : 0 ≤ A₀ := by dsimp [A₀]; positivity
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hCR : CR ≤ A₀ := by dsimp only [A₀]; linarith [le_abs_self CR,abs_nonneg CT,abs_nonneg CF]
  have hCT : CT ≤ A₀ := by dsimp only [A₀]; linarith [le_abs_self CT,abs_nonneg CR,abs_nonneg CF]
  have hCF : CF ≤ A₀ := by dsimp only [A₀]; linarith [le_abs_self CF,abs_nonneg CR,abs_nonneg CT]
  obtain ⟨η,hη,hGate⟩ := log_reserve H hH p'
  obtain ⟨BW,hBW,hVortex⟩ := vortex_jet_bound hw N
  let BJ := CurveStep.orderBound MΓ n
  let BC := √(N+1:ℝ)*√L
  let B := H + BC*H + (CLaw+1) + BJ + (BW+2) + max 0 (CFst n 1)
  have hBJ : 0 ≤ BJ := CurveStep.orderBound_nonneg _ _
  have hBC : 0 ≤ BC*H := by unfold BC; positivity
  have hBextra : 0 ≤ max 0 (CFst n 1) := le_max_left _ _
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hBH : H ≤ B := by dsimp only [B]; linarith
  have hBΓ : BJ ≤ B := by dsimp only [B]; linarith
  have hBLaw : CLaw+1 ≤ B := by dsimp only [B]; linarith
  have hBV : BW+2 ≤ B := by dsimp only [B]; linarith
  have hBComp : BC*H ≤ B := by dsimp only [B]; linarith
  have hBFst : CFst n 1 ≤ B := (le_max_right _ _).trans (le_add_of_nonneg_left (by positivity))
  obtain ⟨ez,hez,hzGate⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((SeedCurve.epsilon_powlog_tendsto (H*(1+rz)) p').eventually_lt_const hzsmall)
  let ε₀ := min (min εI εC) (min (min εFst εLaw)
    (min (min η (ϱ/(32*(1+rz)))) (min ez (min αGate (eFst n 1)))))
  have hε₀ : 0 < ε₀ := lt_min (lt_min hεI hεC) (lt_min (lt_min hεFst hεLaw)
    (lt_min (lt_min hη (by positivity)) (lt_min hez (lt_min hαGate (heFst n 1)))))
  let E (R₀ : ℝ) := min (eFst n (max 1 R₀+1)) (ϱ/(32*(1+(max 1 R₀+1))))
  let Cprof (R₀ : ℝ) := HFst n (max 1 R₀+1) + H*(1+max 1 R₀)
  let Qprof (R₀ : ℝ) := max (qFst n (max 1 R₀+1)) p'
  apply assemble hw hϱ (K := K+1) (by omega) hB (p := p') (C := Cprof) (q := Qprof) (e := E)
    (fun R₀ ↦ lt_min (heFst _ _) (by positivity)) hε₀
  intro ε he
  have ⟨⟨heI,heC⟩,⟨heF,heL⟩,⟨heη,heRad⟩,hez',heα,heFst'⟩ :
      (ε < εI ∧ ε < εC) ∧ (ε < εFst ∧ ε < εLaw) ∧
        (ε < η ∧ ε < ϱ/(32*(1+rz))) ∧ ε < ez ∧ ε < αGate ∧ ε < eFst n 1 := by
    simpa only [ε₀,lt_min_iff] using he.2
  have hepos := he.1
  have heϱ : ε < ϱ/4 := heRad.trans_le (div_le_div_of_nonneg_left hϱ.le (by norm_num)
    (by linarith))
  have hradius {u : ℝ} (hu : 0 ≤ u) (h : ε < ϱ/(32*(1+u))) : u < 5*ϱ/(16*ε) := by
    have H := (lt_div_iff₀ (show 0 < 32*(1+u) by positivity)).mp h
    apply (lt_div_iff₀ (by positivity)).mpr
    nlinarith only [H,hepos,hu,mul_nonneg hepos.le hu]

  obtain ⟨S,X,u₀,g₀,lam₀,hε,hϱS,hδS,hS,hX,hα₀,hβ₀,hStep,_,huInit,hu₀,hChart₀,hDef,hNear⟩ :=
    hInd ε ⟨hepos,heI⟩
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
  have hAmax (k : ℕ) : A k ≤ S.ε^(5/4:ℝ) := by
    rw [hε]
    have HH : (5/4:ℝ) ≤ (k+5)/4 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact Real.rpow_le_rpow_of_exponent_ge he.1 he₁ HH
  obtain ⟨hsmall,hlogSmall⟩ := hGate ⟨hepos,heη⟩ he₁ hLog
  have hGrowth (J : ℝ) (hJ : J ≤ A₀) (i : ℕ) (hi : i ≤ q) :
      J*G^i ≤ H*|Real.log ε|^p' :=
    (log_growth hG rfl hJ hA₀ hi).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hLog (le_max_left _ _)) hH)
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
  obtain ⟨a,hLaw⟩ := hChart ε ⟨hepos,heC⟩ hU₀ (fun s ↦ (huInit s).1)
    (ChartForcing.graph_small_mono hu₀ hr₀C) hChart₀ hDef
  let γ₁ (s t : ℝ) := (chartGeometry L b u₀ g₀ lam₀ s t).1
  have hLawC := hLawBounds ε ⟨hepos,heL⟩ hLaw
  obtain ⟨_,hReg⟩ := regular_chain (T := T) hST hA (hStage mS hmS) hα₀ hβ₀ hStep'
    (fun hAk hXk hExt ↦ by
      have H' := hRegular (hϱS.symm ▸ hϱδ.trans hδSd) (hδS.symm ▸ hδSd) hAk
        (hSetting mS hmS) hXk hExt.1 hExt.2.1 hExt.2.2
      exact ⟨⟨H'.1,H'.2.1,H'.2.2.1⟩,H'.2.2.2⟩)
  obtain ⟨_,hU,hRS,hEnergy⟩ := hReg
  have hSeedα (hh : 1 ≤ |Real.log ε|) : |Real.log ε|⁻¹ ≤ α₀ := by
    have h := hαSmall ⟨hepos,heα⟩
    exact (inv_le_comm₀ (zero_lt_one.trans_le hh) hαpos).mpr ((le_max_right _ _).trans h)
  have hcε : |coreConstant w (δ/ε)| ≤ c₀ := hc₀ _ ((le_div_iff₀ hepos).mpr (by
    linarith [heϱ,hϱδ]))
  have hSeedJ := hSeedBounds (inv_pos.mpr hell) (hSeedα hLog) hcε hU₀
    (ChartForcing.graph_small_mono hu₀ hr₀B) (fun s ↦ (huInit s).1) hDef
  obtain ⟨D₀,hD₀Γ,hD₀speed,hD₀frame,hD₀smooth,hD₀phase,hD₀centre,hD₀res,hD₀prof⟩ :=
    hFirst ε ⟨hepos,heF⟩ hu₀ hChart₀ hSeedJ hDef
  have hEveryField (k : ℕ) (hk : k ≤ K) := hField hϱS (hδS.symm ▸ hδF)
    (hA k) (hAmax k) (hSmall hGF) (hSetting mF hmF) (hStage mF hmF k hk)
  choose β hFields using hEveryField
  let DS (k : ℕ) (hk : k ≤ K) := stageTerminal L b S (X k) (β k hk)
  let Seq : ℕ → TerminalStage := fun
    | 0 => D₀
    | k+1 => if hk : k ≤ K then DS k hk else D₀
  have hSeq (k : ℕ) (hk : k ≤ K) : Seq (k+1) = DS k hk := by
    simp only [Seq,dite_eq_left hk]
  have hGeom (k : ℕ) (hk : k ≤ K) := hCurve hρ₀ (hA k) (hAmax k) (hSmall hGT)
    (hSetting mT hmT) (hStage mT hmT k hk) hu₀ hChart₀
    (by rw [hε]; exact CurveStep.finite_family_mono hNear hmT (fun _ _ ↦ le_rfl)) (β k hk)
  let D := DS K le_rfl
  obtain ⟨hPhase,hCentre,hProfile,hMod,hExterior⟩ := hFields K le_rfl
  obtain ⟨hEmb,hFrame,hTube,hClose⟩ := hGeom K le_rfl
  have hResidual' := hResidual hϱS (hδS.symm ▸ hδR) (hA K) (hAmax K) (hSetting mR hmR)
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
  have hMod' (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ³) :
      w (infDist x (range (D.Γ · t))/ε)/2 - H*|Real.log ε|^p'*ε ≤ ‖D.U x t‖ := by
    have HH := hMod t ht x
    change w (infDist x (range (D.Γ · t))/S.ε)/2 - CF*G^qF*S.ε ≤ ‖D.U x t‖ at HH
    rw [hε] at HH
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_right hGF hepos.le) _).trans HH
  have hSmooth (k : ℕ) (hk : k ≤ K) :
      ContDiffOn ℝ ∞ (uncurry (DS k hk).U) (univ ×ˢ Icc 0 T) :=
    hcT ▸ (hX k hk).field.1.1
  have hPS (k : ℕ) (hk : k ≤ K) (t : ℝ) (ht : t ∈ Icc 0 T) :
      ContDiff ℝ ∞ (fun z : ℝ × ℝ² ↦ (DS k hk).profile ε z.1 t z.2) := by
    have hg := hGeom k hk
    have hP := (hFields k hk).1.1
    exact smooth_profile ht (hSmooth k hk) hg.1 hg.2.1 hP
  have hNormal (k : ℕ) (hk : k ≤ K) (j : ℕ) (hj : j ≤ n) (t : ℝ) (ht : t ∈ Icc 0 T)
      (s : ℝ) (y : ℝ²) (hy : ‖y‖ < 5*ϱ/(16*ε)) :
      ‖iteratedFDeriv ℝ j (fun z ↦ (DS k hk).profile ε s t z - GLSolvability.vortex w z) y‖ ≤
        H*|Real.log ε|^p'*ε*(1+‖y‖) := by
    have hy' : ‖y‖ < S.R/4 := by rw [StageSetting.R,hϱS,hε]; convert hy using 1; ring
    have H' := (hFields k hk).2.2.1 j hj t ht s y hy'
    change ‖iteratedFDeriv ℝ j (fun z : ℝ × ℝ² ↦
      (DS k hk).profile S.ε z.1 t z.2 - vortex w z.2) (s,y)‖ ≤ _ at H'
    rw [hε] at H'
    rw [← vortex_eq w]
    exact (normal_jet ((hPS k hk t ht).sub (hw.toGL.contDiff_vortex.comp contDiff_snd))
      j s y).trans (H'.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hGF hepos.le) (by positivity)))
  have hTerm : TerminalBounds L T ϱ γ₀ w N M B p' ε D := by
    refine ⟨hCurrent,?_,?_,?_⟩
    · intro t ht s y hy
      have h₀ := hNormal K le_rfl 0 (Nat.zero_le _) t ht s y hy
      have h₁ := hNormal K le_rfl 1 hn₁ t ht s y hy
      let f := D.profile ε s t - GLSolvability.vortex w
      change ‖iteratedFDeriv ℝ 0 f y‖ ≤ _ at h₀
      change ‖iteratedFDeriv ℝ 1 f y‖ ≤ _ at h₁
      rw [norm_iteratedFDeriv_zero] at h₀
      have hSlice : ContDiff ℝ ∞ (D.profile ε s t) :=
        (hPS K le_rfl t ht).comp (PhaseKernel.freezeLeft (J := ℝ²) s).contDiff
      rw [norm_iteratedFDeriv_one,show fderiv ℝ f y = _ from
        fderiv_sub (hSlice.differentiable (by simp) y) (hw.toGL.contDiff_vortex.differentiable (by simp) y)] at h₁
      rw [vortex_eq]
      exact (add_le_add h₀ h₁).trans (by
        have h := mul_le_mul_of_nonneg_right hBH (show 0 ≤ |Real.log ε|^p'*ε*(1+‖y‖) by positivity)
        nlinarith only [h])
    · intro t ht x
      exact (sub_le_sub_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBH (by positivity)) hepos.le) _).trans (hMod' t ht x)
    · intro r hr t ht x hx
      have HH := hExterior r hr t ht x hx
      refine HH.trans ?_
      rw [hε]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hGrowthB _ hGF) he.1.le) (by positivity [hr.1])
  have hInit (k : ℕ) (hk : k ≤ K) (s : ℝ) : (DS k hk).Γ s 0 = γ₀ s 0 := by
    have hBack := (hb 0 ⟨le_rfl,zero_le_one⟩ 0 (by simpa using (abs_nonneg _).trans (hc₀ 1 le_rfl))).slice
      0 ⟨le_rfl,hT.le⟩
    rw [initial_stage h𝔾 hBack.1 hBack.2 (hX k hk).chart.2 hST.le
      (fun x ↦ ((hX k hk).start x).trans (huInit x).2), hbc]
  have hSmooth₀ (t : ℝ) (ht : t ∈ Icc 0 T) (s : ℝ) :
      ContDiff ℝ ∞ (D₀.profile ε s t) := by
    exact (smooth_profile ht hD₀smooth hD₀speed.embedded hD₀frame hD₀phase).comp
      (PhaseKernel.freezeLeft (J := ℝ²) s).contDiff
  refine ⟨Seq,a,⟨?_,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [hSeq K le_rfl]
    exact hTerm
  · simpa only [Seq,hD₀Γ] using hLaw
  · intro j hj t ht x
    have H' := hD₀res n 1 heFst' j (hj.trans hnN) t ht x
    exact H'.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul (hBFst) (pow_le_pow_right₀ hLog (le_max_right _ _)) (by positivity) hB)
      (sq_nonneg _)) (by positivity))
  · intro k hk
    cases k with
    | zero =>
      refine ⟨hD₀smooth,hD₀speed,hD₀frame,?_,fun t ht ↦ ⟨hD₀centre t ht,?_⟩⟩
      · simpa only [Seq,hD₀Γ] using hLaw.initial
      · have hZero : sobolevNorm L N (0 : ℝ → ℝ³) = 0 := by simp [sobolevNorm,iteratedDeriv_const_zero]
        simp only [Seq,sub_self]
        change sobolevNorm L N (0 : ℝ → ℝ³) ≤ _
        rw [hZero]
        positivity
    | succ k =>
      have hk' : k ≤ K := by omega
      rw [hSeq k hk']
      obtain ⟨hEmb,hFrame,hTube,hClose⟩ := hGeom k hk'
      refine ⟨hSmooth k hk',constant_speed hc hcT hEmb hTube,hFrame,hInit k hk',fun t ht ↦
        ⟨(hFields k hk').2.1 t ht,?_⟩⟩
      have H' := circle_norm_of_jets hL.le (((ModulationTime.space_slice hEmb.smooth ht)).sub (hγsmooth t ht))
        (show 0 ≤ H*|Real.log ε|^p'*ε by positivity) (fun j hj s ↦ by
          have HH := hClose j (hj.trans hnN) t ht s
          rw [hε] at HH
          exact HH.trans (mul_le_mul_of_nonneg_right hGT hepos.le))
      simp only [Seq,hD₀Γ]
      refine H'.trans ?_
      change BC*(H*|Real.log ε|^p'*ε) ≤ _
      rw [show BC*(H*|Real.log ε|^p'*ε) = (BC*H)*ε*|Real.log ε|^p' by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBComp hepos.le) (by positivity)
  · rw [hSeq K le_rfl]
    let J := H*|Real.log ε|^p'*ε*(1+rz)
    have hJ : J < min az (w rz/2) := by
      have H' : H*(1+rz)*|Real.log ε|^p'*ε < min az (w rz/2) := hzGate ⟨hepos,hez'⟩
      rwa [show J = H*(1+rz)*|Real.log ε|^p'*ε by dsimp only [J]; ring]
    have hframes (t : ℝ) (ht : t ∈ Icc 0 T) :
        IsFramedCurve ((X K).lam (t/S.c)) (D.Γ · t) (D.e₁ · t) (D.e₂ · t) := by
      have H' := hTube.framed (t/S.c) (ModulationTime.div_mem hc hcT ht)
      rwa [mul_div_cancel₀ _ hc.ne'] at H'
    apply terminal_zeros hw hL hepos hrz haz hslope (hJ.trans_le (min_le_left _ _))
      (hJ.trans_le (min_le_right _ _)) hframes hEmb.periodic hCentre
    · intro t ht x
      refine (sub_le_sub_left ?_ _).trans (hMod' t ht x)
      exact le_mul_of_one_le_right (by positivity) (by linarith)
    · intro t ht s
      exact (hPS K le_rfl t ht).comp (PhaseKernel.freezeLeft (J := ℝ²) s).contDiff
    · intro t ht s y hy
      have hSlice : ContDiff ℝ ∞ (D.profile ε s t) :=
        (hPS K le_rfl t ht).comp (PhaseKernel.freezeLeft (J := ℝ²) s).contDiff
      have hy' := mem_ball_zero_iff.mp hy
      have h := hNormal K le_rfl 1 hn₁ t ht s y (hy'.trans (hradius hrz.le heRad))
      change ‖iteratedFDeriv ℝ 1 ((D.profile ε s t) - GLSolvability.vortex w) y‖ ≤ _ at h
      rw [norm_iteratedFDeriv_one,fderiv_sub
        (hSlice.differentiable (by simp) y)
        (hw.toGL.contDiff_vortex.differentiable (by simp) y)] at h
      exact h.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  · intro R₀ he' t ht s k hk j hj y hy
    let R₁ := max 1 R₀ + 1
    have hCP : 0 ≤ Cprof R₀ := add_nonneg (hHFst n R₁) (by positivity)
    have hR₁ : 0 < R₁ := by dsimp only [R₁]; linarith [le_max_left 1 R₀]
    have hR₁' : max 1 R₁ = R₁ := max_eq_right (by dsimp only [R₁]; linarith [le_max_left 1 R₀])
    have he₁' : ε < eFst n R₁ := he'.trans_le (min_le_left _ _)
    have hRad : R₁ < 5*ϱ/(16*ε) := hradius hR₁.le (he'.trans_le (min_le_right _ _))
    have hRad' : max 1 R₁ ≤ 7/16*(5*ϱ/(4*ε)) := by
      rw [hR₁']
      refine hRad.le.trans ?_
      rw [show (7:ℝ)/16*(5*ϱ/(4*ε)) = (7/4)*(5*ϱ/(16*ε)) by field_simp [hepos.ne']]
      exact le_mul_of_one_le_left (by positivity) (by norm_num)
    cases k with
    | zero =>
      have hJ := hD₀prof n R₁ he₁' hRad' t ht s
      have hyb : y ∈ ball (0:ℝ²) (max 1 R₁) := mem_ball_zero_iff.mpr (hy.trans_lt (by rw [hR₁']; dsimp [R₁]; linarith))
      have H' := hJ.bound j hj y hyb
      rw [iteratedFDerivWithin_of_isOpen j isOpen_ball hyb] at H'
      refine H'.trans ?_
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hepos.le)
        (pow_le_pow_right₀ hLog (le_max_left _ _)) (by positivity) (mul_nonneg hCP hepos.le)
    | succ k =>
      have hk' : k ≤ K := by omega
      rw [hSeq k hk']
      refine (hNormal k hk' j hj t ht s y (hy.trans_lt ((by dsimp [R₁]; linarith : max 1 R₀ < R₁).trans hRad))).trans ?_
      calc
        _ ≤ H*|Real.log ε|^p'*ε*(1+max 1 R₀) := by gcongr
        _ = (H*(1+max 1 R₀))*ε*|Real.log ε|^p' := by ring
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hHFst n R₁)) hepos.le)
          (pow_le_pow_right₀ hLog (le_max_right _ _)) (by positivity) (mul_nonneg hCP hepos.le)
  · intro t ht s k hk
    cases k with
    | zero => exact hSmooth₀ t ht s
    | succ k =>
      have hk' : k ≤ K := by omega
      rw [hSeq k hk']
      exact (hPS k hk' t ht).comp (PhaseKernel.freezeLeft (J := ℝ²) s).contDiff

end GPFilament
