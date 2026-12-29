/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TubeBackground
public import GPFilament.Approximation.StageData
import GPFilament.Linear.TerminalOuterLocal
import GPFilament.Linear.TerminalOuterBiot
import GPFilament.Linear.StageSlow
import GPFilament.Linear.AmplitudeTime
import GPFilament.Linear.TerminalTubeScales
import GPFilament.Approximation.StageResidualGeometry
import GPFilament.Approximation.TubeStepStage
import GPFilament.Approximation.CurveStepBounds
import GPFilament.Approximation.ModulationTime

/-! # The amplitude, spatial phase and phase rate of the terminal field outside the tube -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament

open TerminalOuter PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Slab" T => Set.prod (univ : Set ℝ³) (Icc (0 : ℝ) T)

set_option maxHeartbeats 4000000 in
set_option maxSynthPendingDepth 12 in
/-- L6: the field of the last stage outside its tube. -/
theorem terminal_outer {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀) {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T₀ R 𝔞 δ 𝔠 b) (hc₀ : ∀ r ≥ 1, |coreConstant w r| ≤ c₀) :
    ∃ r₁ > 0, ∀ r₀ ∈ Ioc 0 r₁, ∀ N : ℕ → ℝ, ∃ ρₘ > 0, ∀ ρ₀ ∈ Ioc 0 ρₘ, ∀ C₀ : ℕ → ℝ, ∃ d₀ > 0, ∀ δ ∈ Ioc 0 d₀, ∀ ϱ ∈ Ioc 0 (4 / 5 * δ), ∃ 𝒦 : ℝ, ∀ K : ℕ, ∃ m : ℕ, ∀ (p : ℕ) (C : ℝ), ∃ ε₀ > 0,
      ∀ {S : StageSetting} {X : ℕ → StageData},
        let G : ℝ := C * |Real.log S.ε| ^ p
        let A : ℕ → ℝ := fun k ↦ S.ε ^ ((k + 5) / 4 : ℝ)
        S.ε < ε₀ → S.ϱ = ϱ → S.δ = δ → IsStageSetting L T₀ r₀ ρ₁ N b m G S → (∀ k ≤ K, IsStage hw L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m G (A k) (X k)) → (X 0).α = 0 → (X 0).β = 0 →
        (∀ k < K, (X (k + 1)).α = (X k).α + (X k).a ∧ (X (k + 1)).β = (X k).β + (X k).b) →
          ∀ (Θ : ℝ → ℝ² → ℝ → ℝ) (v : ℝ → ℝ² → ℝ → ℂ) (Y : ℝ³ → ℝ → ℝ³) (θ : ℝ³ → ℝ → ℝ), ∀ t ∈ Icc 0 T₀, IsOuterBackground 𝒦
            ⟨L, T₀, S.ε, ϱ / 8, 4, fun s t ↦ (stageGeometry L b S (X K) s (t / S.c)).1, fun s t ↦ (stageGeometry L b S (X K) s (t / S.c)).2.1,
            fun s t ↦ (stageGeometry L b S (X K) s (t / S.c)).2.2, Θ, v, fun x t ↦ (X K).U (S.ε • x) t, Y, θ⟩ t := by
  classical
  have hL : 0 < L := Fact.out
  obtain ⟨rG,hrG,m₀,hm₀,hGeometry⟩ := StageResidual.geometry (w := w) hT₀ h𝔾 hb hc₀
  obtain ⟨rS,hrS,hSlow⟩ := stage_slow hw hT₀ h𝔾 hb hc₀
  refine ⟨min rG rS,lt_min hrG hrS,?_⟩
  intro r₀ hr₀ N
  obtain ⟨M,hM,hGeometry⟩ := hGeometry N
  obtain ⟨ρₘ,hρₘ,hSlow⟩ := hSlow r₀ ⟨hr₀.1,hr₀.2.trans (min_le_right _ _)⟩ N
  refine ⟨ρₘ,hρₘ,?_⟩
  intro ρ₀ hρ₀ C₀
  obtain ⟨J,hSlow⟩ := hSlow ρ₀ hρ₀ C₀
  obtain ⟨mS,pS,CS,hSlow⟩ := hSlow 2
  let B₀ := max 0 (J 2)
  have hB₀ : 0 ≤ B₀ := le_max_left _ _
  refine ⟨1/2,by norm_num,?_⟩
  intro δ hδ ϱ hϱ
  obtain ⟨P,hP,hBiot⟩ := biot_mixed hL (half_pos hϱ.1) (show 0 ≤ 4*B₀ by positivity)
  refine ⟨P+1,?_⟩
  intro K
  let m := max (max mS 17) 4
  have hmS : mS ≤ m := (le_max_left _ _).trans (le_max_left _ _)
  have hmG : 7+10 ≤ m := (le_max_right mS 17).trans (le_max_left _ _)
  have hm₄ : 4 ≤ m := le_max_right _ _
  refine ⟨m,?_⟩
  intro p C
  choose Cβ hAmp using fun i : ℕ ↦ amplitude_time K i 0
  let F := ∑ i ∈ Finset.range 3, |Cβ i|
  have hF : 0 ≤ F := Finset.sum_nonneg fun i _ ↦ abs_nonneg (Cβ i)
  have hβC (i : ℕ) (hi : i ≤ 2) : Cβ i ≤ F :=
    (le_abs_self _).trans (Finset.single_le_sum (fun j _ ↦ abs_nonneg (Cβ j))
      (Finset.mem_range.mpr (by omega)))
  let e := max 1 pS
  let D := 20+32*M 0+|CS|+F
  have hD₀ : 0 ≤ (32:ℝ)*M 0 := by positivity [hM 0]
  have hD₂₀ : 20 ≤ D := by dsimp [D]; linarith [abs_nonneg CS]
  have hD₃₂ : 32*M 0 ≤ D := by dsimp [D]; linarith [abs_nonneg CS]
  have hDCS : CS ≤ D := by dsimp [D]; linarith [le_abs_self CS]
  have hDF : F ≤ D := by dsimp [D]; linarith [abs_nonneg CS]
  obtain ⟨ε₀,hε₀,hSmall⟩ := TerminalTube.pow_log_small (a := 1/8) (by norm_num)
    (D*C^e) (p*e) (b := 1) zero_lt_one
  refine ⟨ε₀,hε₀,?_⟩
  intro S X G A hε hϱS hδS hS hX _hα₀ hβ₀ hStep Θ v Y θ t ht
  obtain ⟨he,he₃,hT,hcT,_,_⟩ := hS.scale
  have he₁ : S.ε ≤ 1 := he₃.trans (by norm_num)
  have hg := hS.logs.1
  have hg₀ := zero_le_one.trans hg
  have hGate₈ : D*G^e*S.ε^(1/8:ℝ) ≤ 1 := by
    change D*(C*|Real.log S.ε|^p)^e*S.ε^(1/8:ℝ) ≤ 1
    rw [mul_pow,← pow_mul,← mul_assoc]
    exact hSmall S.ε ⟨he,hε⟩
  have hDpos : 0 ≤ D := by linarith
  have hGate₄ : D*G^e*S.ε^(1/4:ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge he he₁ (by norm_num))
      (by positivity : 0 ≤ D*G^e)).trans hGate₈
  have hGateS : CS*G^pS*S.ε^(1/4:ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul hDCS (pow_le_pow_right₀ hg (le_max_right _ _))
      (pow_nonneg hg₀ _) (by positivity : 0 ≤ D)) (Real.rpow_nonneg he.le _)).trans hGate₄
  have hGpow : G ≤ G^e := by
    nth_rw 1 [← pow_one G]
    exact pow_le_pow_right₀ hg (le_max_left _ _)
  have hGateβ : F*G*S.ε^(1/8:ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul hDF hGpow hg₀ (by positivity : 0 ≤ D))
      (Real.rpow_nonneg he.le _)).trans hGate₈
  have hGateα : 2*G*S.ε^(1/4:ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul (by linarith : 2 ≤ D) hGpow hg₀
      (by positivity : 0 ≤ D)) (Real.rpow_nonneg he.le _)).trans hGate₄
  obtain ⟨hc,_,hInv⟩ := TerminalTube.fast_time_cost hS
  have hτ {τ : ℝ} (hτ' : τ ∈ Icc 0 T₀) := ModulationTime.div_mem hc hcT hτ'
  let X' := X K
  have hLast := hX K le_rfl
  have hLastG := TubeStep.stage_mono hLast hmG
  obtain ⟨Φ,βₐ,hPhase,_⟩ := hLastG.tube
  obtain ⟨hΓ,hγ,_,hNear⟩ := hGeometry (n := 7) (hr₀.2.trans (min_le_left _ _)) hρ₀.1 le_rfl
    (CurveStep.setting_mono hS hmG) hLastG.toIsStageBase hPhase
  obtain ⟨_,_,hClose,_⟩ := StageResidual.stage_scales hS (by simpa only [hδS] using hδ.2) (le_max_left _ _)
    hD₂₀ (hM 0) hD₃₂ hGate₄
  let Γ (s t : ℝ) := (chartGeometry L b S.u S.gᵤ S.lamᵤ s t).1
  let γf (s τ : ℝ) := (stageGeometry L b S X' s τ).1
  let γ (s t : ℝ) := γf s (t/S.c)
  let a (x : ℝ³) (t : ℝ) := X'.α x (t/S.c)
  let B (x : ℝ³) (t : ℝ) := X'.β x (t/S.c)
  let data : FilamentData :=
    ⟨L,T₀,S.ε,ϱ/8,4,γ,fun s t ↦ (stageGeometry L b S X' s (t/S.c)).2.1,
      fun s t ↦ (stageGeometry L b S X' s (t/S.c)).2.2,Θ,v,fun x t ↦ X'.U (S.ε • x) t,Y,θ⟩
  have hγs : ContDiffOn ℝ ∞ (uncurry γ) (univ ×ˢ Icc 0 T₀) :=
    ModulationTime.smooth_div hc hcT hγ.curve.smooth
  have hγp (t : ℝ) (ht : t ∈ Icc 0 T₀) : Periodic (γ · t) L :=
    (hγ.periodic _ (hτ ht)).1
  have hΓp (t : ℝ) (ht : t ∈ Icc 0 T₀) : Periodic (Γ · t) L := (hΓ.periodic t ht).1
  have hTime (t : ℝ) : S.c*(t/S.c) = t := mul_div_cancel₀ _ hc.ne'
  have hNear' (s t : ℝ) (ht : t ∈ Icc 0 T₀) : ‖γ s t-Γ s t‖ ≤ ϱ/32 := by
    have H := (hNear s (t/S.c) (hτ ht)).trans hClose
    simpa only [hTime,hϱS] using H
  have hSlow' := (hSlow (CurveStep.setting_mono hS hmS) hGateS (TubeStep.stage_mono hLast hmS)).1
  have hCurve : JetBound 2 (univ ×ˢ Icc 0 T₀) (uncurry γ) (4*B₀) :=
    curve_jet hT₀ hB₀ hγs (fun k hk q hq s t ht ↦
      (hSlow' γ (mem_insert _ _) k hk q hq s t ht).trans (le_max_right _ _))
  obtain ⟨hBS,hBV,hRate⟩ := hBiot hT₀ hCurve
  have hα := hLast.outer.1.1
  have hαs := ModulationTime.smooth_div hc hcT hα
  have hβs := ModulationTime.smooth_div hc hcT hLast.outer.1.2
  let Q := S.ε^(5/4:ℝ)*G
  have hQ₀ : 0 ≤ Q := by positivity
  have hQ : Q = S.ε*(G*S.ε^(1/4:ℝ)) := by
    unfold Q
    rw [show (5/4:ℝ) = 1+1/4 by norm_num,Real.rpow_add he,Real.rpow_one]
    ring
  have hQ₁ : Q ≤ 1 := by
    rw [hQ]
    have H : G*S.ε^(1/4:ℝ) ≤ 1 := by nlinarith only [hGateα,Real.rpow_nonneg he.le (1/4:ℝ),hg₀]
    exact (mul_le_of_le_one_right he.le H).trans he₁
  have hQc : S.c⁻¹*Q ≤ 1 := by
    rw [hQ]
    calc
      _ ≤ (2*S.ε⁻¹)*(S.ε*(G*S.ε^(1/4:ℝ))) :=
        mul_le_mul_of_nonneg_right hInv (by positivity)
      _ = 2*G*S.ε^(1/4:ℝ) := by
        rw [show (2*S.ε⁻¹)*(S.ε*(G*S.ε^(1/4:ℝ))) =
          2*(S.ε⁻¹*S.ε)*G*S.ε^(1/4:ℝ) by ring,inv_mul_cancel₀ he.ne',mul_one]
      _ ≤ 1 := hGateα
  obtain ⟨hAlpha,hAlphaRate⟩ := alpha_model hT₀ hT hc hcT hα hQ₀ hQ₁ hQc
    (fun i hi hi' z hz ↦ hLast.outer.2 i hi (hi'.trans (by omega)) z hz)
  have hBeta (i : ℕ) (hi : i ≤ 2) (q : ℕ) (hq : q ≤ 2) (t : ℝ) (ht : t ∈ Icc 0 T₀) (x : ℝ³) :
      ‖iteratedFDeriv ℝ i (fun x ↦ iteratedDerivWithin q (B x) (Icc 0 T₀) t) x‖ ≤
        S.ε^(amplitudePower q) := by
    have H := (hAmp i hw (by omega) hS hX hβ₀ (fun k hk ↦ (hStep k hk).2) K le_rfl).1 t ht x
    have hβGate := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hβC i hi) hg₀)
      (Real.rpow_nonneg he.le (1/8:ℝ))).trans hGateβ
    have hMargin (a : ℝ) :
        Cβ i*G*S.ε^(a+1/8) ≤ S.ε^a := by
      rw [Real.rpow_add he,show Cβ i*G*(S.ε^a*S.ε^(1/8:ℝ)) =
        (Cβ i*G*S.ε^(1/8:ℝ))*S.ε^a by ring]
      exact mul_le_of_le_one_left (Real.rpow_nonneg he.le _) hβGate
    interval_cases q
    · simpa only [iteratedDerivWithin_zero] using H.1.trans
        (by convert hMargin (15/8) using 1 <;> norm_num [amplitudePower,Real.rpow_two])
    · simpa only [iteratedDerivWithin_one] using H.2.1.trans
        (by convert hMargin (9/8) using 1 <;> norm_num [amplitudePower])
    · exact H.2.2.trans (by convert hMargin (1/8) using 1 <;> norm_num [amplitudePower])
  have hExterior (x : ℝ³) (t : ℝ) (ht : t ∈ Icc 0 T₀) (hx : ∀ s, 2/3*ϱ ≤ ‖x-Γ s t‖) :
      X'.U x t = loopPhase L (γ · t) x * Complex.exp (TerminalOuter.exponent a B x t) := by
    have H := (hLast.wave.1 x (t/S.c) (hτ ht) (fun s ↦ by
      change 2/3*S.ϱ ≤ ‖x-Γ s (S.c*(t/S.c))‖
      simpa only [hTime,hϱS] using hx s)).2
    change X'.U x (S.c*(t/S.c)) = loopPhase L (γ · t) x * Complex.exp (TerminalOuter.exponent a B x t) at H
    rwa [hTime] at H
  exact exterior_transfer (B := data) hL hT₀ he he₁ hϱ.1 rfl rfl
    hΓ.curve.smooth hΓp hγs hγp hNear' hαs hβs hExterior ht
    (fun i hi q hq ↦ modulus_model hT₀ he hβs hBeta i hi q hq t ht)
    (fun u i hi q hq ↦ slope_model hT₀ he hBS hαs hBV hAlpha u i hi q hq t ht)
    (fun x ↦ (abs_add_le ..).trans (add_le_add (hRate t ht x) (hAlphaRate t ht x)))

end GPFilament
