/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TubeBackground
public import GPFilament.Approximation.EllipticSplit
public import GPFilament.Approximation.StageData
import GPFilament.Linear.TerminalTubeAssemble
import GPFilament.Linear.TerminalTubePhaseStage
import GPFilament.Linear.TerminalTubeCoreAssemble
import GPFilament.Linear.TerminalTubeFirstSmooth
import GPFilament.Approximation.InnerFieldCorrectionBounds
import GPFilament.Linear.TerminalTubeFrameCoefficients
import GPFilament.Linear.TerminalTubeAmbient
import GPFilament.Linear.TerminalTubeRadiative
import GPFilament.Linear.TerminalTubeModulusStage
import GPFilament.Linear.StageSlow
import GPFilament.Approximation.TubeStepStage
import GPFilament.Approximation.StageResidualGeometry
import GPFilament.Approximation.StageResidualTubeGeometry
import GPFilament.Approximation.InnerFieldModulus
import GPFilament.Approximation.ModulationTime
import GPFilament.Phase.IntegratedRest

/-! # The last stage in its moving tube -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament

open TerminalTube PhaseKernel ProfileUpdate InnerField CurveStep

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 3700000 in
set_option maxSynthPendingDepth 4 in
/-- L6: the curve and the field of the last stage in its tube. The constant `𝒦` and the power `P` are fixed before the number of steps. -/
theorem terminal_tube {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀) {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T₀ R 𝔞 δ 𝔠 b) (hc₀ : ∀ r ≥ 1, |coreConstant w r| ≤ c₀) :
    ∃ r₁ > 0, ∀ r₀ ∈ Ioc 0 r₁, ∀ N : ℕ → ℝ, ∃ ρₘ > 0, ∀ ρ₀ ∈ Ioc 0 ρₘ, ∀ C₀ : ℕ → ℝ, ∃ d₀ > 0, ∀ δ ∈ Ioc 0 d₀, ∀ ϱ ∈ Ioc 0 (4 / 5 * δ), ∃ (𝒦 : ℝ) (P : ℕ), ∀ K : ℕ, ∃ m : ℕ, ∀ (p : ℕ) (C : ℝ), ∃ ε₀ > 0,
      ∀ {S : StageSetting} {X : ℕ → StageData} {Θ₀ : ℝ × ℝ → ℝ² → ℂ},
        let G : ℝ := C * |Real.log S.ε| ^ p
        let A : ℕ → ℝ := fun k ↦ S.ε ^ ((k + 5) / 4 : ℝ)
        S.ε < ε₀ → S.ϱ = ϱ → S.δ = δ → IsStageSetting L T₀ r₀ ρ₁ N b m G S → (∀ k ≤ K, IsStage hw L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m G (A k) (X k)) → (X 0).α = 0 → (X 0).β = 0 →
        (∀ k < K, (X (k + 1)).α = (X k).α + (X k).a ∧ (X (k + 1)).β = (X k).β + (X k).b ∧
          IsSplitSymbol w m (G * S.ε * A k) S.ε (univ ×ˢ Icc 0 S.T) S.R (fun v y ↦ (X (k + 1)).Θ v y - (X k).Θ v y)) →
        (∀ s, ∀ τ ∈ Icc 0 S.T, ∀ y, (X 0).Θ (s, τ) y = Θ₀ (s, S.c * τ) y) → IsFieldSymbol w m (S.ε ^ 2 * G) 0 0 (univ ×ˢ Icc 0 T₀) S.R Θ₀ →
          ∃ (Θ : ℝ → ℝ² → ℝ → ℝ) (v μ : ℝ → ℝ² → ℝ → ℂ), ∀ (Y : ℝ³ → ℝ → ℝ³) (θ : ℝ³ → ℝ → ℝ), ∀ t ∈ Icc 0 T₀, IsTubeBackground w 𝒦 P
            ⟨L, T₀, S.ε, ϱ / 8, 4, fun s t ↦ (stageGeometry L b S (X K) s (t / S.c)).1, fun s t ↦ (stageGeometry L b S (X K) s (t / S.c)).2.1,
            fun s t ↦ (stageGeometry L b S (X K) s (t / S.c)).2.2, Θ, v, fun x t ↦ (X K).U (S.ε • x) t, Y, θ⟩ μ t := by
  classical
  have hL : 0 < L := Fact.out
  obtain ⟨rg,hrg,m₀,hm₀,hGeom⟩ := StageResidual.geometry hT₀ h𝔾 hb hc₀
  obtain ⟨rs,hrs,hSlow⟩ := stage_slow hw hT₀ h𝔾 hb hc₀
  obtain ⟨rt,hrt,hTang⟩ := stage_tangent_bound h𝔾 hT₀ hm₀ hb hc₀
  refine ⟨min rg (min rs rt),lt_min hrg (lt_min hrs hrt),?_⟩
  intro r₀ hr₀ N
  have hrg' := hr₀.2.trans (min_le_left rg (min rs rt))
  have hrs' := hr₀.2.trans ((min_le_right rg (min rs rt)).trans (min_le_left rs rt))
  have hrt' := hr₀.2.trans ((min_le_right rg (min rs rt)).trans (min_le_right rs rt))
  obtain ⟨M,hM,hGeometry⟩ := hGeom N
  obtain ⟨ρmax,hρmax,hSlow'⟩ := hSlow r₀ ⟨hr₀.1,hrs'⟩ N
  refine ⟨min ρmax 1,lt_min hρmax zero_lt_one,?_⟩
  intro ρ₀ hρ C₀
  have hρ₁ : ρ₀ ≤ 1 := hρ.2.trans (min_le_right _ _)
  obtain ⟨Ms,hSlow''⟩ := hSlow' ρ₀ ⟨hρ.1,hρ.2.trans (min_le_left _ _)⟩ C₀
  obtain ⟨ms, ps, Cs, hSlow6⟩ := hSlow'' 6
  obtain ⟨Bt,hBt,hTangent⟩ := hTang M N
  obtain ⟨dg,hdg,Kg,hKg,hTube⟩ := controlled_tubes hL hm₀ M
  obtain ⟨dv,hdv,_,hVelocity⟩ := StageResidual.tube_geometry hL hm₀ M
  obtain ⟨_,_,V,hV,hVelocity4⟩ := hVelocity 4
  let d := min (min dg dv) (min ρ₀ (1/2))
  have hd : 0 < d := lt_min (lt_min hdg hdv) (lt_min hρ.1 (by norm_num))
  refine ⟨d,hd,?_⟩
  intro δ hδ ϱ hϱ
  have hδρ : δ ≤ ρ₀ := hδ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ₁ : δ ≤ 1/2 := hδ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hϱδ : ϱ ≤ δ := hϱ.2.trans (by linarith [hδ.1])
  have hϱdg := hϱδ.trans (hδ.2.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hϱdv := hϱδ.trans (hδ.2.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hϱρ := hϱδ.trans hδρ
  obtain ⟨B,hB,hMap⟩ := tube_map_family (hϱρ.trans hρ₁) 5 M
  obtain ⟨Bp,hBp,hPhaseCut⟩ := phase_relative_bounds
  obtain ⟨Bc,hBc,hFirstCore⟩ := first_core_timeJets hw
  obtain ⟨Bl,hBl,P,hFirstTail⟩ := first_correction_bounds hw
  obtain ⟨Br,hBr,hRadial⟩ := radial_modulus_jets hw
  obtain ⟨Ba,hBa,hRadiative⟩ := radiative_jets hw
  obtain ⟨E,hE,hCoreField⟩ := core_field_timeJets hw
  let A := max 1 (Ms 6)
  have hA : 0 ≤ A := zero_le_one.trans (le_max_left _ _)
  obtain ⟨F,hF,hFrames⟩ := slow_frame_coefficients (L := L) hm₀ 3 M hA
  let c₁ := Bc*F
  let c₂ := Bl*F
  let c₃ := Br/ϱ^2
  let c₄ := 120*B^5 + 24*B^4 + 16*(24*B^4)*V
  let c₅ := 120*B^5
  let c₆ := c₂*(2:ℝ)^P/δ
  have hc₁ : 0 ≤ c₁ := mul_nonneg hBc hF
  have hc₂ : 0 ≤ c₂ := mul_nonneg hBl hF
  have hc₃ : 0 ≤ c₃ := by dsimp only [c₃]; positivity
  have hc₄ : 0 ≤ c₄ := by unfold c₄; positivity [zero_le_one.trans hB]
  have hc₅ : 0 ≤ c₅ := by unfold c₅; positivity [zero_le_one.trans hB]
  have hc₆ : 0 ≤ c₆ := by dsimp only [c₆]; positivity [hδ.1]
  let 𝒦 := max Kg (Bt + A + (Bp*A+1) + (A+1) + (2*A+1) + 2*E*(c₁+1) + c₂)
  have hKgeo : Kg ≤ 𝒦 := le_max_left _ _
  have hK : max L 4 ≤ 𝒦 := hKg.trans hKgeo
  have hK₀ : 0 < 𝒦 := (by norm_num : (0:ℝ)<4).trans_le ((le_max_right L 4).trans hK)
  have hpsum : 0 ≤ Bp*A := mul_nonneg (zero_le_one.trans hBp) hA
  have hcv : 0 ≤ 2*E*(c₁+1) := by positivity [zero_le_one.trans hE]
  have hKBt : Bt ≤ 𝒦 := le_trans (by linarith only [hA,hpsum,hcv,hc₂]) (le_max_right _ _)
  have hKA : A ≤ 𝒦 := le_trans (by linarith only [hBt,hA,hpsum,hcv,hc₂]) (le_max_right _ _)
  have hKp : Bp*A+1 ≤ 𝒦 := le_trans (by linarith only [hBt,hA,hcv,hc₂]) (le_max_right _ _)
  have hKp' : A+1 ≤ 𝒦 := le_trans (by linarith only [hBt,hA,hpsum,hcv,hc₂]) (le_max_right _ _)
  have hKp'' : 2*A+1 ≤ 𝒦 := le_trans (by linarith only [hBt,hA,hpsum,hcv,hc₂]) (le_max_right _ _)
  have hKv : 2*E*(c₁+1) ≤ 𝒦 := le_trans (by linarith only [hBt,hA,hpsum,hc₂]) (le_max_right _ _)
  have hKl : c₂ ≤ 𝒦 := le_trans (by linarith only [hBt,hA,hpsum,hcv]) (le_max_right _ _)
  refine ⟨𝒦,P,?_⟩
  intro K
  let m := max 17 ms
  refine ⟨m,?_⟩
  intro p C
  let Dv := 1+Ba+Ba*K+c₄*K
  let Dc := 32*E*(c₁+2)*Dv
  let Dμ := c₃+8*c₄*K+2+16*K+c₆
  let D := max 1 (max (max (max 0 Cs) (8*c₅)) (max (4*Bp*A+4*A) (max Dc Dμ)))
  have hD : 0 ≤ D := zero_le_one.trans (le_max_left _ _)
  have D₁ : 1 ≤ D := le_max_left _ _
  have Dₛ : max 0 Cs ≤ D := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have Dₐ : 8*c₅ ≤ D := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have Dₚ : 4*Bp*A+4*A ≤ D := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have Dcore : Dc ≤ D := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  have Dmod : Dμ ≤ D := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  obtain ⟨η,hη,hSmall⟩ := terminal_gate p P ps C D hD
  let ε₀ := min η (ϱ/20)
  refine ⟨ε₀,lt_min hη (by positivity [hϱ.1]),?_⟩
  intro S X Θ₀ G Aₖ hε₀ hϱS hδS hS hX _hα₀ hβ₀ hStep hSeed hΘ₀
  obtain ⟨hc,_,hε,hε₁,_,_,_,_,_,_⟩ := curve_scales hS
  have he₁ := hε₁.le
  have hT := hS.scale.2.2.1
  have hcT := hS.scale.2.2.2.1
  obtain ⟨_,hlog,hInv⟩ := fast_time_cost hS
  have hG := hS.logs.1
  have hG₀ := zero_le_one.trans hG
  let Z := 1 + G^(ps+2) + |Real.log S.ε|^(P+1)
  have hη' : S.ε ∈ Ioo 0 η := ⟨hε,hε₀.trans_le (min_le_left _ _)⟩
  obtain ⟨hGate,hZ,hGZ,hG₂Z,hGpZ,hℓZ,hℓPZ⟩ :=
    gate_factors hε he₁ hG hlog hD (hSmall S.ε hη' hlog hG)
  have hZ₀ := zero_le_one.trans hZ
  have reserve {J J' a : ℝ} (hJ : J ≤ D) (_hJ₀ : 0 ≤ J) (hJ' : J' ≤ Z) (hJ'₀ : 0 ≤ J')
      (ha : 1/16 ≤ a) : J*J'*S.ε^a ≤ 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul hJ hJ' hJ'₀ hD) (Real.rpow_nonneg hε.le _)).trans (hGate a ha)
  have hSlowGate : Cs*G^ps*S.ε^(1/4:ℝ) ≤ 1 := by
    refine le_trans ?_ (reserve (a := 1/4) Dₛ (le_max_left _ _) hGpZ (by positivity) (by norm_num))
    gcongr
    exact le_max_right _ _
  have hTangGate : G*S.ε ≤ |Real.log S.ε|⁻¹ := by
    rw [← one_div,le_div_iff₀ (zero_lt_one.trans_le hlog)]
    have h := reserve D₁ zero_le_one hG₂Z (by positivity) (by norm_num : (1/16:ℝ) ≤ 1)
    rw [one_mul,Real.rpow_one] at h
    exact (by
      have h' := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hS.logs.2.1 hG₀) hε.le
      nlinarith only [h,h'])
  have hεϱ : 20*S.ε < ϱ := by
    simpa only [mul_comm] using (lt_div_iff₀ (by norm_num : (0:ℝ)<20)).mp (hε₀.trans_le (min_le_right η (ϱ/20)))
  have hCore : 9*S.ε ≤ ϱ := by linarith
  have hεR : S.ε*S.R = 5*ϱ/4 := by unfold StageSetting.R; rw [hϱS]; field_simp [hε.ne']
  have hεδ : S.ε*S.R ≤ δ := by rw [hεR]; linarith [hϱ.2]
  have hεR₁ : S.ε*S.R ≤ 1 := hεδ.trans (hδ₁.trans (by norm_num))
  have hRad : ϱ/S.ε ≤ S.R := (div_le_iff₀ hε).mpr (by rw [mul_comm, hεR]; linarith [hϱ.1])
  have hR : 24 ≤ S.R := by
    apply le_of_mul_le_mul_left _ hε
    rw [hεR]
    linarith
  have hRR : S.R ≤ S.δ/S.ε := (le_div_iff₀ hε).mpr (by rwa [mul_comm,hδS])
  have hρR := hεδ.trans hδρ
  have hScale : IsStageScale G S.ε S.R (Icc 0 S.T) := by
    refine ⟨convex_Icc 0 S.T,uniqueDiffOn_Icc hT,hG,hε,hS.logs.2.2.2.2.2.2,
      by linarith,?_,?_,hS.logs.2.2.2.2.1⟩
    · nlinarith only [hεR,hεδ,hδ₁,hG,hS.scale.2.1]
    · rw [mul_assoc,hεR]
      have h := hS.logs.2.2.2.2.2.1
      rw [hϱS] at h
      nlinarith only [h]
  obtain ⟨Φ,βₐ,hPhase,hField,_,_⟩ := (hX K le_rfl).tube
  have hPhase17 : IsStagePhase L ρ₀ b C₀ S (7+10) (X K) Φ βₐ :=
    ⟨hPhase.1,fun k hk ↦ hPhase.2 k (hk.trans (le_max_left _ _))⟩
  obtain ⟨_,hFst,hPhys,_⟩ := hGeometry (n := 7) hrg' hρ.1 le_rfl
    (setting_mono hS (le_max_left _ _)) (base_mono (hX K le_rfl).toIsStageBase (le_max_left _ _)) hPhase17
  have hPhases : IsStagePhase L ρ₀ b C₀ S ms (X K) Φ βₐ :=
    ⟨hPhase.1,fun k hk ↦ hPhase.2 k (hk.trans (le_max_right _ _))⟩
  obtain ⟨hSlowCurve,hSlowPhase⟩ := hSlow6 (setting_mono hS (le_max_right _ _)) hSlowGate
    (TubeStep.stage_mono (hX K le_rfl) (le_max_right _ _))
  obtain ⟨hAxis,hTail⟩ := hSlowPhase hPhases
  let γ (s τ : ℝ) := (stageGeometry L b S (X K) s τ).1
  let e₁ (s τ : ℝ) := (stageGeometry L b S (X K) s τ).2.1
  let e₂ (s τ : ℝ) := (stageGeometry L b S (X K) s τ).2.2
  have hFast5 := PhaseKernel.IsTubeFamily.of_le hFst (by decide : 5 ≤ 7)
  have hastage := (hX K le_rfl).outer.1.1
  have hbstage := (hX K le_rfl).outer.1.2
  have hExp := stage_exponent_smooth hw hm₀ hT hε (by linarith : 0 < S.R) hρR (by decide : 4 ≤ 7)
    hFst hPhase.1 (hPhase.2 0 (Nat.zero_le _)) hastage hbstage
  have hΞ := stage_correction_smooth hw hm₀ hT hε (by linarith : 20 ≤ S.R)
    (by rw [hδS]; linarith) hRR (by decide : 4 ≤ 7) hFst (hX K le_rfl).correction.2.2.2
  have hWeights : TerminalJetBounds w 𝒦 P T₀ S.ε ϱ
      (slowTube hw L T₀ ϱ b S (X K) Φ βₐ 0 0).Θ (slowTube hw L T₀ ϱ b S (X K) Φ βₐ 0 0).v
      (slowLog hw L b S (X K) Φ βₐ) := by
    obtain ⟨hMapSmooth,hMapInto,hMapBounds⟩ := hMap hT hFast5
    have hg₄ (f : ℝ → ℝ → ℝ³) (hf : f ∈ ({γ,e₁,e₂} : Set (ℝ → ℝ → ℝ³))) :
        IsBoundedFamily 4 M (Icc 0 S.T) (GPFilament.Cycle.physicalRate S.T S.c f) :=
      finite_family_mono (hPhys f hf) (by decide : 4 ≤ 7) (fun _ _ ↦ le_rfl)
    obtain ⟨_,_,hVphys,_⟩ := hVelocity4 hϱdv hT hc hFast5
      (hg₄ γ (by simp)) (hg₄ e₁ (by simp)) (hg₄ e₂ (by simp))
    obtain ⟨hAmpSmooth,hAmpCore,hAmpTail⟩ := stage_ambient_amplitude
      (K := K) hT₀ hT hc hcT hε he₁ hInv hG₀ hB hV
      ((by decide : 5 ≤ 17).trans (le_max_left _ _)) hCore hX hβ₀ (fun k hk ↦ (hStep k hk).2.1)
      hMapSmooth hMapBounds hVphys
    have hαcost : 8*(c₅*G)*S.ε^(1/8:ℝ) ≤ 1 :=
      (by simpa only [mul_assoc] using reserve Dₐ (by positivity) hGZ hG₀ (by norm_num : (1/16:ℝ) ≤ 1/8))
    have hOut : ∀ i k q, i+k ≤ 3 → q ≤ 2 → 1 ≤ i+k+q → ∀ s t, t ∈ Icc 0 T₀ →
        ∀ y ∈ ball (0 : ℝ²) (ϱ/S.ε),
        ‖tubeJet T₀ (fun s y t ↦ (X K).α (stagePoint L b S (X K) (s,t/S.c) y) (t/S.c)) i k q s y t‖ ≤
          S.ε^i*(if q≤1 then 1 else S.ε^(-7/8:ℝ)/2) := by
      intro i k q hik hq hsum s t ht y hy
      have hy' : S.ε • y ∈ ball (0 : ℝ²) ϱ := by
        rw [mem_ball_zero_iff, norm_smul,Real.norm_of_nonneg hε.le,mul_comm]
        exact (lt_div_iff₀ hε).mp (mem_ball_zero_iff.mp hy)
      have H := outer_phase_jets hT₀ hT hc hcT hε.le hB (by positivity : 0 ≤ S.ε^(5/4:ℝ)*G)
        hMapSmooth hMapInto hMapBounds hastage
        (fun i hi hj p hp ↦ (hX K le_rfl).outer.2 i hi
          (hj.trans ((by decide : 5 ≤ 17).trans (le_max_left _ _))) p hp)
        (s := s) ht hy' hsum (by omega : i+k+q ≤ 5)
      refine H.trans ?_
      calc
        _ = S.ε^i*(S.c⁻¹^q*((c₅*G)*S.ε^(5/4:ℝ))) := by dsimp only [c₅]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (phase_cost_le hc hε he₁
          (by positivity : 0 ≤ c₅*G) hInv hαcost hq) (by positivity)
    have hcut₀ : 2*Bp*A*S.ε*|Real.log S.ε| ≤ S.ε^(1/8:ℝ)/2 := by
      have h := reserve (by linarith only [Dₚ,hA] : 4*Bp*A ≤ D) (by positivity)
        hℓZ (abs_nonneg _) (by norm_num : (1/16:ℝ) ≤ 7/8)
      have h' := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hε.le (1/8:ℝ))
      rw [mul_assoc, ← Real.rpow_add hε,show (7/8:ℝ)+1/8=1 by norm_num,Real.rpow_one,one_mul] at h'
      nlinarith only [h']
    have hcut₁ : 2*A ≤ S.ε^(-7/8:ℝ)/2 := by
      have h := reserve (by linarith only [Dₚ,hpsum] : 4*A ≤ D) (by positivity) hZ zero_le_one
        (by norm_num : (1/16:ℝ) ≤ 7/8)
      rw [mul_one] at h
      have h' := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hε.le (-7/8:ℝ))
      rw [mul_assoc, ← Real.rpow_add hε, show (7/8:ℝ)+(-7/8)=0 by norm_num,Real.rpow_zero,mul_one,one_mul] at h'
      linarith only [h']
    obtain ⟨hCorePhase,hPhaseOut,hPhaseRate⟩ := slow_phase_stage_bounds hm₀ hT₀ hT hc hcT hε he₁
      hϱ.1 hϱρ hρ₁ hlog hRad hFast5 hPhase.1 hPhase hExp hBp hA
      (fun k q hk hq hn s t ht ↦ (hAxis k (hk.trans (by decide)) q hq hn s t ht).trans (le_max_right _ _))
      (fun i k q hk hq s t ht z hz hzr ↦
        (hTail i k q (hk.trans (by decide)) hq s z hz hzr t ht).trans (by
          gcongr; exact le_max_right _ _))
      hPhaseCut hastage hOut hcut₀ hcut₁
    let Γ (s t : ℝ) := γ s (t/S.c)
    let E₁ (s t : ℝ) := e₁ s (t/S.c)
    let E₂ (s t : ℝ) := e₂ s (t/S.c)
    have curveT (f : ℝ → ℝ → ℝ³) (hf : f ∈ ({Γ,E₁,E₂} : Set (ℝ → ℝ → ℝ³)))
        (hs : ContDiffOn ℝ ∞ (uncurry f) (uSet (Icc 0 T₀))) : TimeJets T₀ univ 6 f A A A :=
      timeJets_from_mixed hT₀ hA hs (fun k hk q hq s t ht ↦ (hSlowCurve f hf k hk q hq s t ht).trans (le_max_right _ _))
    have hΓ := curveT Γ (by simp) (ModulationTime.smooth_div hc hcT hFst.curve.smooth)
    have hE₁ := curveT E₁ (by simp) (ModulationTime.smooth_div hc hcT hFst.fst.smooth)
    have hE₂ := curveT E₂ (by simp) (ModulationTime.smooth_div hc hcT hFst.snd.smooth)
    obtain ⟨hKcurv,hDrift⟩ := hFrames hT₀ hT hc hcT hε hlog
      (PhaseKernel.IsTubeFamily.of_le hFst (by decide : 4 ≤ 7)) hΓ
      (hE₁.of_le_order (by decide : 3 ≤ 6)) (hE₂.of_le_order (by decide : 3 ≤ 6))
    let k (s t : ℝ) := frameCurvature (X K).lam γ e₁ e₂ (s,t/S.c)
    let b₁ (s t : ℝ) := frameDrift L S.ε (X K).lam γ e₁ e₂ (s,t/S.c)
    let R₁ := S.δ/S.ε
    let f₁ (p : ℝ × ℝ) (y : ℝ²) :=
      correctionFromFrame hw S.ε S.R R₁ (uncurry k) (uncurry b₁) p y
    let g (p : ℝ × ℝ) (y : ℝ²) := (X K).Θ p y - (X 0).Θ p y
    let g₁ (p : ℝ × ℝ) (y : ℝ²) := g (p.1,p.2/S.c) y
    have f₁eq (s t : ℝ) (y : ℝ²) :
        f₁ (s,t) y = cutProfile S.R (innerCorrection hw L S.ε R₁ (X K).lam γ e₁ e₂) (s,t/S.c) y := rfl
    have hSame : ∀ s t, t ∈ Icc 0 T₀ → ∀ y, stageCorrection hw L b S (X K) (s,t/S.c) y =
        (f₁ (s,t) y + Θ₀ (s,t) y) + g₁ (s,t) y := by
      intro s t ht y
      have hτ := ModulationTime.div_mem hc hcT ht
      have h₀ := hSeed s (t/S.c) hτ y
      rw [mul_div_cancel₀ _ hc.ne'] at h₀
      change f₁ (s,t) y + (X K).Θ (s,t/S.c) y = _
      unfold g₁ g
      rw [h₀]
      abel
    have hFastSplit : IsSplitSymbol w m (((K:ℝ)*G)*S.ε^(9/4:ℝ)) S.ε (uSet (Icc 0 S.T)) S.R g := by
      have H := split_sum hε he₁ hG₀ hT (fun k hk ↦ (hStep k hk).2.2)
      have eq : (K:ℝ)*(G*S.ε*S.ε^(5/4:ℝ)) = ((K:ℝ)*G)*S.ε^(9/4:ℝ) := by
        have h : S.ε*S.ε^(5/4:ℝ) = S.ε^(9/4:ℝ) := by
          conv_lhs => lhs; rw [← Real.rpow_one S.ε]
          rw [← Real.rpow_add hε]
          norm_num
        rw [← h]
        ring
      rw [eq] at H
      exact H
    obtain ⟨hSeedCore,hFastCore,hSeedSmooth,hFastSmooth,hSeedTail,hFastTail⟩ :=
      hRadiative hT₀ hT hc hcT hε he₁ hInv hR hεR₁ (by positivity : 0 ≤ (K:ℝ)*G) hG
        ((by decide : 5 ≤ 17).trans (le_max_left _ _)) hScale hΘ₀ hFastSplit
    have hFirst := hFirstCore hT₀ hε hlog hR hRR hF hKcurv hDrift
    have hU : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ ball (0 : ℝ²) 9) :=
      uniqueDiffOn_univ.prod isOpen_ball.uniqueDiffOn
    have hSum := (hFirst.add hSeedCore hT₀ hU).add hFastCore hT₀ hU
    let Vc := Dv*Z
    have hDv : 1 ≤ Dv := by
      dsimp only [Dv]
      have h := mul_nonneg hBa (Nat.cast_nonneg (α := ℝ) K)
      have h' := mul_nonneg hc₄ (Nat.cast_nonneg (α := ℝ) K)
      linarith only [hBa,h,h']
    have hVc : 1 ≤ Vc := (one_mul (1:ℝ)).symm.le.trans
      (mul_le_mul hDv hZ zero_le_one (zero_le_one.trans hDv))
    have szSeed : Ba*G ≤ Vc := by
      refine (mul_le_mul_of_nonneg_left hGZ hBa).trans ?_
      apply mul_le_mul_of_nonneg_right _ hZ₀
      dsimp only [Dv]
      linarith only [mul_nonneg hBa (Nat.cast_nonneg (α := ℝ) K),mul_nonneg hc₄ (Nat.cast_nonneg (α := ℝ) K)]
    have szFast : Ba*((K:ℝ)*G)*G ≤ Vc := by
      calc
        _ = (Ba*K)*G^2 := by ring
        _ ≤ (Ba*K)*Z := mul_le_mul_of_nonneg_left hG₂Z (by positivity)
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ hZ₀
          dsimp only [Dv]
          linarith only [hBa,mul_nonneg hc₄ (Nat.cast_nonneg (α := ℝ) K)]
    have szAmp : c₄*(K:ℝ)*G ≤ Vc := by
      refine (mul_le_mul_of_nonneg_left hGZ (by positivity : 0 ≤ c₄*(K:ℝ))).trans ?_
      apply mul_le_mul_of_nonneg_right _ hZ₀
      dsimp only [Dv]
      linarith only [hBa,mul_nonneg hBa (Nat.cast_nonneg (α := ℝ) K)]
    have szLog : |Real.log S.ε| ≤ Vc := by
      refine hℓZ.trans ?_
      exact le_mul_of_one_le_left hZ₀ hDv
    have gateC : (32*E*(c₁+2))*Vc*S.ε^(1/8:ℝ) ≤ 1 := by
      rw [mul_assoc]
      exact (by
        have h := reserve Dcore (by positivity : 0 ≤ Dc) (le_refl Z) hZ₀ (by norm_num : (1/16:ℝ) ≤ 1/8)
        simpa only [Dc,Vc,mul_assoc] using h)
    let U₀ := (c₁+1)*S.ε*|Real.log S.ε|
    let U₂ := S.ε^(1/8:ℝ)/(2*E)
    obtain ⟨hJ₀,hJ₁,hJ₂,hB₀,hB₁,hB₂,hE₀,hE₂,hJfinal⟩ :=
      core_budget hε he₁ hlog hc₁ (by positivity : 0 ≤ Ba*G) (by positivity : 0 ≤ Ba*((K:ℝ)*G)*G)
        (by positivity : 0 ≤ c₄*(K:ℝ)*G) hE hVc szSeed szFast szAmp szLog gateC
    let β (p : ℝ × ℝ²) (t : ℝ) := (X K).β (stagePoint L b S (X K) (p.1,t/S.c) p.2) (t/S.c)
    let ξ (p : ℝ × ℝ²) (t : ℝ) := stageCorrection hw L b S (X K) (p.1,t/S.c) p.2
    have hJsum : TimeJets T₀ (univ ×ˢ ball (0 : ℝ²) 9) 3 ξ U₀ U₀ U₂ :=
      (hSum.mono hJ₀ hJ₁ hJ₂).congr (fun p hp ↦ hSame p.1.1 p.2 hp.2 p.1.2)
    have hβcore : TimeJets T₀ (univ ×ˢ ball (0 : ℝ²) 9) 3 β U₀ U₀ U₂ := by
      refine hAmpCore.mono hB₀ ?_ ?_
      · exact hB₁.trans' (by dsimp only [c₄]; ring_nf; exact le_rfl)
      · exact hB₂.trans' (by dsimp only [c₄]; ring_nf; exact le_rfl)
    have hVal := hCoreField hT₀ hE₀ hE₀ hE₂ hβcore hJsum
    let B₀ := slowTube hw L T₀ ϱ b S (X K) Φ βₐ 0 0
    have hVal' : TimeJets T₀ (univ ×ˢ ball (0 : ℝ²) 9) 3
        (fun p t ↦ B₀.v p.1 p.2 t - GLSolvability.vortex w p.2) (E*U₀) (E*(U₀+U₀)) (E*(U₀+U₀+U₂)) :=
      hVal.congr (fun p hp ↦ congrArg (· - GLSolvability.vortex w p.1.2)
        (slow_core_eq hw 0 0 hR p.1.1 p.2 p.1.2 (mem_ball_zero_iff.mp hp.1.2)))
    have hUpos : 0 ≤ U₀ := by dsimp only [U₀]; positivity
    have hVal1 : E*(U₀+U₀) ≤ 𝒦*S.ε*|Real.log S.ε| := by
      have H := mul_le_mul_of_nonneg_right hKv (show 0 ≤ S.ε*|Real.log S.ε| by positivity)
      dsimp only [U₀]
      nlinarith only [H]
    have hVal0 := (by nlinarith only [hVal1,mul_nonneg (zero_le_one.trans hE) hUpos] :
      E*U₀ ≤ 𝒦*S.ε*|Real.log S.ε|)
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro i j q hij hq s t ht y hy
      have hy₉ : y ∈ ball (0 : ℝ²) 9 := mem_ball_zero_iff.mpr (hy.trans_lt (by norm_num))
      have H := TimeJets.tubeBound (f := fun p y ↦ B₀.v p.1 y p.2 - GLSolvability.vortex w y)
        hT₀ isOpen_ball hVal' hij hq hy₉ ht s
      interval_cases q
      · exact H.trans hVal0
      · exact H.trans hVal1
      · exact H.trans hJfinal
    · intro i j q hi hij hq s t ht y hy
      have hyD : y ∈ ball (0 : ℝ²) (ϱ/S.ε) := mem_ball_zero_iff.mpr
        (hy.trans_lt ((lt_div_iff₀ hε).mpr (by linarith only [hεϱ,hε])))
      refine (hCorePhase i j q hi hij hq s t ht y hyD hy).trans ?_
      split_ifs
      · gcongr
      · exact le_rfl
    · intro i j q hi hij hq s t ht y hy hyo
      refine (hPhaseOut i j q hi hij hq s t ht y (mem_ball_zero_iff.mpr hyo) hy).trans ?_
      by_cases h : q≤1
      · rw [ite_eq_left h,ite_eq_left h]
        apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKp' hε.le)
        split <;> positivity
      · rw [ite_eq_right h,ite_eq_right h]
    · intro j q hj hq hn s t ht y hy
      refine (hPhaseRate j q hj hq hn s t ht y hy).trans ?_
      split_ifs
      · exact hKp''
      · exact le_rfl
    · let V := {y : ℝ² | 2 < ‖y‖ ∧ ‖y‖ < ϱ/S.ε}
      have subV : V ⊆ profileAnnulus S.R := fun y hy ↦
        ⟨(by norm_num : (1:ℝ)<2).trans hy.1,hy.2.trans_le hRad⟩
      have hVS : uSet (Icc 0 T₀) ×ˢ V ⊆ uSet (Icc 0 T₀) ×ˢ (univ : Set ℝ²) :=
        prod_mono_right (subset_univ _)
      have hW : ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ) × ℝ² ↦ GLSolvability.vortex w p.2)
          (uSet (Icc 0 T₀) ×ˢ V) := (hw.toGL.contDiff_vortex.comp contDiff_snd).contDiffOn
      have hWinv := hW.inv (fun p hp ↦ hw.toGL.vortex_ne_zero
        (norm_pos_iff.mp (by linarith [hp.2.1] : 0 < ‖p.2‖)))
      have hFirstSmooth : ContDiffOn ℝ ∞ (uncurry (fun p y ↦ f₁ p y / GLSolvability.vortex w y))
          (uSet (Icc 0 T₀) ×ˢ V) := by
        have hFF : ContDiffOn ℝ ∞ (uncurry f₁) (uSet (Icc 0 T₀) ×ˢ (univ : Set ℝ²)) :=
          first_frame_smooth (ε := S.ε) (R := S.R) (k := k) (b := b₁)
            hw (by linarith : 8 ≤ R₁) hKcurv.smooth hDrift.smooth
        refine ((hFF.mono hVS).mul hWinv).congr ?_
        intro p _
        exact div_eq_mul_inv _ _
      have hRadialSmooth := ((modulus_envelope (Q := ℝ × ℝ) hw 5).choose_spec.2
        (show 20 ≤ S.R by linarith) ((uniqueDiffOn_univ (𝕜 := ℝ) (E := ℝ)).prod (uniqueDiffOn_Icc hT₀))).1.smooth
      have hMgate : (c₃ + 8*(c₄*K*G) + 2*G + 3*(2*((K:ℝ)*G)) +
          c₂*R₁⁻¹*(1+Real.log R₁)^P/S.ε)*S.ε^(1/8:ℝ) ≤ 1 := by
        refine le_trans ?_ (reserve (a := 1/8) Dmod (by dsimp only [Dμ]; positivity) le_rfl hZ₀ (by norm_num))
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hε.le _)
        have hR₁ : 1 ≤ R₁ := by linarith
        have hMatch := log_matching_radius (show S.δ ≤ 1 by rw [hδS]; linarith) hε hlog hR₁ P
        have hLast : c₂*R₁⁻¹*(1+Real.log R₁)^P/S.ε ≤ c₆*Z := by
          apply (div_le_iff₀ hε).mpr
          have e := mul_le_mul_of_nonneg_left hMatch hc₂
          have ee : c₆*|Real.log S.ε|^P ≤ c₆*Z := mul_le_mul_of_nonneg_left hℓPZ hc₆
          calc
            _ ≤ c₂*((2:ℝ)^P/S.δ*S.ε*|Real.log S.ε|^P) := by simpa only [R₁,mul_assoc] using e
            _ = (c₆*|Real.log S.ε|^P)*S.ε := by dsimp only [c₆]; rw [hδS]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_right ee hε.le
        have hC₃ := le_mul_of_one_le_right hc₃ hZ
        have hC₄ := mul_le_mul_of_nonneg_left hGZ (show 0 ≤ 8*c₄*K+2+16*K by positivity)
        dsimp only [Dμ]
        nlinarith only [hLast,hC₃,hC₄, mul_nonneg (Nat.cast_nonneg (α := ℝ) K) hG₀]
      have hMgate' : (8*(c₄*K*G)+8*(2*((K:ℝ)*G)))*S.ε^(1/8:ℝ) ≤ 1 := by
        refine le_trans ?_ (reserve (a := 1/8) Dmod (by dsimp only [Dμ]; positivity) le_rfl hZ₀ (by norm_num))
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hε.le _)
        have h := mul_le_mul_of_nonneg_left hGZ (show 0 ≤ 8*c₄*K+2+16*K by positivity)
        have h' := mul_nonneg (by positivity : 0 ≤ c₃+c₆) hZ₀
        have h'' := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hG₀
        dsimp only [Dμ]
        nlinarith only [h,h',h'']
      have hMbound := stage_modulus_jets (X := X K) (Φ := Φ) (βₐ := βₐ)
        (C := c₃) (D₀ := 2*G) hw hT₀ hε he₁ hRad hεR₁ hc₂
        (by positivity : 0 ≤ 8*(c₄*K*G)) (by positivity : 0 ≤ 2*((K:ℝ)*G))
        (f := Θ₀) (g := g₁)
        (fun s t ht y ↦ (hSame s t ht y).trans (by rw [f₁eq])) hRadialSmooth hAmpSmooth
        (hFirstSmooth.congr (fun p _ ↦ by
          change cutProfile S.R (innerCorrection hw L S.ε R₁ (X K).lam γ e₁ e₂)
            (p.1.1,p.1.2/S.c) p.2 / GLSolvability.vortex w p.2 = f₁ p.1 p.2 / GLSolvability.vortex w p.2
          exact congrArg (· / GLSolvability.vortex w p.2) (f₁eq p.1.1 p.1.2 p.2).symm))
        (hSeedSmooth.mono (prod_mono_right subV)) (hFastSmooth.mono (prod_mono_right subV))
        (fun i j q hij hq s t ht y hy hyr ↦ (hRadial hT₀ hϱ.1 hε hR hRad i j q hij hq s t ht y hy hyr).trans_eq
          (by dsimp only [c₃]; ring))
        hAmpTail
        (fun i j q hij hq s t ht y hy hyr ↦ by
          change ‖tubeJet T₀ (fun s y t ↦ f₁ (s,t) y / GLSolvability.vortex w y) i j q s y t‖ ≤ _
          simpa only [c₂,mul_assoc,f₁] using (hFirstTail hT₀ hε hlog hR hRR hF hKcurv hDrift).2
            i j q hij hq s t ht y hy hyr)
        hSeedTail hFastTail hMgate hMgate'
      intro i j q hij hq s t ht y hy hy'
      refine (hMbound i j q hij hq s t ht y hy hy').trans ?_
      gcongr
      exact pow_nonneg (by linarith [Real.log_nonneg (show 1 ≤ ‖y‖ by linarith)]) P
  have hAmax : Aₖ K ≤ 1 := Real.rpow_le_one hε.le he₁ (by positivity)
  have htan := hTangent hrt' (show 9 ≤ m from (by decide : 9 ≤ 17).trans (le_max_left _ _))
    (by decide : 4 ≤ 7) hAmax hTangGate hS (hX K le_rfl).toIsStageBase hFst
  have hTube' (τ : ℝ) (hτ : τ ∈ Icc 0 S.T) :
      (X K).lam τ ∈ Icc 𝒦⁻¹ 𝒦 ∧ IsControlledTube 𝒦 L (ϱ/S.ε) ((X K).lam τ/S.ε)
        (fun s ↦ S.ε⁻¹ • γ s τ) (e₁ · τ) (e₂ · τ) := by
    obtain ⟨hS',hC'⟩ := hTube hε hT (by decide : 2 ≤ 7) hFst τ hτ ϱ ⟨hϱ.1,hϱdg⟩
    exact ⟨⟨(inv_anti₀ (by linarith [(le_max_right L 4).trans hKg] : 0 < Kg) hKgeo).trans hS'.1,
      hS'.2.trans hKgeo⟩,controlled_tube_mono hC' hKgeo⟩
  let E₀ := slowTube hw L T₀ ϱ b S (X K) Φ βₐ 0 0
  refine ⟨E₀.Θ,E₀.v,slowLog hw L b S (X K) Φ βₐ,?_⟩
  refine assemble_tube hw hL hT₀ hε hc hcT hϱ.1 hϱS hϱρ hRad hK hFst hTube'
    (hX K le_rfl).field.1.1 hField (hX K le_rfl).correction.2.2.1 hPhase.1 hExp hΞ
    (fun f hf k hk q hq s t ht ↦ ((hSlowCurve f hf k (hk.trans (by decide)) q hq s t ht).trans
      (le_max_right _ _)).trans hKA) (fun s t ht ↦ (htan t ht s).trans
        (mul_le_mul_of_nonneg_right hKBt (inv_nonneg.mpr (abs_nonneg _)))) hWeights

end GPFilament
