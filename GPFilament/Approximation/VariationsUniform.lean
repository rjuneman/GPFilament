/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.VariationsGeometry
public import GPFilament.Approximation.StageInductionFamilyScaled
import GPFilament.Approximation.InitialGraphFamilyScale
public import GPFilament.Approximation.StageResidualFamily
public import GPFilament.Linear.MovingDensity
import GPFilament.Approximation.FirstStageFamily
import GPFilament.Conclusion.TerminalStageFamily
import GPFilament.Approximation.VariationsScales
import GPFilament.Approximation.VariationsTransport
import GPFilament.Approximation.ApproximationCoreConstant
import GPFilament.Approximation.CycleGeometry
import GPFilament.Approximation.CycleFamilyFinish
import GPFilament.Approximation.StageResidualFamilySmooth
import GPFilament.Approximation.ChartForcingInputs
import GPFilament.Curve.CurveExistenceBounds
import GPFilament.Curve.Field
import GPFilament.Linear.TerminalTubeScales

/-! # Approximation of initial curves in a fixed-size neighbourhood -/

@[expose] public noncomputable section

open Set Function MeasureTheory
open scoped ContDiff Matrix

namespace GPFilament


open Variations

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation:74 v:74 " ×ₑ " v':75 => WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp v')

set_option maxHeartbeats 4500000 in
/-- A11: `stage_variations` on a neighbourhood of fixed size. The initial curves are `γ₀(·, 0) + h(·, ε p)`, where `h` is small with `k₀` derivatives and bounded with all derivatives. So the parameter `p` is again the
variation of the initial curve divided by `ε`. The size of the neighbourhood does not depend on `ε` or on the bounds `Mh`; `δ` is any small number, and the number of stages `K` depends on `N` and `M` only. -/
theorem stage_variations_uniform {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {L T : ℝ} {γ₀ : ℝ → ℝ → ℝ³} (hγ₀ : IsAdmissibleFlow L T γ₀) {w : ℝ → ℝ} (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r) :
    ∃ a > 0, ∃ k₀ : ℕ, ∀ Mh : ℕ → ℝ, ∃ d ∈ Ioc 0 r, ∀ δ ∈ Ioo 0 d,
      ∀ (N : ℕ) (M κ : ℝ) (K : ℕ), 0 < K → 4 * (M + (N : ℝ) + 8) ≤ (K : ℝ) →
        ∃ (B ε₀ : ℝ) (q : ℕ), 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀,
          ∀ {V' : Set P} {h : ℝ → P → ℝ³}, IsOpen V' → Convex ℝ V' → V'.Nonempty →
            (∀ p ∈ V', Periodic (h · p) L) → IsBoundedFamily k₀ (fun _ ↦ a) V' h →
            (∀ n, IsBoundedFamily n Mh V' h) →
            let V : Set P := {p | ε • p ∈ V'}
            ∃ (D : ℕ → P → TerminalStage) (a : P → ℝ → ℝ → ℝ), let H : ℝ := B * |Real.log ε| ^ q
              (∀ p ∈ V, SolvesRefinedLaw L T δ ε w (fun s _ ↦ (D 0 p).Γ s 0) (D 0 p).Γ (a p)) ∧
              (∀ k ≤ K, IsSmoothStageFamily V T (D k) ∧ HasPhysicalJets V T N ε H (fun p ↦ (D k p).U) ∧ HasProfileBound w V T (δ / 5) N ε (H * ε) (D k) ∧
                (∀ t ∈ Icc 0 T, IsBoundedFamily N (fun _ ↦ H * ε) V (fun s p ↦ (D k p).Γ s t - (D 0 p).Γ s t)) ∧
                ∀ p ∈ V, IsConstantSpeedFamily L T (D k p).Γ ∧ IsOrientedNormalFrame L T (D k p).Γ (D k p).e₁ (D k p).e₂ ∧ (∀ s, (D k p).Γ s 0 = (D 0 p).Γ s 0) ∧
                  IsReparametrisation L (fun s ↦ γ₀ s 0 + h s (ε • p)) ((D k p).Γ · 0) ∧ ∀ t ∈ Icc 0 T, ∀ s, (D k p).U ((D k p).Γ s t) t = 0) ∧
              HasPhysicalJets V T N ε (H * ε ^ 2) (fun p ↦ gpResidual ε T (D 0 p).U) ∧ (∀ p ∈ V, ∀ t ∈ Icc 0 T, ∀ x, (D K p).U x t = 0 ↔ x ∈ range ((D K p).Γ · t)) ∧
              ∀ Y : P → ℝ³ → ℝ → ℝ³, ContDiffOn ℝ ∞ (fun z : P × ℝ³ × ℝ ↦ Y z.1 z.2.1 z.2.2) (V ×ˢ univ ×ˢ Icc 0 T) →
                (∀ i ≤ N, ∀ p ∈ V, ∀ v : Fin i → P, (∀ l, ‖v l‖ ≤ 1) → ∀ t ∈ Icc 0 T, ∀ l ≤ N + 1, ∀ x, ‖iteratedFDeriv ℝ l (fun x ↦ iteratedFDerivWithin ℝ i (fun q ↦ Y q x t) V p v) x‖ ≤ κ ∧
                  ‖iteratedFDeriv ℝ l (fun x ↦ iteratedFDerivWithin ℝ i (fun q ↦ derivWithin (Y q x) (Icc 0 T) t) V p v) x‖ ≤ κ) →
                ∀ i ≤ N, ∀ p ∈ V, ∀ v : Fin i → P, (∀ l, ‖v l‖ ≤ 1) → ∀ t ∈ Icc 0 T, ∀ j ≤ 2,
                  let F : ℝ³ → ℂ := fun x ↦ iteratedFDerivWithin ℝ i (fun q ↦ (fun f : ℝ³ → ℝ → ℂ ↦ backgroundDefect T f (Y q) 0)^[j] (gpResidual ε T (D K q).U) x t) V p v
                  ContDiff ℝ ∞ F ∧ (∀ l ≤ N, Integrable fun x ↦ ‖iteratedFDeriv ℝ l F x‖ ^ 2) ∧ hNorm N F ≤ ε ^ M := by
  classical
  let _ : Fact (0 < L) := ⟨hγ₀.length_pos⟩
  have hT := hγ₀.time_pos
  obtain ⟨c₀,hc₀⟩ := Approximation.core_constant_from_one hw
  obtain ⟨R,hR,𝔞,b,hbc,hflow,hb⟩ := CurveExistence.exists_background hγ₀ c₀
  obtain ⟨ρ₁,hρ₁,ρ,hρ,U,𝔾,h𝔾⟩ := field_tame (L := L) hR
  have hc : 0 ≤ c₀ := (abs_nonneg _).trans (hc₀ 1 le_rfl)
  have hcZero : |(0 : ℝ)| ≤ c₀ := by simpa only [abs_zero] using hc
  obtain ⟨Bbg,_,hBackground⟩ := GPFilament.Cycle.fast_background hT hb hc 0
  have hBack : IsBackgroundFamily L R 𝔞 0 0 0 Bbg (Icc 0 T) b := by
    simpa only [one_mul] using (hBackground one_pos le_rfl (one_mul T)
      (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩) hcZero).1
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  obtain ⟨rI,hrI,hInd⟩ :=
    stage_induction_family_scaled (P := P) hw hT h𝔾 hb hflow hc₀
  obtain ⟨rF,hrF,hFirst⟩ := first_stage_family (P := P) hw hT h𝔾 hb hc₀
  obtain ⟨rT,hrT,hTerminal⟩ := terminal_stage_family (P := P) hw hT h𝔾 hb hc₀
  obtain ⟨rR,hrR,hResidual⟩ := stage_residual_family (P := P) hw hT h𝔾 hb hc₀
  obtain ⟨rLaw,hrLaw,hLaw⟩ := corrected_chart_from hT hw h𝔾 hb hc₀
  obtain ⟨r₀,hr₀,hr₀I,hr₀F,hr₀T,hr₀R,hr₀Law,hr₀ρ⟩ := common_radius hrI hrF hrT hrR hrLaw hρ
  obtain ⟨kg,ag,hag,hInd⟩ := hInd r₀ ⟨hr₀,hr₀I⟩
  obtain ⟨k₀,a₀,ha₀,hInitial⟩ :=
    initial_graph_family_small (P := P) hγ₀.length_pos hρ₁ (hBack.slice 0 h0).1 kg hag
  refine ⟨a₀,ha₀,k₀,?_⟩
  intro Mh
  obtain ⟨Mg,hInitial⟩ := hInitial Mh
  obtain ⟨N₀,ρI,hρI,hInd⟩ := hInd Mg
  obtain ⟨dF,hdF,hFirst⟩ := hFirst r₀ ⟨hr₀,hr₀F⟩ N₀
  let ρ₀ := ρI
  have hρ₀ : 0 < ρ₀ := hρI
  obtain ⟨C₀,dI,hdI,hInd⟩ := hInd ρ₀ ⟨hρ₀,le_rfl⟩
  obtain ⟨dT,hdT,hTerminal⟩ := hTerminal r₀ ⟨hr₀,hr₀T⟩ N₀ ρ₀ hρ₀ C₀
  obtain ⟨dR,hdR,hResidual⟩ := hResidual r₀ ⟨hr₀,hr₀R⟩ N₀ ρ₀ hρ₀ C₀
  obtain ⟨dMatch,hdMatch,hdI',hdF',hdT',hdR'⟩ := matching_radius hr hdI hdF hdT hdR
  refine ⟨dMatch,⟨hdMatch.1,hdMatch.2.le⟩,?_⟩
  intro δ hδMatch N M κ K hK hDepth₀
  obtain ⟨J,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  have hDepth : M + N + 7 ≤ ((J + 5) / 4 : ℝ) := by
    push_cast [Nat.succ_eq_add_one] at hDepth₀
    linarith
  have hδ := hδMatch.1
  have hδI := hδMatch.2.le.trans hdI'
  have hδF := hδMatch.2.le.trans hdF'
  have hδT := hδMatch.2.le.trans hdT'
  have hδR := hδMatch.2.le.trans hdR'
  let d := 4/5 * δ
  have hd : 0 < d := mul_pos (by norm_num) hδ
  have hdδ : d ≤ δ := by dsimp only [d]; linarith
  have hProfileRadius : d/4 = δ/5 := by dsimp only [d]; ring
  obtain ⟨eLaw,heLaw,hLaw⟩ := hLaw δ hδ
  obtain ⟨eLog,heLog,hLogSmall⟩ := small_log_radius
  obtain ⟨mR,qR,CR,hResidual⟩ := hResidual d ⟨hd,hdδ.trans hδR⟩ (N+2)
  obtain ⟨mT,qT,CT,hTerminal⟩ := hTerminal d ⟨hd,hdδ.trans hδT⟩ N
  let m := max mR mT
  have hmR : mR ≤ m := le_max_left _ _
  have hmT : mT ≤ m := le_max_right _ _
  obtain ⟨qI,CI,eI,heI,hInd⟩ := hInd δ ⟨hδ,hδI⟩ d ⟨hd,le_rfl⟩ J m
  obtain ⟨qF,CF,eF,heF,hFirst⟩ := hFirst δ ⟨hδ,hδF⟩ d ⟨hd,le_rfl⟩ N
  obtain ⟨Ctransport,hCtransport,hTransport⟩ := transport_reserve (P := P) N κ
  let BR := max 1 CR * (max 1 CI) ^ qR
  let BT := max 1 CT * (max 1 CI) ^ qT
  have hBR : 0 ≤ BR := by dsimp only [BR]; positivity
  have hBT : 0 ≤ BT := by dsimp only [BT]; positivity
  let B := max 1 (max CF (max BR BT))
  let q := max qF (max (qI*qR) (qI*qT))
  have hB : 0 ≤ B := zero_le_one.trans (le_max_left _ _)
  have hBRB : BR ≤ B := by dsimp only [B]; simp
  have hBTB : BT ≤ B := by dsimp only [B]; simp
  have hCFB : CF ≤ B := by dsimp only [B]; simp
  obtain ⟨eGate,heGate,hGate⟩ := TerminalTube.pow_log_small (a := 1 / 4) (by norm_num) B q zero_lt_one
  obtain ⟨eRes,heRes,hReserve⟩ := log_reserve (Ctransport*B) q
  let e := min eLaw (min (min eLog eI) (min (min eF eGate) eRes))
  have he : 0 < e := lt_min heLaw (lt_min (lt_min heLog heI)
    (lt_min (lt_min heF heGate) heRes))
  have heL : e ≤ eLaw := by dsimp only [e]; simp
  have heLog' : e ≤ eLog := by dsimp only [e]; simp
  have heI' : e ≤ eI := by dsimp only [e]; simp
  have heF' : e ≤ eF := by dsimp only [e]; simp
  have heGate' : e ≤ eGate := by dsimp only [e]; simp
  have heRes' : e ≤ eRes := by dsimp only [e]; simp
  refine ⟨B,e,q,he,?_⟩
  intro ε hε V' h hV' hConv' hNonempty' hPeriodic hSmall hh
  let V := {p : P | ε • p ∈ V'}
  rw [← hProfileRadius]
  have hepos : 0 < ε := hε.1
  have heIn (E : ℝ) (hE : e ≤ E) : ε ∈ Ioo 0 E := ⟨hepos,hε.2.trans_le hE⟩
  obtain ⟨he₁,hLog⟩ := hLogSmall ε (heIn eLog heLog')
  have hV : IsOpen V := isOpen_parameter_dilation hV' ε
  have hConv : Convex ℝ V := convex_parameter_dilation hConv' ε
  have hNonempty : V.Nonempty := nonempty_parameter_dilation hNonempty' hepos.ne'
  have hOne : (1 : ℝ) ∈ Ioc 0 1 := ⟨one_pos,le_rfl⟩
  obtain ⟨gInit,gTan,lamInit,hInit,hReparam'⟩ := hInitial 1 hOne hV' hConv' hPeriodic
    (by simpa only [one_smul] using hSmall) hh
  have hReparam := initial_chart_parameter_dilation (paramScale := ε) hReparam'
  obtain ⟨S,X,u₀,g₀,lam₀,hSε,hSϱ,hSδ,hSet,hSlow,hStages,_,_,_,_,hStart,hGraph,hChart,hBounds,
    hDefect,hNear⟩ := hInd ε (heIn eI heI') hV' hConv' hNonempty' hOne
      ⟨hepos,he₁⟩ (by rw [one_mul]) hInit
  let G := CI * |Real.log ε| ^ qI
  let H := B * |Real.log ε| ^ q
  let A (k : ℕ) := ε ^ ((k + 5) / 4 : ℝ)
  have hG : 0 ≤ G := zero_le_one.trans (hSet.member hNonempty.some hNonempty.some_mem).logs.1
  have hSεpos : 0 < S.ε := hSε.symm ▸ hepos
  have hHH : 0 ≤ H := mul_nonneg hB (by positivity)
  have hBound (C : ℝ) (k : ℕ) (hB' : max 1 C * (max 1 CI) ^ k ≤ B) (hk : qI*k ≤ q) :
      C * G ^ k ≤ H := by
    calc
      _ ≤ max 1 C * ((max 1 CI) * |Real.log ε| ^ qI) ^ k :=
        mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ hG
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) _)
          (pow_nonneg hG _) (zero_le_one.trans (le_max_left _ _))
      _ = (max 1 C * (max 1 CI) ^ k) * |Real.log ε| ^ (qI*k) := by
        rw [mul_pow,pow_mul,mul_assoc]
      _ ≤ H := log_term_le hB' hB hk hLog
  have hRB := hBound CR qR hBRB ((le_max_left _ _).trans (le_max_right _ _))
  have hTB := hBound CT qT hBTB ((le_max_right _ _).trans (le_max_right _ _))
  have hFB : CF * |Real.log ε| ^ qF ≤ H := log_term_le hCFB hB (le_max_left _ _) hLog
  have hGate' : H * S.ε ^ (1 / 4 : ℝ) ≤ 1 := hSε.symm ▸ hGate ε (heIn eGate heGate')
  have gate (C : ℝ) (hc : C ≤ H) : C * S.ε ^ (1 / 4 : ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hSεpos.le _)).trans hGate'
  have hAmp (k : ℕ) : 0 < A k := Real.rpow_pos_of_pos hepos _
  have hAmpMax (k : ℕ) : A k ≤ S.ε ^ (5 / 4 : ℝ) := by
    rw [hSε]
    exact Real.rpow_le_rpow_of_exponent_ge hepos he₁ (by linarith only [Nat.cast_nonneg (α := ℝ) k])
  have hδST : S.δ ≤ dT := hSδ.symm ▸ hδT
  have hδSR : S.δ ≤ dR := hSδ.symm ▸ hδR
  have hSlowR : HasSlowVariation V T mR (S.ε*G) S.u := by
    rw [hSε]
    intro v hv
    exact CurveStep.finite_family_mono (hSlow v hv) hmR (fun _ _ ↦ le_rfl)
  have hNearT : IsBoundedFamily mT (fun _ ↦ G*S.ε) (Icc 0 T ×ˢ V) (S.u-u₀) := by
    rw [hSε]
    exact CurveStep.finite_family_mono hNear hmT (fun _ _ ↦ le_rfl)
  obtain ⟨D₀,hSmooth₀,hGeom₀,hField₀,hResidual₀,hProfile₀⟩ := hFirst ε (heIn eF heF') hV hConv
    hNonempty hGraph hChart hBounds hDefect
  have hTerminalAt (k : ℕ) (hk : k ≤ J) := hTerminal hV hConv hNonempty hSϱ hδST
    (hAmp k) (hAmpMax k) (gate (CT*G^qT) hTB)
    (CurveStep.family_setting_mono hSet hmT) (CycleFamily.family_stage_mono (hStages k hk) hmT)
    hGraph hChart (hBounds mT).1 hNearT
  let β (k : ℕ) (hk : k ≤ J) := (hTerminalAt k hk).choose
  let Dstage (k : ℕ) (hk : k ≤ J) (p : P) :=
    stageTerminal L b (S.member p) ((X k).member p) (fun s τ ↦ β k hk s (τ,p))
  have hStageData (k : ℕ) (hk : k ≤ J) := (hTerminalAt k hk).choose_spec
  let D : ℕ → P → TerminalStage
    | 0 => D₀
    | k+1 => if hk : k ≤ J then Dstage k hk else D₀
  have hD (k : ℕ) (hk : k ≤ J) : D (k+1) = Dstage k hk := dite_eq_left hk
  let γ (p : P) (s t : ℝ) := (chartGeometry L (fun v : ℝ × P ↦ b v.1) u₀ g₀ lam₀ s (t,p)).1
  have hLawAt (p : P) (hp : p ∈ V) :
      ∃ a : ℝ → ℝ → ℝ, SolvesRefinedLaw L T δ ε w (fun s _ ↦ (D₀ p).Γ s 0) (D₀ p).Γ a := by
    obtain ⟨a,ha⟩ := hLaw ε (heIn eLaw heL) (state_slice_smooth (hBounds 0).1.smooth hp)
      (ChartForcing.graph_small_mono (fun t ht ↦ hGraph (t,p) ⟨ht,hp⟩) hr₀Law)
      (fun t ht ↦ hChart (t,p) ⟨ht,hp⟩) (hDefect p hp)
    exact ⟨a,refined_law_congr ha (hGeom₀ p hp).1⟩
  let a (p : P) := if hp : p ∈ V then (hLawAt p hp).choose else 0
  have hInitStage (k : ℕ) (hk : k ≤ J) (p : P) (hp : p ∈ V) :=
    initial_charts h𝔾 hr₀ρ hT.le hBack hp hGraph (hBounds 0).1.smooth hChart
      (gInit := fun s p ↦ gInit s (ε • p)) (gTan := fun s p ↦ gTan s (ε • p))
      (lamInit := fun p ↦ lamInit (ε • p))
      (hStages k hk).toIsFamilyBase (hSet.member p hp).scale.2.2.1.le
      (fun s ↦ (hStart p hp s).1) (fun s ↦ (hStart p hp s).2) (hReparam p hp).1
      (fun s τ ↦ β k hk s (τ,p))
  have hReparam₀ (p : P) (hp : p ∈ V) :
      IsReparametrisation L (fun s ↦ γ₀ s 0 + h s (ε • p)) ((D₀ p).Γ · 0) := by
    obtain ⟨σ,hσ,hσs,hσp,hσe⟩ := (hReparam p hp).2
    exact ⟨σ,hσ,hσs,hσp,fun s ↦ by
      change (D₀ p).Γ s 0 = γ₀ (σ s) 0 + h (σ s) (ε • p)
      calc
        _ = _ := ((hGeom₀ p hp).1 s 0 h0).trans ((hInitStage 0 (Nat.zero_le _) p hp).1 s)
        _ = (b 0).c (σ s) + h (σ s) (ε • p) := by simpa only [one_smul] using hσe s
        _ = _ := by rw [hbc]⟩
  have hRAt (k : ℕ) (hk : k ≤ J) := hResidual hV hConv hNonempty hSϱ hδSR (hAmp k)
    (hAmpMax k) (CurveStep.family_setting_mono hSet hmR) hSlowR
    (gate (CR*G^qR) hRB)
    (CycleFamily.family_stage_mono (hStages k hk) hmR)
  have hProfileMono {D' : P → TerminalStage} {B' : ℝ} (hb' : B' ≤ H*ε)
      (hprof : HasProfileBound w V T (d/4) N ε B' D') : HasProfileBound w V T (d/4) N ε (H*ε) D' :=
    fun t ht s p hp y hy i hi ↦ (hprof t ht s p hp y hy i hi).trans
      (mul_le_mul_of_nonneg_right hb' (by positivity))
  have hFieldMono {f : P → ℝ³ → ℝ → ℂ} {B' B'' : ℝ} (hb' : B' ≤ B'')
      (hf : HasPhysicalJets V T N ε B' f) : HasPhysicalJets V T N ε B'' f :=
    fun i hi p hp v hv t ht j hj x ↦ (hf i hi p hp v hv t ht j hj x).trans
      (div_le_div_of_nonneg_right hb' (by positivity))
  refine ⟨D,a,?_,?_,?_,?_,?_⟩
  · intro p hp
    change SolvesRefinedLaw L T δ ε w (fun s _ ↦ (D₀ p).Γ s 0) (D₀ p).Γ (a p)
    have hpV : p ∈ V := hp
    have ha : a p = (hLawAt p hpV).choose := dite_eq_left hpV
    rw [ha]
    exact (hLawAt p hpV).choose_spec
  · intro k hk
    cases k with
    | zero =>
      refine ⟨hSmooth₀,hFieldMono hFB hField₀,hProfileMono
        (mul_le_mul_of_nonneg_right hFB hepos.le) hProfile₀,?_,?_⟩
      · intro t ht
        simp only [sub_self,D]
        exact bounded_zero (mul_nonneg hHH hepos.le)
      · intro p hp
        obtain ⟨_,hs,hf,_,hz⟩ := hGeom₀ p hp
        exact ⟨hs,hf,fun _ ↦ rfl,hReparam₀ p hp,hz⟩
    | succ k =>
      have hk' : k ≤ J := by omega
      rw [hD k hk']
      obtain ⟨hs,hGeom,hDiff,hProf⟩ := hStageData k hk'
      refine ⟨hs,?_,?_,?_,?_⟩
      · intro i hi p hp v hv t ht j hj x
        have hfield := (hRAt k hk' i (by omega) p hp v hv t ht).2 j (by omega) x
        rw [hSε] at hfield
        exact hfield.trans (div_le_div_of_nonneg_right hRB (by positivity))
      · have heProfile := congrArg
          (fun e ↦ HasProfileBound w V T (d/4) N e (CT*G^qT*e) (Dstage k hk')) hSε
        exact hProfileMono (mul_le_mul_of_nonneg_right hTB hepos.le) (heProfile.mp hProf)
      · intro t ht
        have hEq : EqOn (uncurry (fun s p ↦ (Dstage k hk' p).Γ s t - γ p s t))
            (uncurry (fun s p ↦ (Dstage k hk' p).Γ s t - (D 0 p).Γ s t)) (univ ×ˢ V) :=
          fun z hz ↦ by rw [uncurry,uncurry,(hGeom₀ z.2 hz.2).1 z.1 t ht]
        apply CurveStep.finite_family_mono (CurveStep.family_congr (hDiff t ht) (fun z hz ↦ (hEq hz).symm)) le_rfl
        intro j hj
        rw [hSε]
        exact mul_le_mul_of_nonneg_right hTB hepos.le
      · intro p hp
        obtain ⟨hspeed,hframe,_,hzero⟩ := hGeom p hp
        have hStartEq (s : ℝ) : (Dstage k hk' p).Γ s 0 = (D₀ p).Γ s 0 :=
          (hInitStage k hk' p hp).2 s |>.trans
            (((hGeom₀ p hp).1 s 0 h0).trans ((hInitStage k hk' p hp).1 s)).symm
        exact ⟨hspeed,hframe,hStartEq,by simpa only [hStartEq] using hReparam₀ p hp,
          fun t ht ↦ (hzero t ht).1⟩
  · exact hFieldMono (mul_le_mul_of_nonneg_right hFB (sq_nonneg _)) hResidual₀
  · rw [hD J le_rfl]
    exact fun p hp t ht ↦ ((hStageData J le_rfl).2.1 p hp).2.2.2 t ht |>.2
  · intro Y hY hYb
    let F (p : P) := gpResidual ε T ((D (J+1) p).U)
    have hF : StageResidualFamily.Smooth V T F :=
      StageResidualFamily.residual_smooth hV.uniqueDiffOn hT (by rw [hD J le_rfl]; exact (hStageData J le_rfl).1.1)
    let E := H * (A J / ε ^ (N+6))
    have hE : 0 ≤ E := by dsimp only [E]; positivity [hHH,(hAmp J).le,hepos]
    have hEnergy : ∀ i ≤ N, ∀ p ∈ V, ∀ v : Fin i → P, (∀ l, ‖v l‖ ≤ 1) → ∀ t ∈ Icc 0 T, ∀ j ≤ 2,
        hNorm (N+2) (fun x ↦ StageResidualFamily.jet V (StageResidualFamily.timeJet T j F) i v p x t) ≤ E ∧
        ∀ l ≤ N+2, Integrable fun x ↦ ‖iteratedFDeriv ℝ l
          (fun x ↦ StageResidualFamily.jet V (StageResidualFamily.timeJet T j F) i v p x t) x‖ ^ 2 := by
      intro i hi p hp v hv t ht j hj
      have hh := (hRAt J le_rfl i (by omega) p hp v hv t ht).1 j (by omega)
      rcases hh with ⟨_,hInt,hNorm⟩
      simp only [F,hD J le_rfl,StageResidualFamily.jet,StageResidualFamily.timeJet]
      rw [hSε] at hInt hNorm
      refine ⟨hNorm.trans ?_,hInt⟩
      calc
        _ ≤ H * A J / ε^(N+2+j+2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hRB (hAmp J).le) (by positivity)
        _ ≤ E := by
          rw [mul_div_assoc]
          apply mul_le_mul_of_nonneg_left _ hHH
          exact div_le_div_of_nonneg_left (hAmp J).le (by positivity)
            (by
              rw [← Real.rpow_natCast,← Real.rpow_natCast]
              apply Real.rpow_le_rpow_of_exponent_ge hepos he₁
              exact_mod_cast (show N+2+j+2 ≤ N+6 by omega))
    have hBudget : Ctransport*E ≤ ε ^ M := by
      change Ctransport * (H * (A J / ε ^ (N+6))) ≤ ε ^ M
      rw [← mul_assoc]
      apply residual_power hepos he₁ (mul_nonneg hCtransport hHH)
      · push_cast
        exact (le_of_eq (by ring)).trans hDepth
      · have hb := hReserve ε (heIn eRes heRes')
        simpa only [H,mul_assoc] using hb
    intro i hi p hp v hv t ht j hj
    obtain ⟨hSm,hInt,hBound⟩ := hTransport hV hT hE hF hY hYb hEnergy i hi p hp v hv t ht j hj
    exact ⟨hSm,hInt,hBound.trans hBudget⟩


end GPFilament
