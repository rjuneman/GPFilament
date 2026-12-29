/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CycleFinish
public import GPFilament.Approximation.CycleMotion

/-! # One complete step of the GP filament iteration -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament

open GPFilament.Cycle CurveStep ModulationTime MotionTaylor PhaseKernel ProfileUpdate SymbolCalculus TubeStep InnerField

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 10000000 in
/-- A7 (Lemma 6.4): one step of the iteration. The wave is inserted, the curve moves, a batch of inner corrections removes the residual in the tube, and the next wave has the size `ε^(1/4) A`. -/
theorem improve_stage {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀) {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T₀ R 𝔞 δ 𝔠 b) (hc₀ : ∀ r ≥ 1, |coreConstant w r| ≤ c₀) :
    ∃ r₁ > 0, ∀ r₀ ∈ Ioc 0 r₁, ∀ N : ℕ → ℝ, ∃ ρₘ > 0, ∀ ρ₀ ∈ Ioc 0 ρₘ, ∃ C₁ : ℕ → ℝ, ∀ C₀ : ℕ → ℝ, (∀ n, C₁ n ≤ C₀ n) → ∃ d > 0, ∀ ϱ ∈ Ioc 0 d, ∀ m : ℕ, ∃ (m' p : ℕ) (C : ℝ), ∀ {S : StageSetting} {G A : ℝ} {X : StageData},
      S.ϱ = ϱ → S.δ ≤ d → IsStageSetting L T₀ r₀ ρ₁ N b m' G S → C * G ^ p * S.ε ^ (1 / 4 : ℝ) ≤ 1 → 0 < A → A ≤ S.ε ^ (5 / 4 : ℝ) → IsStage hw L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m' G A X →
      ∃ X' : StageData, IsStage hw L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m (C * G ^ p) (S.ε ^ (1 / 4 : ℝ) * A) X' ∧ X'.α = X.α + X.a ∧ X'.β = X.β + X.b ∧
        IsBoundedFamily m (fun _ ↦ C * A) (Icc 0 S.T) (X'.z - X.z) ∧
        IsSplitSymbol w m (C * G ^ p * S.ε * A) S.ε (univ ×ˢ Icc 0 S.T) S.R (fun v y ↦ X'.Θ v y - X.Θ v y) := by
  classical
  have hL : 0 < L := Fact.out
  obtain ⟨rT,hrT,hTubeStep⟩ := tube_step hw hT₀ h𝔾 hb hc₀
  obtain ⟨rG,hrG,m₀,hm₀,hMotion⟩ := stage_motion hT₀ h𝔾 hb hc₀
  refine ⟨min rT rG,lt_min hrT hrG,?_⟩
  intro r₀ hr₀ N
  obtain ⟨M,hM,ρG,hρG,hMotion⟩ := hMotion N
  obtain ⟨ρT,hρT,hTubeStep⟩ := hTubeStep r₀ ⟨hr₀.1,hr₀.2.trans (min_le_left _ _)⟩ N
  refine ⟨min ρT ρG,lt_min hρT hρG,?_⟩
  intro ρ₀ hρ₀
  obtain ⟨C₁,hTubeStep⟩ := hTubeStep ρ₀ ⟨hρ₀.1,hρ₀.2.trans (min_le_left _ _)⟩
  refine ⟨C₁,?_⟩
  intro C₀ hC₀
  obtain ⟨dT,hdT,hTubeStep⟩ := hTubeStep C₀ hC₀
  obtain ⟨dF,hdF,hField⟩ := stage_global_field hw hL hm₀ M
  obtain ⟨dS,hdS,hSource⟩ := next_source_bounds hw hL hm₀ M
  obtain ⟨dW,hdW,hCycle⟩ := cycle_wave hL hm₀ M
  let d := min (min (1/2) ρ₀) (min dW (min dT (min dF dS)))
  refine ⟨d,lt_min (lt_min (by norm_num) hρ₀.1) (lt_min hdW (lt_min hdT (lt_min hdF hdS))),?_⟩
  intro ϱ hϱ m
  have hd₁ : d ≤ 1/2 := (min_le_left _ _).trans (min_le_left _ _)
  have hdρ : d ≤ ρ₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hdW' : d ≤ dW := (min_le_right _ _).trans (min_le_left _ _)
  have hdT' : d ≤ dT := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hdF' : d ≤ dF := (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hdS' : d ≤ dS := (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  obtain ⟨n,pW,CW,hCycle⟩ := hCycle ϱ hϱ.1 (hϱ.2.trans hdW') m
  let J := n+4
  obtain ⟨k,pS,CS,hSource⟩ := hSource n J le_rfl
  obtain ⟨CC,hCC,hCore⟩ := cut_core_error (w := w) m J
  obtain ⟨CI,hCI,hImag⟩ := imag_cut_error hw m J (by dsimp [J]; omega)
  let n₀ := max 7 (max (n+3) (max (k+3) m))
  let n₁ := n₀+10
  obtain ⟨nT,pT,CT,hTubeStep⟩ := hTubeStep J n₁ (by dsimp [J]; omega)
  let V (g : ℝ) := g+max 0 CT*g^pT
  let W (g : ℝ) := V g + max 0 CS*(V g)^pS*V g + orderBound M n*max 0 CT*g + orderBound M n*g
  let D (g : ℝ) := max 0 CW*(W g)^pW
  let All (g : ℝ) := 16*g + V g + W g + 32*M 0*V g + D g + 2*g*D g + CC*V g + CI*V g + max 0 CT
  have hP := PolynomialBound.id
  have hCT := PolynomialBound.const (le_max_left 0 CT)
  have hOrd := PolynomialBound.const (orderBound_nonneg M n)
  have hV : PolynomialBound V := hP.add (hCT.mul (hP.pow pT))
  have hW : PolynomialBound W :=
    ((hV.add (((PolynomialBound.const (le_max_left 0 CS)).mul (hV.pow pS)).mul hV)).add ((hOrd.mul hCT).mul hP)).add (hOrd.mul hP)
  have hD : PolynomialBound D := (PolynomialBound.const (le_max_left 0 CW)).mul (hW.pow pW)
  have hAll : PolynomialBound All :=
    (((((((((PolynomialBound.const (by norm_num : (0:ℝ) ≤ 16)).mul hP).add hV).add hW).add
      ((PolynomialBound.const (mul_nonneg (by norm_num : (0:ℝ) ≤ 32) (hM 0))).mul hV)).add hD).add
      (((PolynomialBound.const (by norm_num : (0:ℝ) ≤ 2)).mul hP).mul hD)).add
      ((PolynomialBound.const hCC).mul hV)).add ((PolynomialBound.const hCI).mul hV)).add hCT
  obtain ⟨C,p,hC,hAll⟩ := hAll
  refine ⟨max nT n₁,p,C,?_⟩
  intro S G A X hϱeq hδ hS hSmall hA hA' hX
  let ε := S.ε
  let T := S.T
  let c := S.c
  let Q := C*G^p
  let V₁ := V G
  let W₁ := W G
  let D₁ := D G
  let Anew := ε^(1/4:ℝ)*A
  have hG := hS.logs.1
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  have hε := hS.scale.1
  have hT := hS.scale.2.2.1
  have hρt := hS.scale.2.2.2.2.1
  obtain ⟨hc,_,_,hε₁,_,_,_,_,hQuarter,hPow⟩ := curve_scales hS
  have hAe : A ≤ ε := hA'.trans hPow
  have hV₁ := hV.nonneg hG
  have hW₁ := hW.nonneg hG
  have hD₁ := hD.nonneg hG
  have hBQ := (hAll G hG).2
  have hM₀ := hM 0
  have hGeo : 0 ≤ 32*M 0*V₁ := by positivity
  have hWaveProd : 0 ≤ 2*G*D₁ := by positivity
  have hBounds : 16*G ≤ Q ∧ V₁ ≤ Q ∧ W₁ ≤ Q ∧ 32*M 0*V₁ ≤ Q ∧ D₁ ≤ Q ∧
      2*G*D₁ ≤ Q ∧ CC*V₁ ≤ Q ∧ CI*V₁ ≤ Q := by
    change 16*G + V₁ + W₁ + 32*M 0*V₁ + D₁ + 2*G*D₁ + CC*V₁ + CI*V₁ + max 0 CT ≤ Q at hBQ
    have h₀ : 0 ≤ CC*V₁ := by positivity
    have h₁ : 0 ≤ CI*V₁ := by positivity
    exact ⟨by linarith [le_max_left 0 CT],by linarith [le_max_left 0 CT],by linarith [le_max_left 0 CT],
      by linarith [le_max_left 0 CT],by linarith [le_max_left 0 CT],by linarith [le_max_left 0 CT],
      by linarith [le_max_left 0 CT],by linarith [le_max_left 0 CT]⟩
  obtain ⟨h16,hVQ,hWQ,hMQ,hDQ,hDGQ,hCQ,hIQ⟩ := hBounds
  have hGV : G ≤ V₁ := le_add_of_nonneg_right (by positivity)
  have hVW : V₁ ≤ W₁ := by
    unfold W₁ W
    linarith [show 0 ≤ max 0 CS*(V G)^pS*V G by positivity,
      mul_nonneg (mul_nonneg (orderBound_nonneg M n) (le_max_left 0 CT)) hG₀,mul_nonneg (orderBound_nonneg M n) hG₀]
  have hCTG : CT*G^pT ≤ V₁ := by
    have H := mul_le_mul_of_nonneg_right (le_max_right 0 CT) (pow_nonneg hG₀ pT)
    exact H.trans (le_add_of_nonneg_left hG₀)
  have hCT : CT ≤ C := by
    have H : All 1 ≤ C := by simpa only [one_pow,mul_one] using (hAll 1 le_rfl).2
    refine (le_max_right 0 CT).trans (le_trans ?_ H)
    unfold All
    have h1 := hV.nonneg (x := 1) le_rfl
    have h2 := hW.nonneg (x := 1) le_rfl
    have h3 := hD.nonneg (x := 1) le_rfl
    linarith [show 0 ≤ 32*M 0*V 1 by positivity,show 0 ≤ CC*V 1 by positivity,show 0 ≤ CI*V 1 by positivity]
  have hεQ : ε ≤ ε^(1/4:ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hε hε₁.le (by norm_num : (1/4:ℝ) ≤ 1)
  have hsmall {b : ℝ} (hb : b ≤ Q) : b*ε^(1/4:ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hε.le _)).trans hSmall
  have hq₀ : 0 ≤ Q := mul_nonneg hC (pow_nonneg hG₀ _)
  have hQe : Q*ε ≤ 1 := (mul_le_mul_of_nonneg_left hεQ hq₀).trans hSmall
  have hεG : ε*G ≤ 1/16 := by nlinarith only [hQe,mul_le_mul_of_nonneg_right h16 hε.le]
  obtain ⟨hs,hRδ,_⟩ := stage_scales hS hδ hd₁ hεG
  have hR := hs.scales.2.2.2.1
  have hεV : ε*V₁ ≤ 1 := by rw [mul_comm]; exact (mul_le_mul_of_nonneg_right hVQ hε.le).trans hQe
  have hsV : IsStageScale V₁ ε S.R (Icc 0 T) := stageScale_of_larger hs hGV hεV
  have hsU : IsStageScale V₁ ε S.R (tubeTimes T) :=
    ⟨(convex_Icc 0 T).prod convex_univ,time_unique hT,hsV.scales⟩
  have hϱε : ε ≤ S.ϱ := by
    apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hG)
    exact hS.logs.2.2.2.2.2.2.trans (by simpa only [mul_comm] using hS.logs.2.2.2.2.2.1)
  have hClose : M 0*(ε^(5/4:ℝ)*V₁) ≤ S.ϱ/32 := by
    have hE : ε^(5/4:ℝ) = ε*ε^(1/4:ℝ) := by rw [show (5/4:ℝ) = 1+1/4 by norm_num,Real.rpow_add hε,Real.rpow_one]
    rw [hE]
    have H := mul_le_mul_of_nonneg_right (hsmall hMQ) hε.le
    nlinarith only [H,hϱε]
  obtain ⟨Y,Φ,βₐ,hY,hα,hβ,hDiff,hDiffr,hΘ,hPhase,hBg,hErr⟩ :=
    hTubeStep (hδ.trans hdT') (setting_mono hS (le_max_left _ _))
      (hsmall (hCTG.trans hVQ)) hA hA' (stage_mono hX (le_max_left _ _))
  have hY₁ := stage_base_enlarge hε.le hc.le (show 0 ≤ Anew by positivity) hCTG hY
  let η := max 0 CT*A
  have hη : 0 ≤ η := by positivity
  have hCTQ : max 0 CT ≤ Q := by
    apply le_trans _ hBQ
    unfold All
    linarith [hGeo,hWaveProd,show 0 ≤ CC*V₁ by positivity,show 0 ≤ CI*V₁ by positivity]
  have hη₁ : η ≤ 1 :=
    ((mul_le_mul_of_nonneg_left hAe (le_max_left _ _)).trans
      (mul_le_mul_of_nonneg_right hCTQ hε.le)).trans hQe
  have hΔ := finite_family_mono hDiff le_rfl
    (fun _ _ ↦ mul_le_mul_of_nonneg_right (le_max_right 0 CT) hA.le)
  have hΔr : IsBoundedFamily n₁ (fun _ ↦ c*η) (Icc 0 T)
      (fun s t ↦ derivWithin ((Y.z-X.z) s) (Icc 0 T) t) := finite_family_mono hDiffr le_rfl (fun _ _ ↦ by
    change CT*c*A ≤ c*(max 0 CT*A)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right 0 CT) hc.le) hA.le).trans_eq (by ring))
  have hPhase₀ : IsStagePhase L ρ₀ b (fun _ ↦ C₀ 0) S 0 Y Φ βₐ :=
    ⟨hPhase.1,fun j hj ↦ by
      have hj₀ : j = 0 := by omega
      subst j
      exact hPhase.2 0 (Nat.zero_le _)⟩
  obtain ⟨hSlow,hNew,hRate,hPer,hOld,hOldRate,hMove,hMoveRate,hNear⟩ :=
    hMotion (n := n₀) (G := G) (H := V₁) (η := η) (X := X) (Y := Y) (C := C₀ 0) (hr₀.2.trans (min_le_right _ _)) ⟨hρ₀.1,hρ₀.2.trans (min_le_right _ _)⟩
      (le_max_left 7 _) hGV hεV hη hη₁ (setting_mono hS (le_max_right _ _))
      (base_mono hX.toIsStageBase (le_max_right _ _)) hY₁ hPhase₀ hΔ hΔr
  let Γ (s t : ℝ) := (chartGeometry L b S.u S.gᵤ S.lamᵤ s t).1
  let γ₀ (s t : ℝ) := (stageGeometry L b S X s t).1
  let γ (s t : ℝ) := (stageGeometry L b S Y s t).1
  let e₁ (s t : ℝ) := (stageGeometry L b S Y s t).2.1
  let e₂ (s t : ℝ) := (stageGeometry L b S Y s t).2.2
  let g := γ-γ₀
  have hγ : γ₀+g = γ := by dsimp [g]; abel
  have hNewC (s : ℝ) (t : ℝ) (ht : t ∈ Icc 0 T) := (hNear s t ht).2.trans hClose
  obtain ⟨U',χ',hU,hχ,hZero,hIn,hCut,hExt⟩ :=
    hField (S := S) (Y := Y) (Γ := Γ) (G := CT*G^pT) (k := n₁) hT hc hε hρt hR (hRδ.trans hdF') (hRδ.trans hdρ)
      (IsTubeFamily.of_le hNew (by dsimp [n₀]; omega)) hNewC hPhase₀ hY.correction.2.2.1
      hY.correction.2.1 hY.outer.1.1 hY.outer.1.2 hBg
  have hk : k ≤ n₀ := by dsimp [n₀]; omega
  have hTubeUnit := pull_tube_unit hT (IsTubeFamily.of_le hNew (by dsimp [n₀]; omega : k+3 ≤ n₀))
  have hVelUnit : ∀ F ∈ ({(fun s (v : ℝ × Unit) ↦ γ s v.1),(fun s v ↦ e₁ s v.1),(fun s v ↦ e₂ s v.1)} :
      Set (ℝ → ℝ × Unit → ℝ³)), IsBoundedFamily k M (tubeTimes T)
        (fun s v ↦ c⁻¹ • fderivWithin ℝ (F s) (tubeTimes T) v (1,0)) := by
    intro F hF
    rcases (by simpa only [mem_insert_iff,mem_singleton_iff] using hF :
      F = (fun s v ↦ γ s v.1) ∨ F = (fun s v ↦ e₁ s v.1) ∨ F = (fun s v ↦ e₂ s v.1))
      with rfl | rfl | rfl
    · have hmem : γ ∈ ({γ,e₁,e₂} : Set (ℝ → ℝ → ℝ³)) := mem_insert γ _
      exact pull_velocity_unit hT hNew.curve.smooth (finite_family_mono (hRate γ hmem) hk (fun _ _ ↦ le_rfl))
    · have hmem : e₁ ∈ ({γ,e₁,e₂} : Set (ℝ → ℝ → ℝ³)) := mem_insert_of_mem _ (mem_insert _ _)
      exact pull_velocity_unit hT hNew.fst.smooth (finite_family_mono (hRate e₁ hmem) hk (fun _ _ ↦ le_rfl))
    · have hmem : e₂ ∈ ({γ,e₁,e₂} : Set (ℝ → ℝ → ℝ³)) :=
        mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))
      exact pull_velocity_unit hT hNew.snd.smooth (finite_family_mono (hRate e₂ hmem) hk (fun _ _ ↦ le_rfl))
  let pr := (ContinuousLinearMap.fst ℝ ℝ Unit).toContinuousAffineMap
  have hBgUnit := TubeStep.background_affine pr
    (show ‖pr.contLinear‖ ≤ 1 from ContinuousLinearMap.norm_fst_le ..)
    (show MapsTo pr (tubeTimes T) (Icc 0 T) from fun _ h ↦ h.1)
    (uniqueDiffOn_Icc hT) (time_unique hT)
    (small_background_mono (by dsimp [n₁]; omega : k ≤ n₁) hCTG hε.le hBg)
  have hRes (j : ℕ) (hj : j ≤ n₁) :
      IsFieldSymbol w j (V₁*ε^(J+1)*A) (J-2) (J-1) (uSet (Icc 0 T)) S.R
        (fieldResidual hw L b S Y Φ βₐ U') :=
    TubeComparison.field_mono (hErr U' hU hIn) hj
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCTG (by positivity)) hA.le)
  have hSrc := hSource (S := S) (Y := Y) (Γ := Γ) (G := V₁) (A := A) (B := V₁) (U := U') (χ := χ') hT hc (by linarith [hS.scale.2.1]) hρt hA.le hV₁
    (hRδ.trans hdS') (hS.logs.2.1.trans hGV) hsU hTubeUnit hVelUnit hNewC hBgUnit hU hχ hZero hIn hCut
    (hRes k (by dsimp [n₁]; omega))
  let H₁ := CycleWave.realResidual ε T c χ' U'
  let H₂ := CycleWave.imagResidual ε T c χ' U'
  let F := CycleWave.source ε T c χ' U'
  rcases hX.wave with ⟨_,hExtOld,B,β₀,hB,hBe,hBA,hβ₀,hβe,hβB,hβOld,hOldWave⟩
  have hnX : n+1 ≤ max nT n₁ := by dsimp [n₁,n₀]; omega
  have hαSlab := slab_spatial_bound hT (show 0 ≤ ε^(5/4:ℝ)*G by positivity) hX.outer.1.1
    (fun j hj hj' p hp ↦ hX.outer.2 j hj (hj'.trans hnX) p hp)
  have hGQ : G ≤ Q := hGV.trans hVQ
  have hGW : G ≤ W₁ := hGV.trans hVW
  have hOrdGW : orderBound M n*G ≤ W₁ := by
    unfold W₁ W
    linarith [show 0 ≤ max 0 CS*(V G)^pS*V G by positivity,
      mul_nonneg (mul_nonneg (orderBound_nonneg M n) (le_max_left 0 CT)) hG₀]
  have hMoveGW : orderBound M n*max 0 CT*G ≤ W₁ := by
    unfold W₁ W
    linarith [show 0 ≤ max 0 CS*(V G)^pS*V G by positivity,mul_nonneg (orderBound_nonneg M n) hG₀]
  have hMoveW : orderBound M n*max 0 CT ≤ W₁ :=
    (le_mul_of_one_le_right (mul_nonneg (orderBound_nonneg M n) (le_max_left 0 CT)) hG).trans hMoveGW
  have hSrcW : CS*V₁^pS*V₁ ≤ W₁ := by
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right 0 CS)
      (pow_nonneg hV₁ pS)) hV₁).trans
    unfold W₁ W
    linarith [mul_nonneg (orderBound_nonneg M n) hG₀,
      mul_nonneg (mul_nonneg (orderBound_nonneg M n) (le_max_left 0 CT)) hG₀]
  have hOldN : IsBoundedFamily n M (Icc 0 T) γ₀ :=
    finite_family_mono hOld (by dsimp [n₀]; omega) (fun _ _ ↦ le_rfl)
  have hRateBound {f : ℝ → ℝ → ℝ³} {B : ℝ} (hB : 0 ≤ B)
      (hf : IsBoundedFamily n (fun _ ↦ B) (Icc 0 T) (physicalRate T c f)) :
      IsBoundedFamily n (fun _ ↦ c*B) (Icc 0 T) (fun s t ↦ derivWithin (f s) (Icc 0 T) t) := by
    have H := DefectIncrement.scale_jet (unique hT) (jet_of_family hB hf) c
    rw [abs_of_pos hc] at H
    refine family_of_jet (H.congr (fun p _ ↦ ?_))
    change derivWithin (f p.1) (Icc 0 T) p.2 = c • (c⁻¹ • derivWithin (f p.1) (Icc 0 T) p.2)
    have hc₀ : c ≠ 0 := hc.ne'
    rw [smul_smul,mul_inv_cancel₀ hc₀,one_smul]
  have hcG : c ≤ ε*G := CycleWave.scale_le hε hS.logs.2.1
  have hγTime : IsBoundedFamily n (fun _ ↦ ε*W₁) (Icc 0 T) (fun s t ↦ derivWithin (γ₀ s) (Icc 0 T) t) := by
    have H := hRateBound (orderBound_nonneg M n)
      (finite_family_mono hOldRate (by dsimp [n₀]; omega) (fun i hi ↦ le_orderBound M hi))
    have hWγ : c*orderBound M n ≤ ε*W₁ := by
      calc
        _ ≤ (ε*G)*orderBound M n := mul_le_mul_of_nonneg_right hcG (orderBound_nonneg M n)
        _ = ε*(orderBound M n*G) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hOrdGW hε.le
    exact finite_family_mono H le_rfl (fun _ _ ↦ hWγ)
  have hgBudget : orderBound M n*η ≤ A*W₁ := by
    calc
      _ = A*(orderBound M n*max 0 CT) := by unfold η; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hMoveW hA.le
  have hgTimeBudget : c*(orderBound M n*η) ≤ ε*A*W₁ := by
    calc
      _ ≤ (ε*G)*(orderBound M n*η) := mul_le_mul_of_nonneg_right hcG (mul_nonneg (orderBound_nonneg M n) hη)
      _ = ε*A*(orderBound M n*max 0 CT*G) := by unfold η; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hMoveGW (by positivity)
  have hg : IsBoundedFamily n (fun _ ↦ A*W₁) (Icc 0 T) g :=
    finite_family_mono hMove (by dsimp [n₀]; omega) (fun i hi ↦
      (mul_le_mul_of_nonneg_right (le_orderBound M hi) hη).trans hgBudget)
  have hgTime : IsBoundedFamily n (fun _ ↦ ε*A*W₁) (Icc 0 T)
      (fun s t ↦ derivWithin (g s) (Icc 0 T) t) := by
    have H := hRateBound (mul_nonneg (orderBound_nonneg M n) hη)
      (finite_family_mono hMoveRate (by dsimp [n₀]; omega)
        (fun i hi ↦ mul_le_mul_of_nonneg_right (le_orderBound M hi) hη))
    exact finite_family_mono H le_rfl (fun _ _ ↦ hgTimeBudget)
  have hOldClose (s : ℝ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖γ₀ s t - Γ s (c*t)‖ ≤ ϱ/32 ∧ ‖g s t‖ ≤ ϱ/32 := by
    rw [← hϱeq]
    refine ⟨(hNear s t ht).1.trans hClose,?_⟩
    have H := hMove.bound 0 (Nat.zero_le _) (s,t) ⟨mem_univ _,ht⟩
    rw [norm_iteratedFDerivWithin_zero] at H
    have hηV : η ≤ ε^(5/4:ℝ)*V₁ := by
      have hctv : max 0 CT ≤ V₁ := (le_mul_of_one_le_right (le_max_left 0 CT)
        (one_le_pow₀ hG)).trans (le_add_of_nonneg_left hG₀)
      rw [mul_comm (ε^(5/4:ℝ))]
      exact mul_le_mul hctv hA' hA.le hV₁
    exact H.trans ((mul_le_mul_of_nonneg_left hηV (hM 0)).trans hClose)
  have hSmoothNear (j : ℕ) (hj : j ≤ n) (x : ℝ³) (t : ℝ) (ht : t ∈ Icc 0 T)
      (hx : ∃ s, ‖x - Γ s (c*t)‖ ≤ ϱ) :
      ‖iteratedFDerivWithin ℝ j (uncurry F) (univ ×ˢ Icc 0 T) (x,t)‖ ≤ ε*A*W₁ ∧
      ‖iteratedFDerivWithin ℝ j (uncurry H₂) (univ ×ˢ Icc 0 T) (x,t)‖ ≤ ε^2*A*W₁ ∧
      ‖iteratedFDerivWithin ℝ j (uncurry (slabRate T H₂)) (univ ×ˢ Icc 0 T) (x,t)‖ ≤ ε^2*A*W₁ := by
    have H := hSrc j hj x t ht (by simpa only [hϱeq] using hx)
    exact ⟨H.1.trans (mul_le_mul_of_nonneg_left hSrcW (by positivity)),
      H.2.1.trans (mul_le_mul_of_nonneg_left hSrcW (by positivity)),
      H.2.2.trans (mul_le_mul_of_nonneg_left hSrcW (by positivity))⟩
  have hSlabOld : HasSlabBound T n β₀ X.β := TubeStep.slab_mono hβOld (by omega)
  have hOldWave' := wave_order hOldWave (by omega : n ≤ max nT n₁)
  have hOldWaveW : IsOuterWave ε T n A B (ε*A*W₁)
      (CycleWave.source ε T c X.χ X.U) (CycleWave.imagResidual ε T c X.χ X.U) X.a X.b :=
    ⟨hOldWave'.smooth,hOldWave'.initial,hOldWave'.wave,hOldWave'.amplitude,hOldWave'.value,
      hOldWave'.gradient,hOldWave'.rate,hOldWave'.size,
      ⟨CycleWave.slab_mono hOldWave'.size_rate.1 le_rfl (mul_le_mul_of_nonneg_left hGW (by positivity)),
        CycleWave.sobolev_mono hOldWave'.size_rate.2 le_rfl (mul_le_mul_of_nonneg_left hGW (by positivity))⟩⟩
  have hOldFields := CycleWave.cut_fields_smooth hε hT hc hX.field.1.1 hX.field.1.2 hX.field.2
  have hSm : ∀ f ∈ ({X.α,X.β,CycleWave.imagResidual ε T c X.χ X.U} : Set (ℝ³ → ℝ → ℝ)),
      ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Icc 0 T) := by
    intro f hf
    rcases (by simpa only [mem_insert_iff,mem_singleton_iff] using hf :
      f = X.α ∨ f = X.β ∨ f = CycleWave.imagResidual ε T c X.χ X.U) with rfl | rfl | rfl
    · exact hX.outer.1.1
    · exact hX.outer.1.2
    · exact hOldFields.2.1
  have hExt' : IsExteriorField L T c (2/3*ϱ) Γ (γ₀+g) (X.α+X.a) (X.β+X.b) χ' U' := by
    simpa only [hγ,← hα,← hβ,hϱeq] using hExt
  have hCycleSmall : CW*W₁^pW*ε ≤ 1 := by
    apply le_trans _ hQe
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (le_max_right 0 CW) (pow_nonneg hW₁ _)).trans hDQ) hε.le
  have hSlow₁ : IsTubeFamily L (n+3) M m₀ (Icc 0 (c*T)) S.lamᵤ Γ
      (fun s t ↦ (chartGeometry L b S.u S.gᵤ S.lamᵤ s t).2.1.1)
      (fun s t ↦ (chartGeometry L b S.u S.gᵤ S.lamᵤ s t).2.1.2) := by
    rw [show c*T = T₀ from hS.scale.2.2.2.1]
    exact IsTubeFamily.of_le hSlow (by dsimp [n₀]; omega)
  have hExtOld' : IsExteriorWave L T ε (3/4*ϱ) Γ γ₀ X.α X.β
      (CycleWave.realResidual ε T c X.χ X.U) (CycleWave.imagResidual ε T c X.χ X.U) X.a := by
    rw [← hϱeq]
    change IsExteriorWave L S.T S.ε (3/4*S.ϱ)
      (fun s t ↦ (chartGeometry L b S.u S.gᵤ S.lamᵤ s t).1)
      (fun s τ ↦ (chartGeometry L (fun τ ↦ b (S.c*τ)) X.z X.g X.lam s τ).1)
      X.α X.β (fun x τ ↦ (cutResidual S.ε (S.c*S.T) X.χ X.U x (S.c*τ)).re)
      (fun x τ ↦ (cutResidual S.ε (S.c*S.T) X.χ X.U x (S.c*τ)).im) X.a
    exact hExtOld
  obtain ⟨hNext,_,hExtWave⟩ := hCycle (ε := ε) (T := T) (G := W₁) (Γ := Γ) (γ := γ₀) (g := g)
    (α := X.α) (β := X.β) (a := X.a) (b := X.b) (U := U') (χ := χ')
    hε (by linarith [hS.scale.2.1]) hT (hG.trans hGW) (hS.logs.2.1.trans hGW) hCycleSmall
    (hS.logs.2.2.1.trans hGW) (hS.logs.2.2.2.1.trans hGW)
    hA.le hAe (hBe.trans (mul_le_mul_of_nonneg_left hGW (sq_nonneg _)))
    (hBA.trans (mul_le_mul_of_nonneg_left hGW hA.le)) hβ₀
    (hβe.trans (mul_le_mul_of_nonneg_left hGW (sq_nonneg _)))
    (hβB.trans (mul_le_mul_of_nonneg_left hGW (by positivity)))
    (show IsTubeFamily L (n+3) M m₀ (Icc 0 (c*T)) S.lamᵤ Γ _ _ from hSlow₁)
    hPer hOldClose hOldN hg hγTime hgTime hSm
    (fun j ↦ CycleWave.slab_mono (hαSlab j) le_rfl
      ((mul_le_mul_of_nonneg_right hPow hG₀).trans (mul_le_mul_of_nonneg_left hGW hε.le)))
    hSlabOld hOldWaveW hExtOld' hU hχ hZero hExt' hSmoothNear
  let a' := kirchhoff F
  let b' (x : ℝ³) (t : ℝ) := (H₂ x t + √2*ε*slabRate T a' x t)/2
  let Z := installWave Y U' χ' a' b'
  have hDW : CW*W₁^pW ≤ D₁ := mul_le_mul_of_nonneg_right (le_max_right 0 CW) (pow_nonneg hW₁ _)
  have hNextD : IsOuterWave ε T m (D₁*(√ε*A)) (D₁*(ε*√ε*A)) (D₁*(ε*√ε*A)) F H₂ a' b' := by
    have hP₀ := mul_le_mul_of_nonneg_right hDW (show 0 ≤ √ε*A by positivity)
    have hP₁ := mul_le_mul_of_nonneg_right hDW (show 0 ≤ ε*√ε*A by positivity)
    refine ⟨hNext.smooth,hNext.initial,hNext.wave,hNext.amplitude,CycleWave.slab_mono hNext.value le_rfl hP₀,
      fun j ↦ ⟨CycleWave.slab_mono (hNext.gradient j).1 le_rfl hP₀,CycleWave.sobolev_mono (hNext.gradient j).2 le_rfl hP₀⟩,
      ⟨CycleWave.slab_mono hNext.rate.1 le_rfl hP₀,CycleWave.sobolev_mono hNext.rate.2 le_rfl hP₀⟩,
      ⟨CycleWave.slab_mono hNext.size.1 le_rfl hP₁,CycleWave.sobolev_mono hNext.size.2 le_rfl hP₁⟩,
      ⟨CycleWave.slab_mono hNext.size_rate.1 le_rfl hP₁,CycleWave.sobolev_mono hNext.size_rate.2 le_rfl hP₁⟩⟩
  obtain ⟨hB',hB'e,hB'A,hβsum,hβprod,hNewWave⟩ :=
    wave_budget hε hε₁.le hA.le hAe hG hD₁ (hsmall hDQ) hGQ hDGQ hβ₀ hB hβe hBe hNextD
  have hβs := slab_add hT hX.outer.1.2 hOldWave.smooth.2
    (TubeStep.slab_mono hβOld (by dsimp [n₁,n₀]; omega : m ≤ max nT n₁))
    (TubeStep.slab_mono hOldWave.size.1 (by dsimp [n₁,n₀]; omega : m ≤ max nT n₁))
  have hβs' : HasSlabBound T m (β₀+B) Y.β := hβ.symm ▸ hβs
  have hβQ : β₀+B ≤ ε^2*Q := by
    have H : 2*G ≤ Q := (by linarith : 2*G ≤ 16*G).trans h16
    exact hβsum.trans (mul_le_mul_of_nonneg_left H (sq_nonneg _))
  have hm : m ≤ n₁ := by dsimp [n₁,n₀]; omega
  have hCoreB := hCore (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)) hR
    (show 0 ≤ V₁*ε^(J+1)*A by positivity) (hRes m hm)
  have hCoreRate : CC*(V₁*ε^(J+1)*A) ≤ ε^2*Anew*Q := by
    have hPow₀ : ε^(J+1) ≤ ε^2*ε^(1/4:ℝ) := by
      rw [← Real.rpow_natCast ε,← Real.rpow_natCast ε 2,← Real.rpow_add hε]
      apply Real.rpow_le_rpow_of_exponent_ge hε hε₁.le
      have H : (2:ℝ)+1/4 ≤ (J:ℝ)+1 := by
        have H' : (4:ℝ) ≤ J := by exact_mod_cast (show 4 ≤ J by dsimp [J]; omega)
        linarith
      push_cast
      exact H
    calc
      _ = (CC*V₁)*ε^(J+1)*A := by ring
      _ ≤ Q*(ε^2*ε^(1/4:ℝ))*A :=
        mul_le_mul_of_nonneg_right (mul_le_mul hCQ hPow₀ (by positivity) hq₀) hA.le
      _ = _ := by unfold Anew; ring
  have hER : ε*(1+S.R) ≤ 1 := by
    rw [mul_add,mul_one]
    linarith [hRδ.trans hd₁,hS.scale.2.1]
  have hImagB := hImag hT hR hε hER hA.le hV₁ hIn hCut (hRes m hm)
  have hImagRate : ε^4*A*(CI*V₁) ≤ ε^4*A*Q := mul_le_mul_of_nonneg_left hIQ (by positivity)
  have hBase := stage_base_enlarge hε.le hc.le (show 0 ≤ Anew by positivity) (hCTG.trans hVQ) (base_mono hY hm)
  have hPhasem : IsStagePhase L ρ₀ b C₀ S m Y Φ βₐ :=
    ⟨hPhase.1,fun j hj ↦ hPhase.2 j (hj.trans hm)⟩
  have hAnew : Anew ≤ 1 := (mul_le_of_le_one_left hA.le hQuarter).trans (hAe.trans hε₁.le)
  have hAA : ε^2*A ≤ Anew := by
    have H : ε^2 ≤ ε^(1/4:ℝ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hε hε₁.le (by norm_num)
    exact mul_le_mul_of_nonneg_right H hA.le
  have hFinal : IsStage hw L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m Q Anew Z := by
    have hBaseZ : IsStageBase w L r₀ ρ₁ 𝔾 b S m Q Anew Z :=
      ⟨hBase.chart,hBase.start,hBase.near,hBase.rest,hBase.outer,hBase.correction⟩
    refine ⟨hBaseZ,⟨⟨hU,hχ⟩,hZero⟩,?_,?_⟩
    · refine ⟨hExt,?_,D₁*(ε*√ε*A),β₀+B,hB',hB'e,hB'A,add_nonneg hβ₀ hB,hβQ,hβprod,hβs',hNewWave⟩
      change IsExteriorWave L T ε (3/4*S.ϱ) Γ γ Y.α Y.β H₁ H₂ a'
      rw [← hϱeq,hγ,← hα,← hβ] at hExtWave
      exact hExtWave
    · exact ⟨Φ,βₐ,hPhasem,hIn,hCut,TubeComparison.field_mono hCoreB le_rfl hCoreRate,
        A,hA.le,hAe.trans hε₁.le,hAA,hImagB.mono le_rfl hImagRate⟩
  refine ⟨Z,hFinal,hα,hβ,finite_family_mono hDiff hm
      (fun _ _ ↦ mul_le_mul_of_nonneg_right hCT hA.le),?_⟩
  obtain ⟨P,Q',he,hP,hQ⟩ := hΘ
  have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hCTG.trans hVQ) hε.le) hA.le
  exact ⟨P,Q',he,TubeComparison.field_mono hP hm H,
    TubeComparison.field_mono hQ hm (mul_le_mul_of_nonneg_left H hε.le)⟩

end GPFilament
