/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CycleFamilyFinish
public import GPFilament.Approximation.CycleFamilyMotion
import GPFilament.Approximation.Cycle

/-! # One approximation cycle for a family of initial curves -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament

open CycleFamily TubeStep CurveStep CycleWave PhaseKernel
open GPFilament.Cycle ModulationTime MotionTaylor ProfileUpdate SymbolCalculus InnerField
open FarSource (Field)

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 10000000 in
/-- A11 (Lemma 6.4 with the variations): one step of the iteration for a family of initial curves. The constants do not depend on the family. -/
theorem improve_stage_family {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀) {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T₀ R 𝔞 δ 𝔠 b) (hc₀ : ∀ r ≥ 1, |coreConstant w r| ≤ c₀) :
    ∃ r₁ > 0, ∀ r₀ ∈ Ioc 0 r₁, ∀ N : ℕ → ℝ, ∃ ρₘ > 0, ∀ ρ₀ ∈ Ioc 0 ρₘ, ∃ C₁ : ℕ → ℝ, ∀ C₀ : ℕ → ℝ, (∀ n, C₁ n ≤ C₀ n) → ∃ d > 0, ∀ ϱ ∈ Ioc 0 d, ∀ m : ℕ, ∃ (m' n : ℕ) (C : ℝ),
      ∀ {V : Set P} {S : SettingFamily P} {G A : ℝ} {X : StageFamily P}, IsOpen V → Convex ℝ V → V.Nonempty →
      S.ϱ = ϱ → S.δ ≤ d → IsSettingFamily V L T₀ r₀ ρ₁ N b m' G S → C * G ^ n * S.ε ^ (1 / 4 : ℝ) ≤ 1 → 0 < A → A ≤ S.ε ^ (5 / 4 : ℝ) → IsStageFamily hw V L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m' G A X →
      ∃ X' : StageFamily P, IsStageFamily hw V L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m (C * G ^ n) (S.ε ^ (1 / 4 : ℝ) * A) X' ∧ X'.α = X.α + X.a ∧ X'.β = X.β + X.b ∧
        IsBoundedFamily m (fun _ ↦ C * A) (Icc 0 S.T ×ˢ V) (X'.z - X.z) ∧
        IsSplitSymbol w m (C * G ^ n * S.ε * A) S.ε (univ ×ˢ (Icc 0 S.T ×ˢ V)) S.R (fun v y ↦ X'.Θ v y - X.Θ v y) := by
  classical
  have hL : 0 < L := Fact.out
  obtain ⟨rT,hrT,hTubeStep⟩ := tube_step_family (P := P) hw hT₀ h𝔾 hb hc₀
  obtain ⟨rG,hrG,m₀,hm₀,hMotion⟩ := stage_family_motion (P := P) (w := w) hT₀ h𝔾 hb hc₀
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
  obtain ⟨dF,hdF,hField⟩ := stage_family_global_field (P := P) hw hL hm₀ M
  obtain ⟨dS,hdS,hSource⟩ := family_next_source_bounds (P := P) hw hL hm₀ M
  obtain ⟨dW,hdW,hCycle⟩ := cycle_family_wave (P := P) hL hm₀ M
  let d := min (min (1/2) ρ₀) (min dW (min dT (min dF dS)))
  refine ⟨d,lt_min (lt_min (by norm_num) hρ₀.1) (lt_min hdW (lt_min hdT (lt_min hdF hdS))),?_⟩
  intro ϱ hϱ m
  have hd₁ : d ≤ 1/2 := (min_le_left _ _).trans (min_le_left _ _)
  have hdρ : d ≤ ρ₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hdW' : d ≤ dW := (min_le_right _ _).trans (min_le_left _ _)
  have hdT' : d ≤ dT := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hdF' : d ≤ dF := (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hdS' : d ≤ dS := (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  obtain ⟨n,NW,pW,CW,hmn,_,hN,_CW₀,hCycle⟩ := hCycle ϱ ⟨hϱ.1,hϱ.2.trans hdW'⟩ m m
  let J := n+4
  obtain ⟨k,pS,CS,hSource⟩ := hSource n J le_rfl
  obtain ⟨CC,hCC,hCore⟩ := CycleFamily.cut_core_error (P := P) (w := w) m J
  obtain ⟨CI,hCI,hImag⟩ := CycleFamily.imag_cut_error (P := P) hw m J (by dsimp [J]; omega)
  let n₀ := max 7 (max (n+m+4) (max (k+3) m))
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
  intro V₀ S G A X ho hv hnon hϱeq hδ hSF hSmall hA hA' hX
  obtain ⟨p₀,hp₀⟩ := hnon
  have hnon : V₀.Nonempty := ⟨p₀,hp₀⟩
  have hS := hSF.member p₀ hp₀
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
  have hε : 0 < ε := hS.scale.1
  have hε₀ : 0 ≤ ε := hε.le
  have hT : 0 < T := hS.scale.2.2.1
  have hρt : 0 < S.ϱ := hS.scale.2.2.2.2.1
  have hε₃ : ε ≤ 1/3 := hS.scale.2.1
  have hScaleEq : FarResidual.scale ε = c := rfl
  obtain ⟨hc',_,_,hε₁',_,_,_,_,_,hPow'⟩ := curve_scales hS
  have hc : 0 < c := hc'
  have hc₀' : 0 ≤ c := hc.le
  have hε₁ : ε < 1 := hε₁'
  have hPow : ε^(5/4:ℝ) ≤ ε := hPow'
  have hA₀ : 0 ≤ A := hA.le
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
  have hR : 20 ≤ S.R := hs.scales.2.2.2.1
  have hRδ' : ε*S.R ≤ d := hRδ
  have hεV : ε*V₁ ≤ 1 := by rw [mul_comm]; exact (mul_le_mul_of_nonneg_right hVQ hε.le).trans hQe
  have hsV : IsStageScale V₁ ε S.R (Icc 0 T) := stageScale_of_larger hs hGV hεV
  let K := Icc 0 T ×ˢ V₀
  have hK : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc hT).prod ho.uniqueDiffOn
  have hsU : IsStageScale V₁ ε S.R K :=
    ⟨(convex_Icc 0 T).prod hv,hK,hsV.scales⟩
  have hϱε : ε ≤ S.ϱ := by
    apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hG)
    have H : 1 ≤ G*S.ϱ := hS.logs.2.2.2.2.2.1
    have H' : ε*G ≤ 1 := hS.logs.2.2.2.2.2.2
    exact H'.trans (by simpa only [mul_comm] using H)
  have hClose : M 0*(ε^(5/4:ℝ)*V₁) ≤ S.ϱ/32 := by
    have hE : ε^(5/4:ℝ) = ε*ε^(1/4:ℝ) := by rw [show (5/4:ℝ) = 1+1/4 by norm_num,Real.rpow_add hε,Real.rpow_one]
    rw [hE]
    have H := mul_le_mul_of_nonneg_right (hsmall hMQ) hε.le
    nlinarith only [H,hϱε]
  obtain ⟨Y,Φ,βₐ,hY,hα,hβ,hDiff,hDiffr,hΘ,hPhase,hBg,hErr⟩ :=
    hTubeStep ho hv hnon (hδ.trans hdT') (family_setting_mono hSF (le_max_left _ _))
      (hsmall (hCTG.trans hVQ)) hA hA' (family_stage_mono hX (le_max_left _ _))
  have hY₁ := family_base_enlarge hε.le hc.le (show 0 ≤ Anew by positivity) hCTG hY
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
  have hΔr : IsBoundedFamily n₁ (fun _ ↦ c*η) K
      (fun s t ↦ derivWithin (fun τ ↦ (Y.z-X.z) s (τ,t.2)) (Icc 0 T) t.1) :=
    finite_family_mono hDiffr le_rfl (fun _ _ ↦ by
      change CT*c*A ≤ c*(max 0 CT*A)
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right 0 CT) hc.le) hA.le).trans_eq (by ring))
  have hPhase₀ : IsFamilyPhase V₀ L ρ₀ b (fun _ ↦ C₀ 0) S 0 Y Φ βₐ :=
    ⟨hPhase.1,fun j hj ↦ by
      have hj₀ : j = 0 := by omega
      subst j
      exact hPhase.2 0 (Nat.zero_le _)⟩
  obtain ⟨hSlow,hNew,hRate,hPer,hOld,hOldRate,hMove,hMoveRate,hNear⟩ :=
    hMotion (n := n₀) (G := G) (H := V₁) (η := η) (X := X) (Y := Y) (C := C₀ 0)
      ho hv hnon (hr₀.2.trans (min_le_right _ _)) ⟨hρ₀.1,hρ₀.2.trans (min_le_right _ _)⟩
      (le_max_left 7 _) hGV hεV hη hη₁ (family_setting_mono hSF (le_max_right _ _))
      (family_base_mono hX.toIsFamilyBase (le_max_right _ _)) hY₁ hPhase₀ hΔ hΔr
  let Γ (s : ℝ) (t : ℝ × P) := (chartGeometry L (fun v : ℝ × P ↦ b v.1) S.u S.gᵤ S.lamᵤ s t).1
  let γ₀ (s : ℝ) (t : ℝ × P) := (familyGeometry L b S X s t).1
  let γ (s : ℝ) (t : ℝ × P) := (familyGeometry L b S Y s t).1
  let e₁ (s : ℝ) (t : ℝ × P) := (familyGeometry L b S Y s t).2.1
  let e₂ (s : ℝ) (t : ℝ × P) := (familyGeometry L b S Y s t).2.2
  let g := γ-γ₀
  have hγ : γ₀+g = γ := by dsimp [g]; abel
  have hNewC (s : ℝ) (t : ℝ × P) (ht : t ∈ K) := (hNear s t ht).2.trans hClose
  obtain ⟨U',χ',hU,hχ,hZero,hIn,hCut,hExt⟩ :=
    hField (S := S) (Y := Y) (Γ := Γ) (G := CT*G^pT) (k := n₁) ho hv hT hc hε hρt hR (hRδ.trans hdF') (hRδ.trans hdρ)
      (IsTubeFamily.of_le hNew (by dsimp [n₀]; omega)) hNewC hPhase₀
      (fun v hv y hy ↦ (hY.base v.2.2 hv.2.2).correction.2.2.1 (v.1,v.2.1) y hy)
      (fun s t ht y ↦ (hY.base t.2 ht.2).correction.2.1 s t.1 y)
      hY.outer.1.1 hY.outer.1.2 hBg
  have hVel : ∀ F ∈ ({γ,e₁,e₂} : Set (ℝ → ℝ × P → ℝ³)), IsBoundedFamily k M K
       (fun s v ↦ c⁻¹ • fderivWithin ℝ (F s) K v (1,0)) :=
    fun F hF ↦ finite_family_mono (hRate F hF) (by dsimp [n₀]; omega) (fun _ _ ↦ le_rfl)
  have hRes (j : ℕ) (hj : j ≤ n₁) :
      IsFieldSymbol w j (V₁*ε^(J+1)*A) (J-2) (J-1) (uSet K) S.R (residual hw L b S Y Φ βₐ U') :=
    TubeComparison.field_mono (hErr U' hU hIn) hj
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCTG (by positivity)) hA.le)
  have hε₂ : ε ≤ 1/2 := by linarith
  obtain ⟨_,_,hHs,hFs⟩ := family_cut_fields_smooth hε hT hc ho.uniqueDiffOn hU hχ hZero
  have hBg' := small_background_mono (by dsimp [n₁,n₀]; omega : k ≤ n₁) hCTG hε.le hBg
  have hSrc := hSource (S := S) (Y := Y) (Γ := Γ) (G := V₁) (A := A) (B := V₁) (U := U') (χ := χ')
    ho hT hc hε₂ hρt hA.le hV₁ (hRδ.trans hdS') (hS.logs.2.1.trans hGV) hsU
    (IsTubeFamily.of_le hNew (by dsimp [n₀]; omega)) hVel hNewC hBg' hIn hCut
    (hRes k (by dsimp [n₁,n₀]; omega)) hHs hFs m NW (by omega)
  let H₁ := fun p ↦ CycleWave.realResidual ε T c (χ' p) (U' p)
  let H₂ := fun p ↦ CycleWave.imagResidual ε T c (χ' p) (U' p)
  let F := fun p ↦ CycleWave.source ε T c (χ' p) (U' p)
  rcases hX.wave with ⟨B,β₀,hB,hBe,hBA,hβ₀,hβe,hβB,hβOld,hOldSm,hOldWave⟩
  have hnX : n+m+1 ≤ max nT n₁ := by dsimp [n₁,n₀]; omega
  have hαSlab := family_slab_spatial_bound (n := n) (q := m) ho hT
    (show 0 ≤ ε^(5/4:ℝ)*G by positivity) hX.outer.1.1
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
  have hn₀ : n ≤ n₀ := by dsimp [n₀]; omega
  have hOldN : IsBoundedFamily n M K γ₀ := finite_family_mono hOld hn₀ (fun _ _ ↦ le_rfl)
  have raw_rate {f : ℝ → ℝ × P → ℝ³} {B : ℝ} (hB : 0 ≤ B)
      (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ K))
      (hr : IsBoundedFamily n (fun _ ↦ B) K (familyDirectionalRate K c (1,0) f)) :
      IsBoundedFamily n (fun _ ↦ c*B) K (fun s t ↦ derivWithin (fun τ ↦ f s (τ,t.2)) (Icc 0 T) t.1) := by
    have H := DefectIncrement.scale_jet (uniqueDiffOn_univ.prod hK) (jet_of_family hB hr) c
    rw [abs_of_pos hc] at H
    have HS : JetBound n (univ ×ˢ K) (uncurry fun s t ↦ c • familyDirectionalRate K c (1,0) f s t) (c*B) := H
    refine family_of_jet (f := fun s t ↦ derivWithin (fun τ ↦ f s (τ,t.2)) (Icc 0 T) t.1)
      (HS.congr (fun z hz ↦ ?_))
    change derivWithin (fun τ ↦ f z.1 (τ,z.2.2)) (Icc 0 T) z.2.1 = c • familyDirectionalRate K c (1,0) f z.1 z.2
    rw [CurveStep.family_time_deriv_eq hT ho.uniqueDiffOn hf z.1 hz.2.1 hz.2.2]
    change _ = c • (c⁻¹ • fderivWithin ℝ (f z.1) K z.2 (1,0))
    rw [smul_smul,mul_inv_cancel₀ hc.ne',one_smul]
  have hcG : c ≤ ε*G := CycleWave.scale_le hε hS.logs.2.1
  have hγTime : IsBoundedFamily n (fun _ ↦ ε*W₁) K
      (fun s t ↦ derivWithin (fun τ ↦ γ₀ s (τ,t.2)) (Icc 0 T) t.1) := by
    have H := raw_rate (orderBound_nonneg M n) hOld.smooth
      (finite_family_mono hOldRate hn₀ (fun i hi ↦ le_orderBound M hi))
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
  have hg : IsBoundedFamily n (fun _ ↦ A*W₁) K g :=
    finite_family_mono hMove hn₀ (fun i hi ↦ (mul_le_mul_of_nonneg_right (le_orderBound M hi) hη).trans hgBudget)
  have hgTime : IsBoundedFamily n (fun _ ↦ ε*A*W₁) K
      (fun s t ↦ derivWithin (fun τ ↦ g s (τ,t.2)) (Icc 0 T) t.1) := by
    have H := raw_rate (mul_nonneg (orderBound_nonneg M n) hη) hMove.smooth
      (finite_family_mono hMoveRate hn₀ (fun i hi ↦ mul_le_mul_of_nonneg_right (le_orderBound M hi) hη))
    exact finite_family_mono H le_rfl (fun _ _ ↦ hgTimeBudget)
  have hOldClose (p : P) (hp : p ∈ V₀) :
      CloseCurves ϱ c T (fun s t ↦ Γ s (t,p)) (fun s t ↦ γ₀ s (t,p)) (fun s t ↦ g s (t,p)) := by
    intro s t ht
    rw [← hϱeq]
    refine ⟨(hNear s (t,p) ⟨ht,hp⟩).1.trans hClose,?_⟩
    have H := hMove.bound 0 (Nat.zero_le _) (s,t,p) ⟨mem_univ _,ht,hp⟩
    rw [norm_iteratedFDerivWithin_zero] at H
    have hηV : η ≤ ε^(5/4:ℝ)*V₁ := by
      have hctv : max 0 CT ≤ V₁ := (le_mul_of_one_le_right (le_max_left 0 CT)
        (one_le_pow₀ hG)).trans (le_add_of_nonneg_left hG₀)
      rw [mul_comm (ε^(5/4:ℝ))]
      exact mul_le_mul hctv hA' hA.le hV₁
    exact H.trans ((mul_le_mul_of_nonneg_left hηV (hM 0)).trans hClose)
  have hOldSm' (f : P → Field) (hf : f ∈ ({X.α,X.β,X.a,X.b,fun p ↦ imagResidual ε T c (X.χ p) (X.U p)} : Set (P → Field))) :
      IsSmoothSlabFamily V₀ T f := by
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hX.outer.1.1
    · exact hX.outer.1.2
    · exact hOldSm X.a (by simp)
    · exact hOldSm X.b (by simp)
    · exact hOldSm (fun p x τ ↦ (cutResidual S.ε (S.c*S.T) (X.χ p) (X.U p) x (S.c*τ)).im) (by simp)
  have hExt' (p : P) (hp : p ∈ V₀) : IsExteriorField L T c (2/3*ϱ) (fun s t ↦ Γ s (t,p))
      (fun s t ↦ (γ₀+g) s (t,p)) ((X.α+X.a) p) ((X.β+X.b) p) (χ' p) (U' p) := by
    simpa only [hγ,← hα,← hβ,hϱeq] using hExt p hp
  have hCycleSmall : CW*W₁^pW*ε ≤ 1 := by
    apply le_trans _ hQe
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (le_max_right 0 CW) (pow_nonneg hW₁ _)).trans hDQ) hε.le
  have hSlow₁ : IsTubeFamily L (n+4) M m₀ (Icc 0 (c*T) ×ˢ V₀) S.lamᵤ Γ
      (fun s t ↦ (chartGeometry L (fun v : ℝ × P ↦ b v.1) S.u S.gᵤ S.lamᵤ s t).2.1.1)
      (fun s t ↦ (chartGeometry L (fun v : ℝ × P ↦ b v.1) S.u S.gᵤ S.lamᵤ s t).2.1.2) := by
    rw [show c*T = T₀ from hS.scale.2.2.2.1]
    exact IsTubeFamily.of_le hSlow (by dsimp [n₀]; omega)
  have hExtOld (p : P) (hp : p ∈ V₀) : IsExteriorWave L T ε (3/4*ϱ) (fun s t ↦ Γ s (t,p))
      (fun s t ↦ γ₀ s (t,p)) (X.α p) (X.β p) (realResidual ε T c (X.χ p) (X.U p))
        (imagResidual ε T c (X.χ p) (X.U p)) (X.a p) := by
    rw [← hϱeq]
    exact (hX.member p hp).wave.2.1
  obtain ⟨hFs,hHs,ha',hb',hNext,hExtWave⟩ :=
    hCycle (V := V₀) (ε := ε) (T := T) (G := W₁) (Γ := Γ) (γ := γ₀) (g := g)
    (α := X.α) (β := X.β) (a := X.a) (b := X.b) (U := U') (χ := χ')
    ho hv hε hε₂ hT (hG.trans hGW) (hS.logs.2.1.trans hGW) hCycleSmall
    (hS.logs.2.2.1.trans hGW) (hS.logs.2.2.2.1.trans hGW)
    hA.le hAe (hBe.trans (mul_le_mul_of_nonneg_left hGW (sq_nonneg _)))
    (hBA.trans (mul_le_mul_of_nonneg_left hGW hA.le))
    (hβe.trans (mul_le_mul_of_nonneg_left hGW (sq_nonneg _)))
    (hβB.trans (mul_le_mul_of_nonneg_left hGW (by positivity)))
    hSlow₁ hPer hOldClose hOldN hg hγTime hgTime hOldSm'
    (fun j hj p hp v hv i ↦ CycleWave.slab_mono (hαSlab j hj p hp v hv i) le_rfl
      ((mul_le_mul_of_nonneg_right hPow hG₀).trans (mul_le_mul_of_nonneg_left hGW hε.le)))
    (fun j hj p hp v hv ↦ TubeStep.slab_mono (hβOld j (hj.trans (by omega)) p hp v hv) (by omega))
    (fun j hj p hp v hv ↦ wave_bound_mono (hOldWave j (hj.trans (by omega)) p hp v hv)
      (by omega) le_rfl le_rfl (mul_le_mul_of_nonneg_left hGW (by positivity)))
    hExtOld hU hχ hZero hExt' (fun j hj p hp v hv k hk x t ht hx ↦ by
      have H := hSrc j hj p hp v hv k hk x t ht (by simpa only [hϱeq,hScaleEq] using hx)
      exact ⟨H.1.trans (mul_le_mul_of_nonneg_left hSrcW (by positivity)),
        H.2.1.trans (mul_le_mul_of_nonneg_left hSrcW (by positivity)),
        H.2.2.trans (mul_le_mul_of_nonneg_left hSrcW (by positivity))⟩)
  let a' : P → Field := fun p ↦ kirchhoff (F p)
  let b' : P → Field := fun p x t ↦ (H₂ p x t + √2*ε*slabRate T (a' p) x t)/2
  let Z := installFamilyWave Y U' χ' a' b'
  have hDW : CW*W₁^pW ≤ D₁ := mul_le_mul_of_nonneg_right (le_max_right 0 CW) (pow_nonneg hW₁ _)
  have hNextD : IsOuterWaveFamily V₀ m ε T m (D₁*(√ε*A)) (D₁*(ε*√ε*A)) (D₁*(ε*√ε*A)) F H₂ a' b' :=
    fun j hj p hp v hv ↦ wave_bound_mono (hNext j hj p hp v hv) le_rfl
      (mul_le_mul_of_nonneg_right hDW (by positivity)) (mul_le_mul_of_nonneg_right hDW (by positivity))
      (mul_le_mul_of_nonneg_right hDW (by positivity))
  let Bnew := D₁*(ε*√ε*A)
  have waveBudget (j : ℕ) (hj : j ≤ m) (p : P) (hp : p ∈ V₀) (v : Fin j → P) (hv : ∀ i, ‖v i‖ ≤ 1) :=
    wave_budget hε hε₁.le hA.le hAe hG hD₁ (hsmall hDQ) hGQ hDGQ hβ₀ hB hβe hBe (hNextD j hj p hp v hv)
  obtain ⟨hB',hB'e,hB'A,hβsum,hβprod,_⟩ :=
    waveBudget 0 (Nat.zero_le _) p₀ hp₀ Fin.elim0 (fun i ↦ i.elim0)
  have hNewWave : IsOuterWaveFamily V₀ m ε T m Anew Bnew (ε*Anew*Q) F H₂ a' b' :=
    fun j hj p hp v hv ↦ (waveBudget j hj p hp v hv).2.2.2.2.2
  have hβs' : OnJets V₀ m Y.β (HasSlabBound T m (β₀+B)) := by
    intro j hj p hp v hv
    have hj' : j ≤ max nT n₁ := by omega
    rw [hβ]
    have he := paramJet_add_on (j := j) (v := v) ho hX.outer.1.2 (hOldSm X.b (by simp)) hp
    have H : HasSlabBound T m (β₀+B) (paramJet V₀ X.β j v p + paramJet V₀ X.b j v p) :=
      slab_add hT ((hX.outer.1.2.paramJet ho.uniqueDiffOn hT j v).slice hp)
        ((hOldSm X.b (by simp)).paramJet ho.uniqueDiffOn hT j v |>.slice hp)
        (TubeStep.slab_mono (hβOld j hj' p hp v hv) (by omega))
        (TubeStep.slab_mono (hOldWave j hj' p hp v hv).size.1 (by omega))
    exact ⟨H.1,fun k hk x t ht ↦ by
      rw [he.iteratedFDerivWithin k (show (x,t) ∈ (univ : Set ℝ³) ×ˢ Icc 0 T from ⟨mem_univ _,ht⟩)]
      exact H.2 k hk x t ht⟩
  have hβQ : β₀+B ≤ ε^2*Q := by
    have H : 2*G ≤ Q := (by linarith : 2*G ≤ 16*G).trans h16
    exact hβsum.trans (mul_le_mul_of_nonneg_left H (sq_nonneg _))
  have hm : m ≤ n₁ := by dsimp [n₁,n₀]; omega
  have hCoreB := hCore (uniqueDiffOn_univ.prod hK) hR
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
    linarith [hRδ'.trans hd₁,hε₃]
  have hImagB := hImag hK hR hε hER hA.le hV₁ hIn hCut (hRes m hm)
  have hImagRate : ε^4*A*(CI*V₁) ≤ ε^4*A*Q := mul_le_mul_of_nonneg_left hIQ (by positivity)
  have hBase := family_base_enlarge hε.le hc.le (show 0 ≤ Anew by positivity) (hCTG.trans hVQ) (family_base_mono hY hm)
  have hPhasem : IsFamilyPhase V₀ L ρ₀ b C₀ S m Y Φ βₐ :=
    ⟨hPhase.1,fun j hj ↦ hPhase.2 j (hj.trans hm)⟩
  have hAA : ε^2*A ≤ Anew := by
    have H : ε^2 ≤ ε^(1/4:ℝ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hε hε₁.le (by norm_num)
    exact mul_le_mul_of_nonneg_right H hA.le
  have hSm (f : P → Field) (hf : f ∈ ({F,H₂,a',b'} : Set (P → Field))) : IsSmoothSlabFamily V₀ T f := by
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl | rfl
    exacts [hFs,hHs,ha',hb']
  have hFinal : IsStageFamily hw V₀ L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m Q Anew Z :=
    install_family_wave ho hT hBase hPhasem hU hχ hZero hIn hCut
      (TubeComparison.field_mono hCoreB le_rfl hCoreRate) hA.le (hAe.trans hε₁.le) hAA
      (hImagB.mono le_rfl hImagRate) hExt
      (fun p hp ↦ by simpa only [← hϱeq,hγ,← hα,← hβ,hScaleEq] using hExtWave p hp) hSm
      Bnew (β₀+B) hB' hB'e hB'A (add_nonneg hβ₀ hB) hβQ hβprod hβs' hNewWave
  refine ⟨Z,hFinal,hα,hβ,finite_family_mono hDiff hm
      (fun _ _ ↦ mul_le_mul_of_nonneg_right hCT hA.le),?_⟩
  obtain ⟨F₀,H₀,he,hF₀,hH₀⟩ := hΘ
  have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hCTG.trans hVQ) hε.le) hA.le
  exact ⟨F₀,H₀,he,TubeComparison.field_mono hF₀ hm H,
    TubeComparison.field_mono hH₀ hm (mul_le_mul_of_nonneg_left H hε.le)⟩

end GPFilament

end
