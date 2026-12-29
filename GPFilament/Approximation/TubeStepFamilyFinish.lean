/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageFamily
public import GPFilament.Approximation.TubeStepStage
public import GPFilament.Approximation.TubeStepFamilyResidual

/-! # Inserting an inner batch into the family stage data -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.TubeStep

open SymbolCalculus PhaseKernel ProfileUpdate TubeComparison WaveResidual InnerField

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
local notation "Q" => ℝ × (ℝ × P)

def familyBatchCorrection (V : Set P) (S : SettingFamily P) (ψ : Family (ℝ × P)) :
    Family (ℝ × P) := by
  classical
  exact fun v y ↦ if v.2 ∈ Icc 0 S.T ×ˢ V then cutProfile S.R ψ v y else 0

def insertFamilyBatch (V : Set P) (S : SettingFamily P) (Y : StageFamily P)
    (ψ : Family (ℝ × P)) : StageFamily P :=
  {Y with Θ := Y.Θ + familyBatchCorrection V S ψ}

theorem familyField_slice {V : Set P} {w : ℝ → ℝ} {T R B a b : ℝ} {m : ℕ}
    {f : Family (ℝ × P)} (hT : 0 < T) (hV : UniqueDiffOn ℝ V) {p : P} (hp : p ∈ V)
    (hf : IsFieldSymbol w m B a b (uSet (Icc 0 T ×ˢ V)) R f) :
    IsFieldSymbol w m B a b (uSet (Icc 0 T)) R (fun v y ↦ f (v.1,v.2,p) y) := by
  let B₀ : (ℝ × ℝ) →ᴬ[ℝ] Q := {
    toFun := fun v ↦ (v.1,v.2,p)
    linear := ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : (ℝ × ℝ) →L[ℝ] P))).toLinearMap
    map_vadd' := fun x y ↦ by simp [Prod.add_def]
    cont := continuous_fst.prodMk (continuous_snd.prodMk continuous_const) }
  have hB : ‖B₀.contLinear‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    change ‖(x.1,x.2,(0 : P))‖ ≤ 1 * ‖x‖
    simp [Prod.norm_def]
  have hm : MapsTo B₀ (uSet (Icc 0 T)) (uSet (Icc 0 T ×ˢ V)) :=
    fun _ hx ↦ ⟨hx.1,hx.2,hp⟩
  exact pull_field B₀ hB hm
    (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT))
    (uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc hT).prod hV)) hf

set_option maxHeartbeats 2600000 in
theorem finish_family_stage {w : ℝ → ℝ} (hw : IsVortexProfile w) {L r₀ ρ₀ ρ₁ m₀ : ℝ} [Fact (0 < L)]
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)}
    {b : ℝ → Background} {C₀ : ℕ → ℝ} {V : Set P} {S : SettingFamily P} {m J n : ℕ}
    {A H H₂ H₅ U R₀ : ℝ} {Y : StageFamily P} {Φ : ℝ → ℝ × P → ℝ² → ℝ}
    {β : ℝ → ℝ × P → ℝ} {M : ℕ → ℝ} {lam : ℝ × P → ℝ} {γ e₁ e₂ : ℝ → ℝ × P → ℝ³}
    {κ Ξ ψ : Family (ℝ × P)} {op : TubeCoefficients (ℝ × P)}
    (hV : UniqueDiffOn ℝ V)
    (hm₀ : 0 < m₀) (hT : 0 < S.T) (hc : 0 < S.c) (hε : 0 < S.ε) (hR : 5 ≤ S.R)
    (hR₀ : S.ε*S.R ≤ m₀^2/(4*(m₀^2+|M 2|))) (hA : 0 ≤ A) (hA' : A ≤ 1) (hAε : A ≤ S.ε)
    (hH₅ : 0 ≤ H₅) (hH : H+H₅ ≤ U) (hH₂ : H₂+H₅ ≤ U) (hRate : R₀ ≤ U)
    (hY : IsFamilyBase w V L r₀ ρ₁ 𝔾 b S m H (S.ε^(1/4:ℝ)*A) Y)
    (hPhase : IsFamilyPhase V L ρ₀ b C₀ S m Y Φ β)
    (hTube : IsTubeFamily L (n+3) M m₀ (Icc 0 S.T ×ˢ V) lam γ e₁ e₂)
    (hOp : IsCurveOperator S.ε S.c S.R S.T V γ e₁ e₂ op)
    (hBg : IsSmallBackground w m H₂ S.ε (Icc 0 S.T ×ˢ V) S.R κ Ξ)
    (heκ : ∀ v ∈ uSet (Icc 0 S.T ×ˢ V), ∀ y, stageExponent w L b (S.member v.2.2)
      (Y.member v.2.2) (fun s t ↦ Φ s (t,v.2.2)) (fun s t ↦ β s (t,v.2.2)) (v.1,v.2.1) y = κ v y)
    (heΞ : ∀ v ∈ uSet (Icc 0 S.T ×ˢ V), ∀ y,
      stageCorrection hw L b (S.member v.2.2) (Y.member v.2.2) (v.1,v.2.1) y = Ξ v y)
    (hPoint : ∀ v ∈ uSet (Icc 0 S.T ×ˢ V), ∀ y, WaveResidual.pulled S.ε γ e₁ e₂ (fun x _ ↦ x) v y =
      stagePoint L b (S.member v.2.2) (Y.member v.2.2) (v.1,v.2.1) y)
    (hψ₀ : ∀ v, ψ v 0 = 0)
    (hψP : ∀ s, ∀ q ∈ Icc 0 S.T ×ˢ V, ∀ y, ψ (s+L,q) y = ψ (s,q) y)
    (hSplit : IsSplitSymbol w m (R₀*S.ε*A) S.ε (uSet (Icc 0 S.T ×ˢ V)) S.R (cutProfile S.R ψ))
    (hSum : IsFieldSymbol w m (H₅*S.ε*A) 0 (-1) (uSet (Icc 0 S.T ×ˢ V)) S.R (cutProfile S.R ψ))
    (hErr : IsFieldSymbol w m (U*S.ε^(J+1)*A) (J-2) (J-1) (uSet (Icc 0 S.T ×ˢ V)) S.R
      (stageResidual w op (Icc 0 S.T ×ˢ V) κ (Ξ+cutProfile S.R ψ))) :
    let Z := insertFamilyBatch V S Y ψ
    IsFamilyBase w V L r₀ ρ₁ 𝔾 b S m U (S.ε^(1/4:ℝ)*A) Z ∧
    IsSplitSymbol w m (U*S.ε*A) S.ε (uSet (Icc 0 S.T ×ˢ V)) S.R (fun v y ↦ Z.Θ v y-Y.Θ v y) ∧
    IsFamilyPhase V L ρ₀ b C₀ S m Z Φ β ∧
    IsSmallBackground w m U S.ε (Icc 0 S.T ×ˢ V) S.R
      (fun v y ↦ stageExponent w L b (S.member v.2.2) (Z.member v.2.2)
        (fun s t ↦ Φ s (t,v.2.2)) (fun s t ↦ β s (t,v.2.2)) (v.1,v.2.1) y)
      (fun v y ↦ stageCorrection hw L b (S.member v.2.2) (Z.member v.2.2) (v.1,v.2.1) y) ∧
    ∀ W : P → ℝ³ → ℝ → ℂ, ContDiffOn ℝ ∞ (fun z : P × ℝ³ × ℝ ↦ W z.1 z.2.1 z.2.2)
        (V ×ˢ univ ×ˢ Icc 0 (S.c*S.T)) →
      (∀ p ∈ V, IsStageField hw L b (S.member p) (Z.member p)
        (fun s t ↦ Φ s (t,p)) (fun s t ↦ β s (t,p)) (W p)) →
      IsFieldSymbol w m (U*S.ε^(J+1)*A) (J-2) (J-1) (uSet (Icc 0 S.T ×ˢ V)) S.R
        (fun v y ↦ fieldResidual hw L b (S.member v.2.2) (Z.member v.2.2)
          (fun s t ↦ Φ s (t,v.2.2)) (fun s t ↦ β s (t,v.2.2)) (W v.2.2) (v.1,v.2.1) y) := by
  classical
  intro Z
  let Δ := cutProfile S.R ψ
  let K := Icc 0 S.T ×ˢ V
  have hK : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc hT).prod hV
  have hδ (v : Q) (hv : v ∈ uSet K) (y : ℝ²) : familyBatchCorrection V S ψ v y = Δ v y := by
    unfold familyBatchCorrection
    exact ite_eq_left hv.2
  have hSplitZ : IsSplitSymbol w m (U*S.ε*A) S.ε (uSet K) S.R (fun v y ↦ Z.Θ v y-Y.Θ v y) := by
    obtain ⟨F,H,he,hF,hH⟩ := hSplit
    have Hrate := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hRate hε.le) hA
    refine ⟨F,H,?_,field_mono hF le_rfl Hrate,
      field_mono hH le_rfl (mul_le_mul_of_nonneg_left Hrate hε.le)⟩
    intro v hv y
    change Y.Θ v y+familyBatchCorrection V S ψ v y-Y.Θ v y = _
    rw [add_sub_cancel_left,hδ v hv]
    exact he _ hv y
  have hδF : IsFieldSymbol w m (S.ε^2*H₅) 0 0 (uSet K) S.R (familyBatchCorrection V S ψ) := by
    have hh : H₅*S.ε*A ≤ S.ε^2*H₅ := calc
      _ ≤ H₅*S.ε*S.ε := mul_le_mul_of_nonneg_left hAε (by positivity)
      _ = _ := by ring
    have hb' := field_mono hSum le_rfl hh
    have ha' := hb'.amplitude.weaken (p' := 0) (by positivity) (show 0 ≤ S.R by linarith)
      (fun _ hy ↦ mem_ball_zero_iff.mpr hy.2)
    exact field_congr ⟨hb'.core,hb'.phase,ha'.mono le_rfl (by norm_num)⟩ hR
      (fun v hv y _ ↦ (hδ v hv y).symm)
  have hHU : H ≤ U := (le_add_of_nonneg_right hH₅).trans hH
  have hCorrection : IsFieldSymbol w m (S.ε^2*U) 0 0 (uSet K) S.R Z.Θ :=
    field_mono (field_add (uniqueDiffOn_univ.prod hK) hY.correction hδF) le_rfl
      (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left hH (sq_nonneg _))
  have hZ : IsFamilyBase w V L r₀ ρ₁ 𝔾 b S m U (S.ε^(1/4:ℝ)*A) Z := by
    refine ⟨?_,⟨CurveStep.finite_family_mono hY.near.1 le_rfl (fun _ _ ↦ ?_),
      CurveStep.finite_family_mono hY.near.2 le_rfl (fun _ _ ↦ ?_)⟩,
      CurveStep.finite_family_mono hY.rest le_rfl (fun _ _ ↦ ?_),
      ⟨hY.outer.1,fun k h₁ h₂ z hz ↦ (hY.outer.2 k h₁ h₂ z hz).trans ?_⟩,hCorrection⟩
    · intro p hp
      have hy := hY.base p hp
      have hεp : 0 < (S.member p).ε := hε
      have hcp : 0 < (S.member p).c := hc
      refine ⟨hy.chart,hy.start,⟨CurveStep.finite_family_mono hy.near.1 le_rfl (fun _ _ ↦ ?_),
        CurveStep.finite_family_mono hy.near.2 le_rfl (fun _ _ ↦ ?_)⟩,
        ⟨CurveStep.finite_family_mono hy.rest.1 le_rfl (fun _ _ ↦ ?_),hy.rest.2⟩,
        ⟨hy.outer.1,fun k h₁ h₂ z hz ↦ (hy.outer.2 k h₁ h₂ z hz).trans ?_⟩,?_⟩
      · exact mul_le_mul_of_nonneg_left hHU (by positivity)
      · exact mul_le_mul_of_nonneg_left hHU (by positivity)
      · exact mul_le_mul_of_nonneg_left hHU (by positivity)
      · exact mul_le_mul_of_nonneg_left hHU (by positivity)
      · refine ⟨?_,?_,?_,familyField_slice hT hV hp hCorrection⟩
        · intro v
          change (Y.member p).Θ v 0 + familyBatchCorrection V S ψ (v.1,v.2,p) 0 = 0
          simp [familyBatchCorrection,cutProfile,hψ₀,hy.correction.1]
        · intro s t y
          change (Y.member p).Θ (s+L,t) y + familyBatchCorrection V S ψ (s+L,t,p) y =
            (Y.member p).Θ (s,t) y + familyBatchCorrection V S ψ (s,t,p) y
          rw [hy.correction.2.1]
          by_cases ht : t ∈ Icc 0 S.T
          · rw [hδ (s+L,t,p) ⟨mem_univ _,ht,hp⟩,hδ (s,t,p) ⟨mem_univ _,ht,hp⟩]
            simp only [Δ,cutProfile,hψP s (t,p) ⟨ht,hp⟩ y]
          · simp [familyBatchCorrection,ht]
        · intro v y hy'
          have hyR : 15/16*(S.R/2) ≤ ‖y‖ := by change 15/32*S.R ≤ _ at hy'; linarith
          have hCut (q : Q) : Δ q y = 0 := by
            unfold Δ cutProfile
            rw [Matching.cutoff_zero (by linarith : 0 < S.R/2) hyR,Complex.ofReal_zero,zero_mul]
          change (Y.member p).Θ v y + (if (v.2,p) ∈ K then Δ (v.1,v.2,p) y else 0) = 0
          rw [hy.correction.2.2.1 v y hy',hCut,ite_self,add_zero]
    · exact mul_le_mul_of_nonneg_left hHU (by positivity)
    · exact mul_le_mul_of_nonneg_left hHU (by positivity)
    · exact mul_le_mul_of_nonneg_left hHU (by positivity)
    · exact mul_le_mul_of_nonneg_left hHU (by positivity)
  have heΞ' (v : Q) (hv : v ∈ uSet K) (y : ℝ²) :
      stageCorrection hw L b (S.member v.2.2) (Z.member v.2.2) (v.1,v.2.1) y = (Ξ+Δ) v y := by
    calc
      _ = stageCorrection hw L b (S.member v.2.2) (Y.member v.2.2) (v.1,v.2.1) y +
          familyBatchCorrection V S ψ v y := by
        unfold stageCorrection
        exact (add_assoc _ _ _).symm
      _ = _ := by rw [heΞ v hv y,hδ v hv]; rfl
  have heκ' (v : Q) (hv : v ∈ uSet K) (y : ℝ²) :
      stageExponent w L b (S.member v.2.2) (Z.member v.2.2)
        (fun s t ↦ Φ s (t,v.2.2)) (fun s t ↦ β s (t,v.2.2)) (v.1,v.2.1) y = κ v y :=
    heκ v hv y
  have hBg' : IsSmallBackground w m (H₂+H₅) S.ε K S.R κ (Ξ+Δ) := by
    have hΔ' := field_mono hSum le_rfl (show H₅*S.ε*A ≤ S.ε*H₅ by
      rw [mul_comm S.ε H₅]
      exact mul_le_of_le_one_right (by positivity) hA')
    refine ⟨hBg.smooth,hBg.modulus.mono le_rfl ?_,fun j ↦ (hBg.normal j).mono le_rfl ?_,
      hBg.along.mono le_rfl (le_add_of_nonneg_right hH₅),
      fun u hu ↦ (hBg.param u hu).mono le_rfl (le_add_of_nonneg_right hH₅),?_⟩
    · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hH₅) hε.le
    · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hH₅) hε.le
    · exact field_mono (field_add (uniqueDiffOn_univ.prod hK) hBg.correction hΔ') le_rfl
        (by rw [mul_add])
  refine ⟨hZ,hSplitZ,hPhase,?_,?_⟩
  · exact small_background_mono le_rfl hH₂ hε.le (background_congr hR
      (fun x hx ↦ (heκ' x.1 hx.1 x.2).symm) (fun x hx ↦ (heΞ' x.1 hx.1 x.2).symm) hBg')
  · intro W hW hForm
    have hSlice (p : P) (hp : p ∈ V) :
        ContDiffOn ℝ ∞ (uncurry (W p)) (univ ×ˢ Icc 0 (S.c*S.T)) :=
      hW.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hx ↦ ⟨hp,hx⟩)
    refine field_congr hErr hR (fun v hv y hy ↦ ?_)
    have hPhys := family_normalized_residual hw (Fact.out : 0 < L) hm₀ hc hT hε hV hTube hR₀ hSlice
      hBg'.smooth (background_smooth hw hBg') hOp (U := W) (fun u hu z hz ↦ by
        rw [hPoint u hu z]
        have HH := hForm u.2.2 hu.2.2 (u.1,u.2.1) ⟨mem_univ _,hu.2.1⟩ z hz
        have hΞ : stageCorrection hw L b (S.member u.2.2) (Z.member u.2.2)
            (u.1,u.2.1) = (Ξ+Δ) u := funext (heΞ' u hu)
        rw [heκ' u hu z,hΞ] at HH
        exact HH) hv hy
    rw [hPoint v hv y,← heκ' v hv y,← funext (heΞ' v hv)] at hPhys
    exact hPhys.symm

end GPFilament.TubeStep
