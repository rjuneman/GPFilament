/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.TubeStepOuter
public import GPFilament.Approximation.InnerFieldBackground
public import GPFilament.Approximation.TubeComparisonBackground
public import GPFilament.Approximation.StageData
import GPFilament.Approximation.CycleWaveTime

/-! # The stage's dressed profile as a small background -/

@[expose] public noncomputable section

open Set Metric Function GLSolvability
open scoped ContDiff

namespace GPFilament.StageResidual

open PhaseKernel InnerField TubeComparison

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem outerExponent_jet {T A B : ℝ} {n : ℕ} {a b : ℝ³ → ℝ → ℝ}
    (ha : ContDiffOn ℝ ∞ (uncurry a) (univ ×ˢ Icc 0 T))
    (hb : ContDiffOn ℝ ∞ (uncurry b) (univ ×ˢ Icc 0 T)) (hT : 0 < T)
    (hA : ∀ i, 1 ≤ i → i ≤ n → ∀ q ∈ (univ : Set ℝ³) ×ˢ Icc 0 T,
      ‖iteratedFDerivWithin ℝ i (uncurry a) (univ ×ˢ Icc 0 T) q‖ ≤ A)
    (hB : HasSlabBound T n B b) :
    let F (x : ℝ³) (τ : ℝ) : ℂ := Complex.I * a x τ - b x τ
    ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ Icc 0 T) ∧
    (∀ i ≤ n, ∀ q ∈ (univ : Set ℝ³) ×ˢ Icc 0 T,
      ‖iteratedFDerivWithin ℝ i (uncurry fun x t ↦ (F x t).re) (univ ×ˢ Icc 0 T) q‖ ≤ B) ∧
    ∀ i, 1 ≤ i → i ≤ n → ∀ q ∈ (univ : Set ℝ³) ×ˢ Icc 0 T,
      ‖iteratedFDerivWithin ℝ i (uncurry F) (univ ×ˢ Icc 0 T) q‖ ≤ A+B := by
  let S := (univ : Set ℝ³) ×ˢ Icc 0 T
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  let Li := Complex.I • Complex.ofRealCLM
  let Lb := -Complex.ofRealCLM
  have hL : ‖Complex.ofRealCLM‖ ≤ 1 :=
    Complex.ofRealCLM.opNorm_le_bound zero_le_one fun r ↦ by simp
  have hLi : ‖Li‖ ≤ 1 := by simp [Li,norm_smul]
  have hLb : ‖Lb‖ ≤ 1 := by simp [Lb]
  have ha' := Li.contDiff.comp_contDiffOn ha
  have hb' := Lb.contDiff.comp_contDiffOn hb
  have he : (uncurry fun x t ↦ Complex.I * (a x t : ℂ) - (b x t : ℂ)) =
      Li ∘ uncurry a + Lb ∘ uncurry b := by
    funext q
    simp [Li,Lb,sub_eq_add_neg,smul_eq_mul,uncurry]
  dsimp only
  rw [he]
  refine ⟨ha'.add hb',?_,?_⟩
  · intro i hi q hq
    have H := hB.2 i hi q.1 q.2 hq.2
    have hr : (uncurry fun x t ↦ (Complex.I * (a x t : ℂ) - (b x t : ℂ)).re) =
        -(uncurry b) := by
      funext x
      simp [Complex.mul_re,uncurry]
    rw [hr,iteratedFDerivWithin_neg_apply hS hq,norm_neg]
    exact H
  · intro i hi hin q hq
    change ‖iteratedFDerivWithin ℝ i (fun q ↦ (Li ∘ uncurry a) q + (Lb ∘ uncurry b) q) S q‖ ≤ _
    rw [fun_iteratedFDerivWithin_add_apply (ha' q hq |>.of_le (by simp))
      (hb' q hq |>.of_le (by simp)) hS hq]
    apply (norm_add_le ..).trans
    apply add_le_add
    · exact (Li.norm_iteratedFDerivWithin_comp_left (ha q hq) hS hq (by simp : (i : ℕ∞ω) ≤ ∞)).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hLi).trans (hA i hi hin q hq))
    · exact (Lb.norm_iteratedFDerivWithin_comp_left (hb q hq) hS hq (by simp : (i : ℕ∞ω) ≤ ∞)).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hLb).trans (hB.2 i hin q.1 q.2 hq.2))

/-- The outer factor is pulled into the tube without ever controlling the value of its phase. -/
theorem stage_background {w : ℝ → ℝ} (hw : IsVortexProfile w) {L m₀ : ℝ} [Fact (0 < L)]
    (hm₀ : 0 < m₀) (M C₀ : ℕ → ℝ) (ρ₀ : ℝ) (n : ℕ) :
    ∃ C ≥ 1, ∃ p : ℕ, ∀ {S : StageSetting} {b : ℝ → Background} {X : StageData} {G : ℝ}
      {Φ : ℝ → ℝ → ℝ² → ℝ} {βₐ : ℝ → ℝ → ℝ},
      0 < S.T → S.ε ≤ 1/2 → |Real.log S.ε| ≤ G → 0 < S.ϱ →
      5*S.ϱ/4 ≤ S.δ → S.δ ≤ min 1 ρ₀ →
      IsStageScale G S.ε S.R (Icc 0 S.T) → S.ε*(C*G^p) ≤ 1 →
      let γ (s τ : ℝ) := (stageGeometry L b S X s τ).1
      let e₁ (s τ : ℝ) := (stageGeometry L b S X s τ).2.1
      let e₂ (s τ : ℝ) := (stageGeometry L b S X s τ).2.2
      IsTubeFamily L (n+5) M m₀ (Icc 0 S.T) X.lam γ e₁ e₂ →
      IsStagePhase L ρ₀ b C₀ S (n+5) X Φ βₐ →
      ContDiffOn ℝ ∞ (uncurry X.α) (univ ×ˢ Icc 0 S.T) →
      ContDiffOn ℝ ∞ (uncurry X.β) (univ ×ˢ Icc 0 S.T) →
      (∀ k, 1 ≤ k → k ≤ n+2 → ∀ q ∈ (univ : Set ℝ³) ×ˢ Icc 0 S.T,
        ‖iteratedFDerivWithin ℝ k (uncurry X.α) (univ ×ˢ Icc 0 S.T) q‖ ≤ S.ε^(5/4:ℝ)*G) →
      HasSlabBound S.T (n+2) (S.ε^2*G) X.β →
      IsFieldSymbol w n (S.ε^2*G) 0 0 (univ ×ˢ Icc 0 S.T) S.R X.Θ →
      IsSmallBackground w n (C*G^p) S.ε (Icc 0 S.T) S.R
        (stageExponent w L b S X Φ βₐ) (stageCorrection hw L b S X) := by
  obtain ⟨B,hB,q,hInner⟩ := inner_background (P := ℝ) (L := L) hw hm₀ M (C₀ (n+5)) ρ₀ n
  obtain ⟨D,hD,hOuter⟩ := TubeStep.outer_symbol (P := ℝ) (Fact.out : 0 < L) hm₀ M n
  let C := 1 + B + (2*D)^2 + 2*D
  let p := max q 2
  have hC : 1 ≤ C := by dsimp [C]; nlinarith
  have hCD : 2*D ≤ C := by dsimp [C]; nlinarith
  refine ⟨C,hC,p,?_⟩
  intro S b X G Φ βₐ hT hε' hlog hϱ hϱδ hδ hs hGate γ e₁ e₂ hTube hPhase ha hb hA hB' hΘ
  obtain ⟨hG,he,heG,hR,hRε,hlo,hRlog⟩ := hs.scales
  have hε₁ : S.ε ≤ 1 := hε'.trans (by norm_num)
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  have heR : S.ε*S.R = 5*S.ϱ/4 := by unfold StageSetting.R; field_simp [he.ne']
  have heRδ : S.ε*S.R ≤ S.δ := heR ▸ hϱδ
  have hRδ : S.R ≤ S.δ/S.ε := (le_div_iff₀ he).mpr (by simpa only [mul_comm] using heRδ)
  have hδ' : S.ε*(S.δ/S.ε) ≤ min 1 ρ₀ := by rwa [mul_comm,div_mul_cancel₀ _ he.ne']
  have hInner' := (hInner hε' hlog hRδ hδ' hs hTube hPhase.1 (hPhase.2 _ le_rfl)).1
  obtain ⟨hF,hFRe,hFDeriv⟩ := outerExponent_jet ha hb hT hA hB'
  have he2 : S.ε^2 ≤ S.ε^(5/4:ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge he hε₁ (by norm_num)
  have he54 : S.ε^(5/4:ℝ) ≤ S.ε := by
    nth_rw 2 [← Real.rpow_one S.ε]
    exact Real.rpow_le_rpow_of_exponent_ge he hε₁ (by norm_num)
  have hFDeriv' k hk hkn q hq := (hFDeriv k hk hkn q hq).trans
    (by nlinarith only [mul_le_mul_of_nonneg_right he2 hG₀,mul_le_mul_of_nonneg_right he54 hG₀]
      : S.ε^(5/4:ℝ)*G + S.ε^2*G ≤ 2*S.ε*G)
  let H := 2*D*G
  have hHG : G ≤ H := by unfold H; nlinarith only [mul_le_mul_of_nonneg_right hD hG₀, hG₀]
  have hP₁ : G ≤ G^p := by
    nth_rw 1 [← pow_one G]
    exact pow_le_pow_right₀ hG (by dsimp [p]; omega)
  have hHgate : S.ε*H ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul hCD hP₁ hG₀ (by linarith)) he.le).trans hGate
  let F (x : ℝ³) (t : ℝ) : ℂ := Complex.I * X.α x t - X.β x t
  have hOuter' := hOuter (F := F) hs.convex hs.unique he hε₁ (heRδ.trans (hδ.trans (min_le_left _ _)))
    (by positivity) (by positivity) (IsTubeFamily.of_le hTube (by omega))
    hF (fun k hk ↦ hFRe k (by omega)) hFDeriv'
  have hsH : IsStageScale H S.ε S.R (Icc 0 S.T) :=
    ⟨hs.convex,hs.unique,hG.trans hHG,he,hHgate,hR,hRε.trans hHG,
      hlo.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hHG he.le) (by linarith)),hRlog.trans hHG⟩
  have hBRe : D*(S.ε^2*G) ≤ S.ε^2*H := by unfold H; nlinarith only [show 0 ≤ D*(S.ε^2*G) by positivity]
  have hBD : D*(2*S.ε*G) ≤ S.ε*H := by unfold H; ring_nf; exact le_rfl
  have hBN : D*S.ε*(2*S.ε*G) ≤ S.ε^2*H := by unfold H; ring_nf; exact le_rfl
  have hΘ' := field_mono hΘ le_rfl (mul_le_mul_of_nonneg_left hHG (sq_nonneg _))
  have hBg := dressed_background hsH hInner' hOuter'.1
    (hOuter'.2.1.mono le_rfl hBRe)
    (fun j ↦ (hOuter'.2.2.1 j).mono le_rfl hBN)
    (hOuter'.2.2.2.1.mono le_rfl hBD)
    (fun u hu ↦ (hOuter'.2.2.2.2 u hu).mono le_rfl hBD) hΘ'
  have hComp : B*G^q+H^2 ≤ C*G^p := by
    have hq := pow_le_pow_right₀ hG (le_max_left q 2)
    have h2 := pow_le_pow_right₀ hG (le_max_right q 2)
    have hB' := mul_le_mul_of_nonneg_left hq hB
    have hD' := mul_le_mul_of_nonneg_left h2 (sq_nonneg (2*D))
    dsimp [C,H]
    nlinarith only [hB',hD',show 0 ≤ G^p by positivity, show 0 ≤ 2*D*G^p by positivity]
  exact small_background_mono le_rfl hComp he.le hBg

end GPFilament.StageResidual
