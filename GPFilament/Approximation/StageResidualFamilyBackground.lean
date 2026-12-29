/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageResidualFamilyProfile
public import GPFilament.Approximation.StageResidualBackground
public import GPFilament.Approximation.TubeStepFamilyBounds

/-! # The stage background in a common tube chart -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.StageResidualFamily

open PhaseKernel TubeStep TubeComparison InnerField CurveStep

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

def exponent (w : ℝ → ℝ) (L : ℝ) (b : ℝ → Background) (S : SettingFamily P) (X : StageFamily P)
    (Φ : ℝ → ℝ × P → ℝ² → ℝ) (β : ℝ → ℝ × P → ℝ) (v : ℝ × (ℝ × P)) (y : ℝ²) : ℂ :=
  stageExponent w L b (S.member v.2.2) (X.member v.2.2)
    (fun s t ↦ Φ s (t,v.2.2)) (fun s t ↦ β s (t,v.2.2)) (v.1,v.2.1) y

def correction {w : ℝ → ℝ} (hw : IsVortexProfile w) (L : ℝ) (b : ℝ → Background)
    (S : SettingFamily P) (X : StageFamily P) (v : ℝ × (ℝ × P)) (y : ℝ²) : ℂ :=
  stageCorrection hw L b (S.member v.2.2) (X.member v.2.2) (v.1,v.2.1) y

theorem outer_ambient {V : Set P} {T B D : ℝ} {n : ℕ} {a b : P → ℝ³ → ℝ → ℝ}
    (hT : 0 < T) (hu : UniqueDiffOn ℝ V) (ha : IsSmoothSlabFamily V T a)
    (haB : ∀ j, 1 ≤ j → j ≤ n+2 → ∀ x ∈ V ×ˢ univ ×ˢ Icc 0 T,
      ‖iteratedFDerivWithin ℝ j (fun z : P × ℝ³ × ℝ ↦ a z.1 z.2.1 z.2.2)
        (V ×ˢ univ ×ˢ Icc 0 T) x‖ ≤ D)
    (hb : JetBound (n+2) (univ ×ˢ (Icc 0 T ×ˢ V)) (uncurry (ambientPhase b)) B) :
    let K := Icc 0 T ×ˢ V
    let F (x : ℝ³) (p : ℝ × P) := Complex.I * a p.2 x p.1 - b p.2 x p.1
    ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ K) ∧
      (∀ j ≤ n+1, ∀ z ∈ (univ : Set ℝ³) ×ˢ K,
        ‖iteratedFDerivWithin ℝ j (uncurry fun x v ↦ (F x v).re) (univ ×ˢ K) z‖ ≤ B) ∧
      (∀ j, 1 ≤ j → j ≤ n+2 → ∀ z ∈ (univ : Set ℝ³) ×ˢ K,
        ‖iteratedFDerivWithin ℝ j (uncurry F) (univ ×ˢ K) z‖ ≤ D+B) := by
  intro K F
  let S := (univ : Set ℝ³) ×ˢ K
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc hT).prod hu)
  let a₀ := uncurry (ambientPhase a)
  have ha₀ : ContDiffOn ℝ ∞ a₀ S := by
    refine ha.comp (show ContDiffOn ℝ ∞ (fun x : ℝ³ × (ℝ × P) ↦ (x.2.2,x.1,x.2.1)) S by fun_prop)
      (fun x hx ↦ ⟨hx.2.2,hx.1,hx.2.1⟩)
  let b₀ := uncurry (ambientPhase b)
  let I₀ : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
  have hI : ‖I₀‖ ≤ 1 := by
    refine I₀.opNorm_le_bound zero_le_one fun x ↦ ?_
    change ‖Complex.I * (x : ℂ)‖ ≤ 1*‖x‖
    simp
  let J₀ : ℝ →L[ℝ] ℂ := -Complex.ofRealCLM
  have hJ : ‖J₀‖ ≤ 1 := by
    refine J₀.opNorm_le_bound zero_le_one fun x ↦ ?_
    change ‖-(x : ℂ)‖ ≤ 1*‖x‖
    simp
  have hb' := (hb.clm J₀ hS).mono (mul_le_of_le_one_left hb.nonneg hJ)
  have hAs := I₀.contDiff.comp_contDiffOn ha₀
  refine ⟨hAs.add hb'.smooth,?_,?_⟩
  · have hbneg := (hb.clm (-ContinuousLinearMap.id ℝ ℝ) hS).mono
      (mul_le_of_le_one_left hb.nonneg (by simpa only [norm_neg] using
        (norm_id_le (𝕜 := ℝ) (E := ℝ))))
    have he : EqOn (uncurry fun x v ↦ (F x v).re) ((-ContinuousLinearMap.id ℝ ℝ) ∘ b₀) S := by
      intro z _
      simp [F,b₀,ambientPhase,Complex.mul_re,uncurry]
    intro j hj z hz
    rw [he.iteratedFDerivWithin j hz]
    exact hbneg.bound j (by omega) z hz
  · intro j hj hj' z hz
    have h := fun_iteratedFDerivWithin_add_apply ((hAs z hz).of_le (by simp : (j:ℕ∞ω) ≤ ∞))
      ((hb'.smooth z hz).of_le (by simp : (j:ℕ∞ω) ≤ ∞)) hS hz
    change ‖iteratedFDerivWithin ℝ j (fun z ↦ (I₀ ∘ a₀) z + (J₀ ∘ uncurry (ambientPhase b)) z) S z‖ ≤ _
    rw [h]
    refine (norm_add_le ..).trans (add_le_add ?_ (hb'.bound j hj' z hz))
    exact (I₀.norm_iteratedFDerivWithin_comp_left (ha₀ z hz) hS hz (by simp : (j:ℕ∞ω) ≤ ∞)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hI).trans (ambient_phase_positive hT hu ha haB j hj hj' z hz))

set_option maxHeartbeats 1800000 in
/-- The family version of the dressed-background estimate, using the same smallness gate. -/
theorem stage_family_background {w : ℝ → ℝ} (hw : IsVortexProfile w) {L m₀ : ℝ} [Fact (0 < L)]
    (hm₀ : 0 < m₀) (M C₀ : ℕ → ℝ) (ρ₀ : ℝ) (n : ℕ) :
    ∃ C ≥ 1, ∃ p : ℕ, ∀ {V : Set P} {S : SettingFamily P} {b : ℝ → Background} {X : StageFamily P} {G : ℝ}
      {Φ : ℝ → ℝ × P → ℝ² → ℝ} {βₐ : ℝ → ℝ × P → ℝ},
      IsOpen V → 0 < S.T → S.ε ≤ 1/2 → |Real.log S.ε| ≤ G → 0 < S.ϱ →
      5*S.ϱ/4 ≤ S.δ → S.δ ≤ min 1 ρ₀ →
      IsStageScale G S.ε S.R (Icc 0 S.T ×ˢ V) → S.ε*(C*G^p) ≤ 1 →
      let γ (s : ℝ) (v : ℝ × P) := (familyGeometry L b S X s v).1
      let e₁ (s : ℝ) (v : ℝ × P) := (familyGeometry L b S X s v).2.1
      let e₂ (s : ℝ) (v : ℝ × P) := (familyGeometry L b S X s v).2.2
      IsTubeFamily L (n+5) M m₀ (Icc 0 S.T ×ˢ V) X.lam γ e₁ e₂ →
      IsFamilyPhase V L ρ₀ b C₀ S (n+5) X Φ βₐ →
      IsSmoothSlabFamily V S.T X.α →
      IsSmoothSlabFamily V S.T X.β →
      (∀ k, 1 ≤ k → k ≤ n+2 → ∀ q ∈ V ×ˢ (univ : Set ℝ³) ×ˢ Icc 0 S.T,
        ‖iteratedFDerivWithin ℝ k (fun z : P × ℝ³ × ℝ ↦ X.α z.1 z.2.1 z.2.2)
          (V ×ˢ univ ×ˢ Icc 0 S.T) q‖ ≤ S.ε^(5/4:ℝ)*G) →
      OnJets V (n+2) X.β (HasSlabBound S.T (n+2) (S.ε^2*G)) →
      IsFieldSymbol w n (S.ε^2*G) 0 0 (univ ×ˢ (Icc 0 S.T ×ˢ V)) S.R X.Θ →
      IsSmallBackground w n (C*G^p) S.ε (Icc 0 S.T ×ˢ V) S.R
        (exponent w L b S X Φ βₐ) (correction hw L b S X) := by
  obtain ⟨B,hB,q,hInner⟩ := inner_background (P := ℝ × P) (L := L) hw hm₀ M (C₀ (n+5)) ρ₀ n
  obtain ⟨D,hD,hOuter⟩ := TubeStep.outer_symbol (P := ℝ × P) (Fact.out : 0 < L) hm₀ M n
  let C := 1 + B + (2*D*(2:ℝ)^(n+2))^2 + 2*D*(2:ℝ)^(n+2)
  let p := max q 2
  have hC : 1 ≤ C := by
    have h : 0 ≤ 2*D*(2:ℝ)^(n+2) := by positivity
    dsimp [C]
    nlinarith [sq_nonneg (2*D*(2:ℝ)^(n+2))]
  have hCD : 2*D*(2:ℝ)^(n+2) ≤ C := by dsimp [C]; nlinarith
  refine ⟨C,hC,p,?_⟩
  intro V S b X G Φ βₐ hV hT hε' hlog hϱ hϱδ hδ hs hGate γ e₁ e₂ hTube hPhase ha hb hA hB' hΘ
  obtain ⟨hG,he,heG,hR,hRε,hlo,hRlog⟩ := hs.scales
  have he₁ : S.ε ≤ 1 := hε'.trans (by norm_num)
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  let K := Icc 0 S.T ×ˢ V
  have heR : S.ε*S.R = 5*S.ϱ/4 := by unfold SettingFamily.R; field_simp [he.ne']
  have heRδ : S.ε*S.R ≤ S.δ := heR ▸ hϱδ
  have hRδ : S.R ≤ S.δ/S.ε := (le_div_iff₀ he).mpr (by simpa only [mul_comm] using heRδ)
  have hδ' : S.ε*(S.δ/S.ε) ≤ min 1 ρ₀ := by rwa [mul_comm,div_mul_cancel₀ _ he.ne']
  have hInner' := (hInner hε' hlog hRδ hδ' hs hTube hPhase.1 (hPhase.2 _ le_rfl)).1
  let Dβ : ℝ := (2:ℝ)^(n+2)
  have hβ : JetBound (n+2) (univ ×ˢ K) (uncurry (ambientPhase X.β)) (Dβ*(S.ε^2*G)) :=
    ambient_phase_jet hT hV.uniqueDiffOn
      (TubeStep.joint_jet_of_onJets hV hT hb (n+2) (by positivity) hB')
  obtain ⟨hF,hFRe,hFDeriv⟩ := outer_ambient hT hV.uniqueDiffOn ha hA hβ
  have hDβ : 1 ≤ Dβ := one_le_pow₀ (by norm_num)
  have he54 : S.ε^(5/4:ℝ) ≤ S.ε := by
    nth_rw 2 [← Real.rpow_one S.ε]
    exact Real.rpow_le_rpow_of_exponent_ge he he₁ (by norm_num)
  have he2 : S.ε^2 ≤ S.ε := by nlinarith [mul_nonneg he.le (sub_nonneg.mpr he₁)]
  have hFd k hk hkn z hz := (hFDeriv k hk hkn z hz).trans (show
      S.ε^(5/4:ℝ)*G + Dβ*(S.ε^2*G) ≤ 2*Dβ*S.ε*G by
    nlinarith only [mul_le_mul_of_nonneg_right he54 hG₀,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he2 hG₀) (zero_le_one.trans hDβ),
      mul_nonneg (sub_nonneg.mpr hDβ) (mul_nonneg he.le hG₀)])
  let H := 2*D*Dβ*G
  have hHG : G ≤ H := by
    have hh : 1 ≤ 2*D*Dβ := one_le_mul_of_one_le_of_one_le (by linarith) hDβ
    exact le_mul_of_one_le_left hG₀ hh
  have hP₁ : G ≤ G^p := by
    nth_rw 1 [← pow_one G]
    exact pow_le_pow_right₀ hG (by dsimp [p]; omega)
  have hHgate : S.ε*H ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul hCD hP₁ hG₀ (by linarith)) he.le).trans hGate
  let F (x : ℝ³) (v : ℝ × P) : ℂ := Complex.I * X.α v.2 x v.1 - X.β v.2 x v.1
  have hOuter' := hOuter (F := F) hs.convex hs.unique he he₁ (heRδ.trans (hδ.trans (min_le_left _ _)))
    (by positivity) (by positivity) (IsTubeFamily.of_le hTube (by omega))
    hF (fun k hk ↦ hFRe k (by omega)) hFd
  have hsH : IsStageScale H S.ε S.R K :=
    ⟨hs.convex,hs.unique,hG.trans hHG,he,hHgate,hR,hRε.trans hHG,
      hlo.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hHG he.le) (by linarith)),hRlog.trans hHG⟩
  have hBRe : D*(Dβ*(S.ε^2*G)) ≤ S.ε^2*H := by unfold H; nlinarith only [show 0 ≤ D*Dβ*(S.ε^2*G) by positivity]
  have hBD : D*(2*Dβ*S.ε*G) ≤ S.ε*H := by dsimp [H]; ring_nf; exact le_rfl
  have hBN : D*S.ε*(2*Dβ*S.ε*G) ≤ S.ε^2*H := by dsimp [H]; ring_nf; exact le_rfl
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
    have hD' := mul_le_mul_of_nonneg_left h2 (sq_nonneg (2*D*Dβ))
    dsimp [C,H,Dβ] at *
    nlinarith only [hB',hD',show 0 ≤ G^p by positivity, show 0 ≤ 2*D*(2:ℝ)^(n+2)*G^p by positivity]
  exact small_background_mono le_rfl hComp he.le hBg

end GPFilament.StageResidualFamily

end
