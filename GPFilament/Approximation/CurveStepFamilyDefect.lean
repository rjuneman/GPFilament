/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.DefectIncrement
public import GPFilament.Approximation.CurveStepFamilyRates
import GPFilament.Approximation.ChartVariation
import GPFilament.Approximation.ChartForcingInputs
import GPFilament.Approximation.DefectIncrementVariation
import GPFilament.Approximation.DefectIncrementBounds
import GPFilament.Approximation.ModulationForcing
import GPFilament.Approximation.MotionTaylorState

/-! # The change of the curve defect on a family of fast-time slabs -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff InnerProductSpace Matrix

namespace GPFilament

open DefectIncrement ModulationTime MotionTaylor PhaseKernel ChartForcing Coordinate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P E X : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem family_slab_slice {V : Set P} {T : ℝ} {a : X → ℝ × P → E}
    (h : ContDiffOn ℝ ∞ (uncurry a) (univ ×ˢ (Icc 0 T ×ˢ V))) {p : P} (hp : p ∈ V) :
    ContDiffOn ℝ ∞ (uncurry fun x t ↦ a x (t,p)) (univ ×ˢ Icc 0 T) :=
  h.comp (show ContDiffOn ℝ ∞ (fun x : X × ℝ ↦ (x.1,x.2,p)) (univ ×ˢ Icc 0 T) from
    (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn)
    (fun _ hx ↦ ⟨hx.1,hx.2,hp⟩)

theorem family_space_slice {V : Set P} {T : ℝ} {a : X → ℝ × P → E}
    (h : ContDiffOn ℝ ∞ (uncurry a) (univ ×ˢ (Icc 0 T ×ˢ V))) {q : ℝ × P}
    (hq : q ∈ Icc 0 T ×ˢ V) : ContDiff ℝ ∞ (a · q) :=
  contDiffOn_univ.mp (h.comp (contDiff_id.prodMk contDiff_const).contDiffOn
    (fun _ hx ↦ ⟨hx,hq⟩))

def familyChartDefect (L c δ d T : ℝ)
    (𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ))
    (b : ℝ → Background) (z : ℝ → ℝ × P → ℝ² × ℝ) (g : ℝ → ℝ × P → ℝ)
    (lam : ℝ × P → ℝ) (a : ℝ³ → ℝ × P → ℝ) (s : ℝ) (q : ℝ × P) : ℝ² × ℝ :=
  chartDefect L c δ d T 𝔾 b (fun s t ↦ z s (t,q.2)) (fun s t ↦ g s (t,q.2))
    (fun t ↦ lam (t,q.2)) (fun x t ↦ a x (t,q.2)) s q.1

def familyCurveDefect (w : ℝ → ℝ) (L c ε R T : ℝ)
    (G : ℝ → ℝ × P → ℝ³ × (ℝ³ × ℝ³) × ℝ) (lam : ℝ × P → ℝ)
    (s : ℝ) (q : ℝ × P) : ℝ² :=
  curveDefect w L (lam q) ε R (fun s ↦ (G s q).1) (fun s ↦ (G s q).2.1.1)
    (fun s ↦ (G s q).2.1.2) (fun s ↦ c⁻¹ • derivWithin (fun t ↦ (G s (t,q.2)).1) (Icc 0 T) q.1) s

private theorem phase_normal_family_increment {T M A B : ℝ} {V : Set P}
    (hT : 0 < T) (hV : IsOpen V) (hv : Convex ℝ V) (hA : A ≤ 1) (hB : 0 ≤ B)
    {k : ℕ} {G₀ G₁ : ℝ × (ℝ × P) → Geometry} {β : ℝ³ → ℝ × P → ℝ}
    (hG₀ : JetBound k (univ ×ˢ (Icc 0 T ×ˢ V)) G₀ M)
    (hGd : JetBound k (univ ×ˢ (Icc 0 T ×ˢ V)) (G₁-G₀) (M*A))
    (hβ : ContDiffOn ℝ ∞ (uncurry β) (univ ×ˢ (Icc 0 T ×ˢ V)))
    (hβb : ∀ i, 1 ≤ i → i ≤ k+2 → ∀ x ∈ univ ×ˢ (Icc 0 T ×ˢ V),
      ‖iteratedFDerivWithin ℝ i (uncurry β) (univ ×ˢ (Icc 0 T ×ˢ V)) x‖ ≤ B) :
    JetBound k (univ ×ˢ (Icc 0 T ×ˢ V))
      (fun x ↦ projectNormal (G₁ x) (gradient (β · x.2) (G₁ x).1) -
        projectNormal (G₀ x) (gradient (β · x.2) (G₀ x).1)) (phaseFactor k M * B * A) := by
  let K := Icc 0 T ×ˢ V
  let S := (univ : Set ℝ) ×ˢ K
  have hK : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc hT).prod hV.uniqueDiffOn
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hK
  let p (x : ℝ × (ℝ × P)) := (G₀ x).1
  let d (x : ℝ × (ℝ × P)) := (G₁ x).1 - (G₀ x).1
  let Q := ChartForcing.phaseGradient β K
  let u₀ (x : ℝ × (ℝ × P)) := gradient (β · x.2) (G₀ x).1
  let u₁ (x : ℝ × (ℝ × P)) := gradient (β · x.2) (G₁ x).1
  have hQ : JetBound (k+1) (phaseDomain K) Q B := phaseGradient_jet hK hB hβ hβb
  have hp : JetBound k S p M := jet_clm hS hG₀ (fst ℝ ..) (ContinuousLinearMap.norm_fst_le ..)
  have hd : JetBound k S d (M*A) := jet_clm hS hGd (fst ℝ ..) (ContinuousLinearMap.norm_fst_le ..)
  have h₀ : JetBound k S u₀ (compositionBound k M*B) :=
    (phaseComposition hK (hQ.of_le_order (by omega : k ≤ k+1)) hp).congr
      (fun x hx ↦ (phaseGradient_eval hβ (G₀ x).1 hx.2).symm)
  have h₁ : JetBound k S (u₁-u₀)
      (((2:ℝ)^k * compositionBound k (M+M)*M)*B*A) := by
    refine (phaseGradient_increment ((convex_Icc 0 T).prod hv) hK hA hQ hp hd hG₀.nonneg).congr ?_
    intro x hx
    change gradient (β · x.2) (G₁ x).1 - gradient (β · x.2) (G₀ x).1 =
      Q ((G₀ x).1 + ((G₁ x).1 - (G₀ x).1),x.2) - Q ((G₀ x).1,x.2)
    dsimp only [Q]
    rw [add_sub_cancel,phaseGradient_eval hβ _ hx.2,phaseGradient_eval hβ _ hx.2]
  exact (normal_increment hS hA hG₀ hGd h₀ h₁).mono (le_of_eq (by unfold phaseFactor; ring))

set_option maxHeartbeats 2400000 in
/-- A7: the change of the defect of the curve equation in one step. The old phase is `α`, the new one `α + a`, the states are `z` and `z + g`. Up to small terms the change is minus twice the
gradient of the new phase on the old curve. The sizes: `η` of `α`, `A` of `a` and `g`, `B` of the old chart defect, `B'` of its change. -/
theorem family_defect_increment {L R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] {U : Set C(AddCircle L, StateJet × BackgroundJet)} {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) : ∃ r > 0, r ≤ ρ ∧ ∀ (k : ℕ) (N : ℝ), ∃ C : ℝ, ∀ {T T' ε c R₁ η A B B' : ℝ} {w : ℝ → ℝ} {b : ℝ → Background} {V : Set P} {z g : ℝ → ℝ × P → ℝ² × ℝ} {g₀ g₁ : ℝ → ℝ × P → ℝ}
      {lam₀ lam₁ : ℝ × P → ℝ} {α a : ℝ³ → ℝ × P → ℝ}, IsOpen V → Convex ℝ V → 0 < T → 0 < ε → ε ≤ 1 / 3 → 0 < c → c * T' = T → |coreConstant w R₁| ≤ c₀ → 0 ≤ η → η ≤ 1 → 0 ≤ A → A ≤ 1 → 0 ≤ B → B ≤ 1 → 0 ≤ B' → B' ≤ 1 →
      let b' : ℝ × P → Background := fun τ ↦ b (c * τ.1)
      IsBackgroundPath L T R 𝔞 |Real.log ε|⁻¹ (coreConstant w R₁) b → IsBackgroundFamily L R 𝔞 |Real.log ε|⁻¹ (coreConstant w R₁) (k + 1) N ((Icc 0 T' ×ˢ V)) b' →
      IsGraphFamily L r ((Icc 0 T' ×ˢ V)) z → IsGraphFamily L r ((Icc 0 T' ×ˢ V)) (z + g) → IsBoundedFamily (k + 9) (fun _ ↦ N) ((Icc 0 T' ×ˢ V)) z → IsBoundedFamily (k + 9) (fun _ ↦ A) ((Icc 0 T' ×ˢ V)) g →
      IsChartFamily L ρ₁ ((Icc 0 T' ×ˢ V)) b' z g₀ lam₀ → IsChartFamily L ρ₁ ((Icc 0 T' ×ˢ V)) b' (z + g) g₁ lam₁ →
      ContDiffOn ℝ ∞ (uncurry α) (univ ×ˢ (Icc 0 T' ×ˢ V)) → ContDiffOn ℝ ∞ (uncurry a) (univ ×ˢ (Icc 0 T' ×ˢ V)) →
      (∀ n, 1 ≤ n → n ≤ k + 2 → ∀ p ∈ (univ : Set ℝ³) ×ˢ (Icc 0 T' ×ˢ V), ‖iteratedFDerivWithin ℝ n (uncurry α) (univ ×ˢ (Icc 0 T' ×ˢ V)) p‖ ≤ η ∧ ‖iteratedFDerivWithin ℝ n (uncurry a) (univ ×ˢ (Icc 0 T' ×ˢ V)) p‖ ≤ A) →
      let F₀ := familyChartDefect L c |Real.log ε|⁻¹ (coreConstant w R₁) T' 𝔾 b z g₀ lam₀ α
      let F₁ := familyChartDefect L c |Real.log ε|⁻¹ (coreConstant w R₁) T' 𝔾 b (z + g) g₁ lam₁ (α + a)
      IsBoundedFamily (k + 9) (fun _ ↦ B) ((Icc 0 T' ×ˢ V)) F₀ → IsBoundedFamily (k + 9) (fun _ ↦ B') ((Icc 0 T' ×ˢ V)) (F₁ - F₀) →
      let 𝒢 : (ℝ → ℝ × P → ℝ² × ℝ) → (ℝ → ℝ × P → ℝ) → (ℝ × P → ℝ) → ℝ → ℝ × P → ℝ³ × (ℝ³ × ℝ³) × ℝ := fun z g lam ↦ chartGeometry L b' z g lam
      let f : (ℝ → ℝ × P → ℝ³ × (ℝ³ × ℝ³) × ℝ) → (ℝ × P → ℝ) → ℝ → ℝ × P → ℝ² := fun 𝒢 lam s τ ↦
        familyCurveDefect w L c ε R₁ T' 𝒢 lam s τ
      IsBoundedFamily k (fun _ ↦ C * (|Real.log ε| * (B' + B * A) + (η + A) * A)) ((Icc 0 T' ×ˢ V)) fun s τ ↦
        f (𝒢 (z + g) g₁ lam₁) lam₁ s τ - f (𝒢 z g₀ lam₀) lam₀ s τ +
          (2 : ℝ) • normalComponents (fun s ↦ (𝒢 z g₀ lam₀ s τ).2.1.1) (fun s ↦ (𝒢 z g₀ lam₀ s τ).2.1.2) s (gradient (a · τ) (𝒢 z g₀ lam₀ s τ).1) := by
  classical
  by_cases hR : 0 < R
  swap
  · refine ⟨ρ,h𝔾.pos.1,le_rfl,fun _ _ ↦ ⟨0,?_⟩⟩
    intro T T' ε c R₁ η A B B' w b V z g g₀ g₁ lam₀ lam₁ α a hVo hVc hT _ _ _ _ _ _ _ _ _ _ _ _ _ b' hb
    have H := hb.slice 0 ⟨le_rfl,hT.le⟩
    exact (hR (zero_lt_one.trans (background_bound_one H.1 H.2))).elim
  obtain ⟨rV,hrV,hrVρ,hV⟩ := chart_velocity h𝔾
  obtain ⟨rG,hrG,_,_,_,hG⟩ := chart_family (P := ℝ × P) (𝔞 := 𝔞) (c₀ := c₀) h𝔾
  obtain ⟨rW,hrW,_,hW⟩ := chart_variation_family (P := ℝ × P) (𝔞 := 𝔞) (c₀ := c₀) h𝔾
  obtain ⟨rE,hrE,_,hE⟩ := exists_chart_variations h𝔾 hR
  let r := min rV (min rG (min rW rE))
  have hrV' : r ≤ rV := min_le_left _ _
  have hrG' : r ≤ rG := (min_le_right _ _).trans (min_le_left _ _)
  have hrW' : r ≤ rW := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrE' : r ≤ rE := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hrρ : r ≤ ρ := hrV'.trans hrVρ
  refine ⟨r,lt_min hrV (lt_min hrG (lt_min hrW hrE)),hrρ,?_⟩
  intro k N
  obtain ⟨Cγ,hG⟩ := hG k N
  obtain ⟨Cw,hW⟩ := hW k N
  let M := max Cγ 0
  let W := max Cw 0
  let Cp := phaseFactor k M
  let Cn := normalFactor k * (4*M*W)
  have hM : 0 ≤ M := le_max_right _ _
  have hWn : 0 ≤ W := le_max_right _ _
  have hCp : 0 ≤ Cp := phaseFactor_nonneg k hM
  have hCn : 0 ≤ Cn := mul_nonneg (normalFactor_nonneg k) (by positivity)
  refine ⟨2*Cp+Cn,?_⟩
  intro T T' ε c R₁ η A B B' w b V z g g₀ g₁ lam₀ lam₁ α a hVo hVc hT hε hε₃ hc he h𝔠 hη _hη₁
    hA hA₁ hB _hB₁ hB' _hB'₁ b' hb hb' hz hzg hzB hgB hc₀ hc₁ hα ha hab F₀ F₁ hF₀ hFd 𝒢 f
  have hε₁ : ε < 1 := hε₃.trans_lt (by norm_num)
  have hT' := positive hc hT he
  let K := Icc (0:ℝ) T' ×ˢ V
  let S := (univ : Set ℝ) ×ˢ K
  have hK : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc hT').prod hVo.uniqueDiffOn
  have hKc : Convex ℝ K := (convex_Icc 0 T').prod hVc
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hK
  have hδ := inv_log_mem hε hε₃
  have hzs := hzB.smooth
  have hzgs : ContDiffOn ℝ ∞ (uncurry (z+g)) S := hzs.add hgB.smooth
  have hαa : ContDiffOn ℝ ∞ (uncurry (α+a)) (univ ×ˢ K) := hα.add ha
  have getVelocity {u : ℝ → ℝ × P → ℝ² × ℝ} {g : ℝ → ℝ × P → ℝ}
      {lam : ℝ × P → ℝ} {α : ℝ³ → ℝ × P → ℝ}
      (hu : ContDiffOn ℝ ∞ (uncurry u) S) (huG : IsGraphFamily L rV K u)
      (huC : IsChartFamily L ρ₁ K b' u g lam) (hα : ContDiffOn ℝ ∞ (uncurry α) (univ ×ˢ K)) :
      let F := familyChartDefect L c |Real.log ε|⁻¹ (coreConstant w R₁) T' 𝔾 b u g lam α
      let Γ := chartGeometry L b' u g lam
      (∀ t ∈ K, Periodic (F · t) L ∧ ∀ s, (F s t).2 = (F 0 t).2) ∧
        ∃ θ : ℝ → ℝ × P → ℝ, ∀ t ∈ K,
          (b' t).IsChartVariation L (fun s ↦ (u s t).1) (g · t) (fun s ↦ (F s t).1) (F 0 t).2 (θ · t) ∧
          ∀ s, familyCurveDefect w L c ε R₁ T' Γ lam s t =
              -(2:ℝ) • normalComponents (fun x ↦ (Γ x t).2.1.1) (fun x ↦ (Γ x t).2.1.2) s
                (gradient (α · t) (Γ s t).1) -
                |Real.log ε| • normalComponents (fun x ↦ (Γ x t).2.1.1) (fun x ↦ (Γ x t).2.1.2) s
                  ((b' t).variation (fun s ↦ (F s t).1) (θ · t) s) := by
    intro F Γ
    have H (p : P) (hp : p ∈ V) := hV (z := fun s τ ↦ u s (τ,p))
      (g := fun s τ ↦ g s (τ,p)) (lam := fun τ ↦ lam (τ,p)) (α := fun x τ ↦ α x (τ,p))
      hT hε hε₁ hc he hb (family_slab_slice hu hp) (fun t ht ↦ huG (t,p) ⟨ht,hp⟩)
      (fun t ht ↦ huC (t,p) ⟨ht,hp⟩) (family_slab_slice hα hp)
    let θ (s : ℝ) (t : ℝ × P) := if hp : t.2 ∈ V then (H t.2 hp).2.2.2.choose s t.1 else 0
    refine ⟨fun t ht ↦ (H t.2 ht.2).2.2.1 t.1 ht.1,θ,fun t ht ↦ ?_⟩
    have hθ : (θ · t) = ((H t.2 ht.2).2.2.2.choose · t.1) := by
      funext s
      simp only [θ,dite_eq_left ht.2]
    rw [hθ]
    exact (H t.2 ht.2).2.2.2.choose_spec t.1 ht.1
  obtain ⟨hF₀P,θ₀,hθ₀⟩ := getVelocity hzs (graph_small_mono hz hrV') hc₀ hα
  obtain ⟨hF₁P,θ₁,hθ₁⟩ := getVelocity hzgs (graph_small_mono hzg hrV') hc₁ hαa
  have hF₁smooth := (hF₀.smooth.add hFd.smooth).congr
    (fun x _ ↦ show F₁ x.1 x.2 = F₀ x.1 x.2 + (F₁ x.1 x.2 - F₀ x.1 x.2) by abel)
  have getVariation {u F : ℝ → ℝ × P → ℝ² × ℝ} {g : ℝ → ℝ × P → ℝ} {lam : ℝ × P → ℝ}
      (hG : IsGraphFamily L rE K u) (hu : ContDiffOn ℝ ∞ (uncurry u) S)
      (hC : IsChartFamily L ρ₁ K b' u g lam) (hF : ContDiffOn ℝ ∞ (uncurry F) S)
      (hP : ∀ t ∈ K, Periodic (F · t) L) :
      ∃ θ : ℝ → ℝ × P → ℝ, ∀ t ∈ K,
        (b' t).IsChartVariation L (fun s ↦ (u s t).1) (g · t) (fun s ↦ (F s t).1) (F 0 t).2 (θ · t) := by
    have H (p : P) (hp : p ∈ V) := hE (K := Icc 0 T') (b := fun t ↦ b' (t,p))
      (z := fun s t ↦ u s (t,p)) (F := fun s t ↦ F s (t,p)) (g := fun s t ↦ g s (t,p))
      (lam := fun t ↦ lam (t,p)) (fun t ht ↦ hb'.slice (t,p) ⟨ht,hp⟩)
      (fun t ht ↦ hG (t,p) ⟨ht,hp⟩) (family_slab_slice hu hp) (fun t ht ↦ hC (t,p) ⟨ht,hp⟩)
      (family_slab_slice hF hp) (fun t ht ↦ hP (t,p) ⟨ht,hp⟩)
    let θ (s : ℝ) (t : ℝ × P) := if hp : t.2 ∈ V then (H t.2 hp).choose s t.1 else 0
    refine ⟨θ,fun t ht ↦ ?_⟩
    have hθ : (θ · t) = ((H t.2 ht.2).choose · t.1) := by
      funext s
      simp only [θ,dite_eq_left ht.2]
    rw [hθ]
    exact (H t.2 ht.2).choose_spec t.1 ht.1
  let D := F₁-F₀
  have hDP (t : ℝ × P) (ht : t ∈ K) : Periodic (D · t) L ∧ ∀ s, (D s t).2 = (D 0 t).2 := by
    refine ⟨(hF₁P t ht).1.sub (hF₀P t ht).1,fun s ↦ ?_⟩
    change (F₁ s t).2-(F₀ s t).2 = (F₁ 0 t).2-(F₀ 0 t).2
    rw [(hF₁P t ht).2 s,(hF₀P t ht).2 s]

  -- Estimate the supplied chart geometry using uniqueness of the recovered chart.
  obtain ⟨gBase,lamBase,hcBase,_,hGBase,_,hGinc⟩ := hG hδ h𝔠 hKc hK hb'
    (graph_small_mono hz hrG') hzB
  have hSame (t : ℝ × P) (ht : t ∈ K) : ((gBase · t),lamBase t) = ((g₀ · t),lam₀ t) :=
    (chart_slice_unique h𝔾 hb' hrρ hz hzs ht).unique (hcBase t ht) (hc₀ t ht)
  let G₀ := uncurry (𝒢 z g₀ lam₀)
  let G₁ := uncurry (𝒢 (z+g) g₁ lam₁)
  have hGeq (x : ℝ × (ℝ × P)) (hx : x ∈ S) : chartGeometry L b' z gBase lamBase x.1 x.2 = G₀ x := by
    have hs := hSame x.2 hx.2
    have h₁ : (gBase · x.2) = (g₀ · x.2) := congrArg Prod.fst hs
    have h₂ : lamBase x.2 = lam₀ x.2 := congrArg Prod.snd hs
    simp only [chartGeometry,G₀,𝒢,uncurry,h₁,h₂]
  have bounded {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {v : ℝ → ℝ × P → Y}
      {a d : ℝ} (hv : IsBoundedFamily k (fun _ ↦ a) K v) (hd : 0 ≤ d) (had : a ≤ d) :
      JetBound k S (uncurry v) d :=
    ⟨hd,hv.smooth,fun n hn x hx ↦ (hv.bound n hn x hx).trans had⟩
  have hG₀ : JetBound k S G₀ M :=
    (bounded hGBase hM (le_max_left _ _)).congr (fun x hx ↦ (hGeq x hx).symm)
  have hGd : JetBound k S (G₁-G₀) (M*A) := by
    have H := (hGinc hA hA₁ (graph_small_mono hzg hrG') hgB hc₁).1
    refine (bounded H (mul_nonneg hM hA) (mul_le_mul_of_nonneg_right (le_max_left _ _) hA)).congr ?_
    intro x hx
    change G₁ x - G₀ x =
      G₁ x - chartGeometry L b' z gBase lamBase x.1 x.2
    rw [hGeq x hx]
  have hGrad : JetBound k S (fun x ↦
      projectNormal (G₁ x) (gradient ((α+a) · x.2) (G₁ x).1) -
      projectNormal (G₀ x) (gradient ((α+a) · x.2) (G₀ x).1)) (Cp*(η+A)*A) :=
    phase_normal_family_increment hT' hVo hVc hA₁ (add_nonneg hη hA) hG₀ hGd hαa
      (fun i hi hi' x hx ↦ by
        change ‖iteratedFDerivWithin ℝ i (uncurry α + uncurry a) (univ ×ˢ K) x‖ ≤ η + A
        rw [iteratedFDerivWithin_add_apply ((hα x hx).of_le (by simp))
          ((ha x hx).of_le (by simp)) (uniqueDiffOn_univ.prod hK) hx]
        exact (norm_add_le _ _).trans (add_le_add (hab i hi hi' x hx).1 (hab i hi hi' x hx).2))

  -- Carry the old chart defect to the new chart, then vary the data there.
  obtain ⟨θ₁₀,hθ₁₀⟩ := getVariation (graph_small_mono hzg hrE') hzgs hc₁ hF₀.smooth
    (fun t ht ↦ (hF₀P t ht).1)
  obtain ⟨θD₀,hθD₀⟩ := getVariation (graph_small_mono hz hrE') hzs hc₀ hFd.smooth
    (fun t ht ↦ (hDP t ht).1)
  have hΘD (t : ℝ × P) (ht : t ∈ K) :
      (b' t).IsChartVariation L (fun s ↦ ((z+g) s t).1) (g₁ · t)
        (fun s ↦ (D s t).1) (D 0 t).2 ((θ₁-θ₁₀) · t) := by
    have hF₁s : ContDiff ℝ ∞ (fun s ↦ (F₁ s t).1) :=
      contDiff_fst.comp (slice_smooth hF₁smooth ht)
    have hF₀s : ContDiff ℝ ∞ (fun s ↦ (F₀ s t).1) := contDiff_fst.comp (slice_smooth hF₀.smooth ht)
    exact chart_variation_sub (hb'.slice t ht).1 hF₁s hF₀s (hθ₁ t ht).1 (hθ₁₀ t ht)
  let V (F₂ : ℝ → ℝ × P → ℝ² × ℝ) (θ : ℝ → ℝ × P → ℝ) (s : ℝ) (t : ℝ × P) :=
    (b' t).variation (fun s ↦ (F₂ s t).1) (θ · t) s
  let V₀ := uncurry (V F₀ θ₀)
  let V₁ := uncurry (V F₁ θ₁)
  let V₁₀ := uncurry (V F₀ θ₁₀)
  let VD₀ := uncurry (V D θD₀)
  let VD₁ := uncurry (V D (θ₁-θ₁₀))
  obtain ⟨hV₀,hV₁₀⟩ := hW hδ h𝔠 hA hA₁ hB hKc hK hb'
    (graph_small_mono hz hrW') (graph_small_mono hzg hrW') hzB hgB hc₀ hc₁ hF₀P hF₀
    (fun t ht ↦ (hθ₀ t ht).1) hθ₁₀
  obtain ⟨hVD₀,hVDinc⟩ := hW hδ h𝔠 hA hA₁ hB' hKc hK hb'
    (graph_small_mono hz hrW') (graph_small_mono hzg hrW') hzB hgB hc₀ hc₁ hDP hFd hθD₀ hΘD
  have hV₀' : JetBound k S V₀ (W*B) :=
    bounded hV₀ (mul_nonneg hWn hB) (mul_le_mul_of_nonneg_right (le_max_left _ _) hB)
  have hV₁₀' : JetBound k S (V₁₀-V₀) (W*B*A) :=
    bounded hV₁₀ (by positivity) (by gcongr; exact le_max_left _ _)
  have hVD₀' : JetBound k S VD₀ (W*B') :=
    bounded hVD₀ (by positivity) (by gcongr; exact le_max_left _ _)
  have hVDinc' : JetBound k S (VD₁-VD₀) (W*B') :=
    bounded hVDinc (by positivity) (by
      calc
        _ ≤ W*B'*A := by gcongr; exact le_max_left _ _
        _ ≤ _ := mul_le_of_le_one_right (by positivity) hA₁)
  have hVd : JetBound k S (V₁-V₀) (W*(2*B'+B*A)) := by
    refine (((hVDinc'.add hVD₀' hS).add hV₁₀' hS).mono (le_of_eq (by ring))).congr ?_
    intro x _
    have H : VD₁ x = V₁ x-V₁₀ x :=
      congrFun (variation_sub (b' x.2) (fun s ↦ (F₁ s x.2).1) (fun s ↦ (F₀ s x.2).1)
        (θ₁ · x.2) (θ₁₀ · x.2)) x.1
    simp only [Pi.sub_apply,H]
    abel
  have hVar : JetBound k S
      (fun x ↦ projectNormal (G₁ x) (V₁ x)-projectNormal (G₀ x) (V₀ x)) (Cn*(B'+B*A)) := by
    refine (normal_increment hS hA₁ hG₀ hGd hV₀' hVd).mono ?_
    dsimp only [Cn]
    have H : 0 ≤ normalFactor k * M * W := by
      exact mul_nonneg (mul_nonneg (normalFactor_nonneg k) hM) hWn
    calc
      _ = (normalFactor k*M*W)*(4*B'+3*(B*A)) := by ring
      _ ≤ (normalFactor k*M*W)*(4*(B'+B*A)) := by
        exact mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg hB hA]) H
      _ = _ := by ring

  -- Combine the two exact velocity identities and cancel the new phase on the old curve.
  apply family_of_jet
  refine (((scale_jet hS hGrad (-2)).add (scale_jet hS hVar (-|Real.log ε|)) hS).mono ?_).congr ?_
  · simp only [abs_neg,abs_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    have hP : 0 ≤ (η+A)*A := by positivity
    have hV : 0 ≤ |Real.log ε| * (B'+B*A) := by positivity
    calc
      _ = (2*Cp)*((η+A)*A) + Cn*(|Real.log ε| * (B'+B*A)) := by ring
      _ ≤ (2*Cp+Cn)*((η+A)*A) + (2*Cp+Cn)*(|Real.log ε| * (B'+B*A)) :=
        add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCn) hP)
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hV)
      _ = _ := by ring
  · rintro ⟨s,t⟩ hx
    have ht := hx.2
    have H₀ := (hθ₀ t ht).2 s
    have H₁ := (hθ₁ t ht).2 s
    change f (𝒢 z g₀ lam₀) lam₀ s t =
      -(2:ℝ) • projectNormal (G₀ (s,t)) (gradient (α · t) (G₀ (s,t)).1) -
        |Real.log ε| • projectNormal (G₀ (s,t)) (V₀ (s,t)) at H₀
    change f (𝒢 (z+g) g₁ lam₁) lam₁ s t =
      -(2:ℝ) • projectNormal (G₁ (s,t)) (gradient ((α+a) · t) (G₁ (s,t)).1) -
        |Real.log ε| • projectNormal (G₁ (s,t)) (V₁ (s,t)) at H₁
    change f (𝒢 (z+g) g₁ lam₁) lam₁ s t - f (𝒢 z g₀ lam₀) lam₀ s t +
      (2:ℝ) • projectNormal (G₀ (s,t)) (gradient (a · t) (G₀ (s,t)).1) = _
    have hGradAdd : gradient ((α+a) · t) (G₀ (s,t)).1 =
        gradient (α · t) (G₀ (s,t)).1 + gradient (a · t) (G₀ (s,t)).1 :=
      gradient_add_of_smooth (family_space_slice hα ht) (family_space_slice ha ht) _
    rw [H₀,H₁]
    simp only [hGradAdd,map_add,smul_add,smul_sub,neg_smul]
    abel

end GPFilament
