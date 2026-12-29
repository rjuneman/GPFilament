/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CurveStepFamilyGeometry
public import GPFilament.Approximation.CurveStepFamilySource
public import GPFilament.Approximation.CurveStepEndpoint

import GPFilament.Approximation.ModulationBounds
import GPFilament.Approximation.ChartForcingInputs
import GPFilament.Approximation.DefectIncrementBounds

/-! # The chart along the segment joining the old and new graph families -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.CurveStep

open ModulationTime MotionTaylor PhaseKernel ChartForcing FieldChart

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

abbrev familyParams (V : Set P) (T A : ℝ) : Set (ℝ × (P × ℝ)) := Icc 0 T ×ˢ (V ×ˢ Icc 0 A)

def familyTimeRate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : Set P) (T A c : ℝ) (f : ℝ → ℝ × (P × ℝ) → E) :=
  familyDirectionalRate (familyParams V T A) c (1,0) f

theorem family_timeRate_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set P} {T A c : ℝ} (hT : 0 < T) (hV : UniqueDiffOn ℝ V) (hA : 0 < A)
    {f : ℝ → ℝ × (P × ℝ) → E} (hf : ContDiffOn ℝ ∞ (uncurry f) (Domain (familyParams V T A)))
    (s : ℝ) {v : ℝ × (P × ℝ)} (hv : v ∈ familyParams V T A) :
    familyTimeRate V T A c f s v = c⁻¹ • derivWithin (fun t ↦ f s (t,v.2)) (Icc 0 T) v.1 :=
  congrArg (c⁻¹ • ·) (family_time_deriv_eq hT (hV.prod (uniqueDiffOn_Icc hA)) hf s hv.1 hv.2).symm

theorem family_interpolate_rate {V : Set P} {T A c : ℝ}
    (hT : 0 < T) (hV : UniqueDiffOn ℝ V) (hA : 0 < A)
    {z g : ℝ → ℝ × P → State}
    (hz : ContDiffOn ℝ ∞ (uncurry z) (Domain (Icc 0 T ×ˢ V)))
    (hg : ContDiffOn ℝ ∞ (uncurry g) (Domain (Icc 0 T ×ˢ V)))
    (s : ℝ) {v : ℝ × (P × ℝ)} (hv : v ∈ familyParams V T A) :
    familyTimeRate V T A c (familyInterpolate A z g) s v =
      familyInterpolate A
        (fun s q ↦ c⁻¹ • derivWithin (fun t ↦ z s (t,q.2)) (Icc 0 T) q.1)
        (fun s q ↦ c⁻¹ • derivWithin (fun t ↦ g s (t,q.2)) (Icc 0 T) q.1) s v := by
  let F := TubeComparison.forget (P := P)
  have hm : MapsTo F (Domain (familyParams V T A)) (Domain (Icc 0 T ×ˢ V)) :=
    fun x hx ↦ ⟨hx.1,hx.2.1,hx.2.2.1⟩
  have hf : ContDiffOn ℝ ∞ (uncurry (familyInterpolate A z g)) (Domain (familyParams V T A)) :=
    (hz.comp F.contDiff.contDiffOn hm).add
      ((contDiff_snd.snd.snd.div_const A).contDiffOn.smul (hg.comp F.contDiff.contDiffOn hm))
  rw [family_timeRate_eq hT hV hA hf s hv]
  change c⁻¹ • derivWithin ((fun t ↦ z s (t,v.2.1)) + (v.2.2/A) • (fun t ↦ g s (t,v.2.1)))
    (Icc 0 T) v.1 = _
  have hz' := (time_slice (family_slab_slice hz hv.2.1) s).differentiableOn (by simp) _ hv.1
  have hg' := (time_slice (family_slab_slice hg hv.2.1) s).differentiableOn (by simp) _ hv.1
  rw [derivWithin_add hz' (hg'.const_smul _),derivWithin_const_smul (v.2.2/A) hg',smul_add]
  simp only [familyInterpolate,smul_smul]
  rw [mul_comm c⁻¹]

theorem stage_time_background_family {L T R 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T)
    {b : ℝ → Background} (hb : ∀ δ ∈ Icc (0:ℝ) 1, ∀ d, |d| ≤ c₀ → IsBackgroundPath L T R 𝔞 δ d b)
    (hc₀ : 0 ≤ c₀) (n : ℕ) : ∃ B ≥ 0, ∀ {V : Set P} {T' A c δ d : ℝ},
      UniqueDiffOn ℝ V → 0 < A → 0 < c → c ≤ 1 → c*T' = T → δ ∈ Icc 0 1 → |d| ≤ c₀ →
      let b' := fun v : ℝ × (P × ℝ) ↦ b (c*v.1)
      IsBackgroundFamily L R 𝔞 δ d n B (familyParams V T' A) b' ∧
        IsBoundedFamily n (fun _ ↦ B) (familyParams V T' A)
          (familyTimeRate V T' A c (fun s v ↦ (backgroundJet (b' v) δ d s,(b' v).c s))) := by
  obtain ⟨B,hB,hBg⟩ := backgrounds_rescaled hT hc₀ hb (n+1)
  refine ⟨B,hB,?_⟩
  intro V T' A c δ d hV hA hc hc₁ he hδ hd b'
  have hT' := positive hc hT he
  let K := familyParams V T' A
  let f (s t : ℝ) := (backgroundJet (b t) δ d s,(b t).c s)
  have hP := hBg hδ hd zero_lt_one le_rfl (one_mul T)
  have hf : JetBound (n+1) (Slab T) (uncurry f) B :=
    (((jet_of_family hB hP.jet).pair (jet_of_family hB hP.curve) (unique hT)).mono
      (max_le le_rfl le_rfl)).congr (by intro x _; simp [f,uncurry])
  have hg := background_family_adjoin hT' (hV.prod (uniqueDiffOn_Icc hA)) hB (hBg hδ hd hc hc₁ he)
  let r (s t : ℝ) := derivWithin (f s) (Icc 0 T) t
  have hR := family_rate hT hf
  have hr := family_rescale hT hT' hc hc₁ he hB (family_of_jet hR)
  have hK : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc hT').prod (hV.prod (uniqueDiffOn_Icc hA))
  have lift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {u : ℝ → ℝ → E}
      (hu : IsBoundedFamily n (fun _ ↦ B) (Icc 0 T') u) :
      IsBoundedFamily n (fun _ ↦ B) K (fun s v ↦ u s v.1) :=
    family_comp (V := K) (fst ℝ ℝ (P × ℝ)) (norm_fst_le ..) (fun _ hv ↦ hv.1)
      (uniqueDiffOn_Icc hT') hK hB hu
  refine ⟨⟨hg.slice,finite_family_mono hg.jet (by omega) (fun _ _ ↦ le_rfl),
    finite_family_mono hg.curve (by omega) (fun _ _ ↦ le_rfl)⟩,family_congr (lift hr) ?_⟩
  intro x hx
  have hf' : ContDiffOn ℝ ∞ (uncurry fun s (v : ℝ × (P × ℝ)) ↦ f s (c*v.1)) (Domain K) :=
    (lift (family_rescale hT hT' hc hc₁ he hB (family_of_jet hf))).smooth
  change familyTimeRate V T' A c (fun s v ↦ f s (c*v.1)) x.1 x.2 = r x.1 (c*x.2.1)
  rw [family_timeRate_eq hT' hV hA hf' _ hx.2,rate_mul hc hT' he hx.2.1
    ((time_slice hf.smooth x.1).differentiableOn (by simp) _ (mul_mem hc he hx.2.1)),
    smul_smul,inv_mul_cancel₀ hc.ne',one_smul]

theorem family_chart_endpoint {L R ρ ρ₁ 𝔞 δ d T A c σ : ℝ} [Fact (0 < L)]
    {U : Set C(AddCircle L,StateJet × BackgroundJet)} {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,State)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾)
    {V : Set P} {b : ℝ → Background} {z z₀ g : ℝ → ℝ × P → State} {j : ℕ} {M : ℝ}
    {gs : ℝ → ℝ × (P × ℝ) → ℝ} {ls : ℝ × (P × ℝ) → ℝ}
    {gs₀ : ℝ → ℝ × P → ℝ} {ls₀ : ℝ × P → ℝ}
    (hσ : σ ∈ Icc 0 A)
    (hbg : IsBackgroundFamily L R 𝔞 δ d j M (familyParams V T A) (fun v ↦ b (c*v.1)))
    (hz : IsGraphFamily L ρ (familyParams V T A) (familyInterpolate A z g))
    (hs : ContDiffOn ℝ ∞ (uncurry (familyInterpolate A z g)) (Domain (familyParams V T A)))
    (hc : IsChartFamily L ρ₁ (familyParams V T A) (fun v ↦ b (c*v.1)) (familyInterpolate A z g) gs ls)
    (hc₀ : IsChartFamily L ρ₁ (Icc 0 T ×ˢ V) (fun τ ↦ b (c*τ.1)) z₀ gs₀ ls₀)
    (hz₀ : ∀ t ∈ Icc 0 T ×ˢ V, (familyInterpolate A z g · (t.1,t.2,σ)) = (z₀ · t)) :
    ∀ t ∈ Icc 0 T ×ˢ V, ls (t.1,t.2,σ) = ls₀ t ∧
      ∀ s, chartGeometry L (fun v ↦ b (c*v.1)) (familyInterpolate A z g) gs ls s (t.1,t.2,σ) =
        chartGeometry L (fun τ ↦ b (c*τ.1)) z₀ gs₀ ls₀ s t := by
  intro t ht
  let v : ℝ × (P × ℝ) := (t.1,t.2,σ)
  have hv : v ∈ familyParams V T A := ⟨ht.1,ht.2,hσ⟩
  have h₀ : (b (c*t.1)).IsChart L ρ₁ (fun s ↦ (familyInterpolate A z g s v).1)
      (familyInterpolate A z g 0 v).2 (gs₀ · t) (ls₀ t) := by
    have E (s : ℝ) := congrFun (hz₀ t ht) s
    simpa only [v,E] using hc₀ t ht
  have H : ((gs · v),ls v) = ((gs₀ · t),ls₀ t) :=
    (chart_slice_unique h𝔾 hbg le_rfl hz hs hv).unique (hc _ hv) h₀
  have hg : (gs · v) = (gs₀ · t) := congrArg Prod.fst H
  have hl : ls v = ls₀ t := congrArg Prod.snd H
  refine ⟨hl,fun s ↦ ?_⟩
  have E (s : ℝ) : familyInterpolate A z g s v = z₀ s t := congrFun (hz₀ t ht) s
  change chartGeometry L (fun v ↦ b (c*v.1)) (familyInterpolate A z g) gs ls s v = _
  simp only [chartGeometry,E,hg,hl,v]

theorem interpolate_family_chart {L T R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T)
    {U : Set C(AddCircle L,StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,State)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0:ℝ) 1, ∀ d, |d| ≤ c₀ → IsBackgroundPath L T R 𝔞 δ d b)
    {w : ℝ → ℝ} (hc₀ : ∀ r ≥ 1, |coreConstant w r| ≤ c₀) :
    ∃ r > 0, ∃ m₀ > 0, ∀ (N J : ℕ → ℝ), (∀ j, 0 ≤ J j) →
      ∃ M : ℕ → ℝ, (∀ j, 0 ≤ M j) ∧
      ∀ {V : Set P} {S : SettingFamily P} {X X' : StageFamily P} {G A W r₀ : ℝ} {n j : ℕ} {g : ℝ → ℝ × P → State},
      IsOpen V → Convex ℝ V → V.Nonempty → r₀ ≤ r → j+10 ≤ n → 0 < A → A ≤ S.ε^(5/4:ℝ) →
      IsSettingFamily V L T r₀ ρ₁ N b n G S → IsFamilyBase w V L r₀ ρ₁ 𝔾 b S n G A X →
      IsFamilyBase w V L r₀ ρ₁ 𝔾 b S 0 W (S.ε^(1/4:ℝ)*A) X' → X'.z = X.z+g →
      (∀ k ≤ n, JetBound k (Domain (Icc 0 S.T ×ˢ V)) (uncurry g) (J k*A) ∧
        JetBound k (Domain (Icc 0 S.T ×ˢ V)) (uncurry fun s v ↦ derivWithin (fun t ↦ g s (t,v.2)) (Icc 0 S.T) v.1) (J k*S.c*A)) →
      ∃ (gs : ℝ → (ℝ × (P × ℝ)) → ℝ) (ls : (ℝ × (P × ℝ)) → ℝ),
        let Γ := chartGeometry L (fun v ↦ b (S.c*v.1)) (familyInterpolate A X.z g) gs ls
        let γ : ℝ → (ℝ × (P × ℝ)) → ℝ³ := fun s v ↦ (Γ s v).1
        let e₁ : ℝ → (ℝ × (P × ℝ)) → ℝ³ := fun s v ↦ (Γ s v).2.1.1
        let e₂ : ℝ → (ℝ × (P × ℝ)) → ℝ³ := fun s v ↦ (Γ s v).2.1.2
        IsTubeFamily L j M m₀ (familyParams V S.T A) ls γ e₁ e₂ ∧
        IsBoundedFamily j M (familyParams V S.T A) (familyTimeRate V S.T A S.c γ) ∧
        IsBoundedFamily j M (familyParams V S.T A) (familyTimeRate V S.T A S.c e₁) ∧
        IsBoundedFamily j M (familyParams V S.T A) (familyTimeRate V S.T A S.c e₂) ∧
        (∀ τ ∈ Icc 0 S.T ×ˢ V, ls ((τ.1,τ.2,0)) = X.lam τ ∧
          ∀ s, Γ s ((τ.1,τ.2,0)) = chartGeometry L (fun t ↦ b (S.c*t.1)) X.z X.g X.lam s τ) ∧
        (∀ τ ∈ Icc 0 S.T ×ˢ V, ls ((τ.1,τ.2,A)) = X'.lam τ ∧
          ∀ s, Γ s ((τ.1,τ.2,A)) = chartGeometry L (fun t ↦ b (S.c*t.1)) X'.z X'.g X'.lam s τ) := by
  have hc₀' : 0 ≤ c₀ := (abs_nonneg _).trans (hc₀ 1 le_rfl)
  obtain ⟨r,hr,m₀,hm₀,hChart⟩ := family_chart_orders (P := ℝ × (P × ℝ)) (𝔞 := 𝔞) (c₀ := c₀) h𝔾
  choose B hB hBack using fun k ↦ stage_time_background_family (P := P) hT hb hc₀' (k+1)
  refine ⟨min r ρ,lt_min hr h𝔾.pos.1,m₀,hm₀,?_⟩
  intro N J hJ
  let U₀ (k : ℕ) := orderBound N (k+10) + 1
  let budget (k : ℕ) := B k + interpolationBound (k+9) (U₀ k) (J (k+9))
  obtain ⟨M,hM,H⟩ := hChart budget
  refine ⟨M,hM,?_⟩
  intro V S X X' G A W r₀ n j g hVo hVc hVne hr₀ hj hA hA' hS hX hX' hEq hg
  obtain ⟨p,hp⟩ := hVne
  obtain ⟨hc,hc₁,he,he₁,hRatio,_,hδ,hηe,hq₁,he₅⟩ := curve_scales (hS.member p hp)
  have hT' := (hS.member p hp).scale.2.2.1
  have hc' : 0 < S.c := hc
  have hce := (hS.member p hp).scale.2.2.2.1
  have h𝔠 := hc₀ _ hRatio
  have hA₁ := hA'.trans (he₅.trans he₁.le)
  have hη₁ := hηe.trans hq₁
  have hVK (k : ℕ) : B k ≤ budget k := by
    dsimp [budget,interpolationBound,U₀]
    linarith [orderBound_nonneg N (k+10),
      mul_nonneg (mul_nonneg (norm_nonneg (ContinuousLinearMap.lsmul ℝ ℝ (E := State)))
        (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) (k+9))) (hJ (k+9))]
  have hVI (k : ℕ) : interpolationBound (k+9) (U₀ k) (J (k+9)) ≤ budget k :=
    le_add_of_nonneg_left (hB k)
  have hBG (k : ℕ) := hBack k hVo.uniqueDiffOn hA hc hc₁ hce hδ h𝔠
  have hBn (k : ℕ) : IsBackgroundFamily L R 𝔞 |Real.log S.ε|⁻¹ (coreConstant w (S.δ/S.ε)) (k+1)
      (budget k) (familyParams V S.T A) (fun v ↦ b (S.c*v.1)) :=
    ⟨(hBG k).1.slice,finite_family_mono (hBG k).1.jet le_rfl (fun _ _ ↦ hVK k),
      finite_family_mono (hBG k).1.curve le_rfl (fun _ _ ↦ hVK k)⟩
  have hz (k : ℕ) (hk : k ≤ j) : JetBound (k+9) (Domain (Icc 0 S.T ×ˢ V)) (uncurry X.z) (U₀ k) := by
    refine (stage_family_state_bound hT hVo.uniqueDiffOn ⟨p,hp⟩ hS hX (by omega : k+9 ≤ n)).mono (add_le_add ?_ hη₁)
    unfold orderBound
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ ↦ abs_nonneg _)
  have hr (k : ℕ) (hk : k ≤ j) :
      JetBound (k+9) (Domain (Icc 0 S.T ×ˢ V)) (uncurry fun s v ↦ S.c⁻¹ • derivWithin (fun t ↦ X.z s (t,v.2)) (Icc 0 S.T) v.1) (U₀ k) :=
    (stage_family_physical_rate hT hVo.uniqueDiffOn ⟨p,hp⟩ hS hX (by omega : (k+9)+1 ≤ n)).mono (add_le_add le_rfl hη₁)
  have hI (k : ℕ) (hk : k ≤ j) :
      JetBound (k+9) (Domain (familyParams V S.T A)) (uncurry (familyInterpolate A X.z g)) (budget k) :=
    (family_interpolate_bound hT' hVo.uniqueDiffOn hA hA₁ (hz k hk) (hg (k+9) (by omega)).1).mono (hVI k)
  have hGR (k : ℕ) (hk : k ≤ j) : JetBound (k+9) (Domain (Icc 0 S.T ×ˢ V))
      (uncurry fun s v ↦ S.c⁻¹ • derivWithin (fun t ↦ g s (t,v.2)) (Icc 0 S.T) v.1) (J (k+9)*A) := by
    have H' := DefectIncrement.scale_jet (uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc hT').prod hVo.uniqueDiffOn)) (hg (k+9) (by omega)).2 S.c⁻¹
    rw [abs_of_pos (inv_pos.mpr hc'),← mul_assoc,mul_left_comm S.c⁻¹,inv_mul_cancel₀ hc'.ne',mul_one] at H'
    exact H'
  have hIR (k : ℕ) (hk : k ≤ j) :
      JetBound (k+9) (Domain (familyParams V S.T A)) (uncurry (familyTimeRate V S.T A S.c (familyInterpolate A X.z g))) (budget k) := by
    refine ((family_interpolate_bound hT' hVo.uniqueDiffOn hA hA₁ (hr k hk) (hGR k hk)).mono (hVI k)).congr ?_
    intro p hp
    exact family_interpolate_rate hT' hVo.uniqueDiffOn hA (hz k hk).smooth (hg (k+9) (by omega)).1.smooth p.1 hp.2
  have hOld : IsGraphFamily L r₀ (Icc 0 S.T ×ˢ V) X.z :=
    fun v hv ↦ (hX.base v.2 hv.2).chart.1 v.1 hv.1
  have hG' : IsGraphFamily L r₀ (Icc 0 S.T ×ˢ V) (X.z+g) :=
    hEq ▸ (fun v hv ↦ (hX'.base v.2 hv.2).chart.1 v.1 hv.1)
  have hG := family_interpolate_graph hA hOld hG' (hz j le_rfl).smooth (hg (j+9) (by omega)).1.smooth
  obtain ⟨gs,ls,hChart',hTube,hγ,he₁,he₂⟩ := H (e := (1,0)) ((convex_Icc 0 S.T).prod (hVc.prod (convex_Icc 0 A)))
    ((uniqueDiffOn_Icc hT').prod (hVo.uniqueDiffOn.prod (uniqueDiffOn_Icc hA)))
    ⟨(0,p,0),⟨le_rfl,hT'.le⟩,hp,⟨le_rfl,hA.le⟩⟩ hδ h𝔠
    (graph_small_mono hG (hr₀.trans (min_le_left _ _))) (fun k _ ↦ hBn k)
    (fun k hk ↦ family_of_jet (hI k hk))
    (fun k _ ↦ finite_family_mono (hBG k).2 le_rfl (fun _ _ ↦ hVK k))
    (fun k hk ↦ family_of_jet (hIR k hk))
  refine ⟨gs,ls,hTube,hγ,he₁,he₂,?_,?_⟩
  · apply family_chart_endpoint (b := b) (c := S.c) (z₀ := X.z) h𝔾 ⟨le_rfl,hA.le⟩ (hBn 0) (graph_small_mono hG (hr₀.trans (min_le_right _ _)))
      (hI j le_rfl).smooth hChart' (fun v hv ↦ (hX.base v.2 hv.2).chart.2 v.1 hv.1)
    intro t ht
    funext s
    simp [familyInterpolate]
  · apply family_chart_endpoint (b := b) (c := S.c) (z₀ := X'.z) h𝔾 ⟨hA.le,le_rfl⟩ (hBn 0) (graph_small_mono hG (hr₀.trans (min_le_right _ _)))
      (hI j le_rfl).smooth hChart' (fun v hv ↦ (hX'.base v.2 hv.2).chart.2 v.1 hv.1)
    intro t ht
    funext s
    simp [familyInterpolate,hEq,hA.ne']


end GPFilament.CurveStep
