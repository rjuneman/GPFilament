/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CurveStepEndpoint
public import GPFilament.Approximation.CurveStepBase
import GPFilament.Approximation.ChartForcingInputs
import GPFilament.Approximation.DefectIncrementBounds

/-! # The interpolating chart with constants fixed before the derivative order -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament.CurveStep

open ModulationTime MotionTaylor PhaseKernel ChartForcing

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem graph_physical_rate {L T r ρ₁ G A : ℝ} [Fact (0 < L)] {w : ℝ → ℝ}
    {N : ℕ → ℝ} {S : StageSetting} {b : ℝ → Background}
    {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,State)}
    {X : StageData} {n k : ℕ} (hT : 0 < T) (hS : IsStageSetting L T r ρ₁ N b n G S)
    (hX : IsStageBase w L r ρ₁ 𝔾 b S n G A X) (hk : k+1 ≤ n) :
    JetBound k (Slab S.T) (uncurry fun s t ↦ S.c⁻¹ • derivWithin (X.z s) (Icc 0 S.T) t)
      (orderBound N (k+1) + S.ε^(5/4:ℝ)*G) := by
  obtain ⟨hc,hc₁,he,_,_,_,_,_,_,_⟩ := curve_scales hS
  have hτ := hS.scale.2.2.1
  have hce := hS.scale.2.2.2.1
  let η := S.ε^(5/4:ℝ)*G
  let u (s t : ℝ) := S.u s (S.c*t)
  let d (s t : ℝ) := X.z s t - S.u s (S.c*t)
  have hη : 0 ≤ η := mul_nonneg (Real.rpow_nonneg he.le _) (zero_le_one.trans hS.logs.1)
  have hSlow := family_orderBound (finite_family_mono hS.slow hk (fun _ _ ↦ le_rfl))
  have hOld := family_rate hT hSlow
  have hRes := family_rescale hT hτ hc hc₁ hce hOld.nonneg (family_of_jet hOld)
  have hRate : IsBoundedFamily n (fun _ ↦ S.c*η) (Icc 0 S.T)
      (fun s ↦ derivWithin (d s) (Icc 0 S.T)) := by
    simpa only [η,mul_assoc] using hX.near.2
  have hNew := DefectIncrement.scale_jet (unique hτ)
    ((jet_of_family (mul_nonneg hc.le hη) hRate).of_le_order (by omega : k ≤ n)) S.c⁻¹
  have hNew' : JetBound k (Slab S.T)
      (uncurry fun s t ↦ S.c⁻¹ • derivWithin (d s) (Icc 0 S.T) t) η := by
    rw [abs_of_pos (inv_pos.mpr hc),← mul_assoc,inv_mul_cancel₀ hc.ne',one_mul] at hNew
    exact hNew
  refine ((jet_of_family hOld.nonneg hRes).add hNew' (unique hτ)).congr ?_
  intro p hp
  have H : X.z p.1 = u p.1+d p.1 := by
    funext t
    change X.z p.1 t = u p.1 t+(X.z p.1 t-u p.1 t)
    abel
  have hu := time_slice hSlow.smooth p.1
  have hu' := smooth_mul hc hce hSlow.smooth
  change S.c⁻¹ • derivWithin (X.z p.1) (Icc 0 S.T) p.2 = _
  rw [H,derivWithin_add ((time_slice (f := u) hu' p.1).differentiableOn (by simp) _ hp.2)
    ((time_slice (f := d) hX.near.1.smooth p.1).differentiableOn (by simp) _ hp.2),
    show derivWithin (u p.1) (Icc 0 S.T) p.2 = S.c • derivWithin (S.u p.1) (Icc 0 T) (S.c*p.2) from
      rate_mul hc hτ hce hp.2 (hu.differentiableOn (by simp) _ (mul_mem hc hce hp.2)),
    smul_add,smul_smul,inv_mul_cancel₀ hc.ne',one_smul]
  rfl

theorem interpolate_chart {L T R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T)
    {U : Set C(AddCircle L,StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,State)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0:ℝ) 1, ∀ d, |d| ≤ c₀ → IsBackgroundPath L T R 𝔞 δ d b)
    {w : ℝ → ℝ} (hc₀ : ∀ r ≥ 1, |coreConstant w r| ≤ c₀) :
    ∃ r > 0, ∃ m₀ > 0, ∀ (N J : ℕ → ℝ), (∀ j, 0 ≤ J j) →
      ∃ M : ℕ → ℝ, (∀ j, 0 ≤ M j) ∧
      ∀ {S : StageSetting} {X X' : StageData} {G A W r₀ : ℝ} {n j : ℕ} {g : ℝ → ℝ → State},
      r₀ ≤ r → j+10 ≤ n → 0 < A → A ≤ S.ε^(5/4:ℝ) →
      IsStageSetting L T r₀ ρ₁ N b n G S → IsStageBase w L r₀ ρ₁ 𝔾 b S n G A X →
      IsStageBase w L r₀ ρ₁ 𝔾 b S 0 W (S.ε^(1/4:ℝ)*A) X' → X'.z = X.z+g →
      (∀ k ≤ n, JetBound k (Slab S.T) (uncurry g) (J k*A) ∧
        JetBound k (Slab S.T) (uncurry fun s ↦ derivWithin (g s) (Icc 0 S.T)) (J k*S.c*A)) →
      ∃ (gs : ℝ → Parameter → ℝ) (ls : Parameter → ℝ),
        let Γ := chartGeometry L (fun v ↦ b (S.c*v.1)) (interpolate A X.z g) gs ls
        let γ : ℝ → Parameter → ℝ³ := fun s v ↦ (Γ s v).1
        let e₁ : ℝ → Parameter → ℝ³ := fun s v ↦ (Γ s v).2.1.1
        let e₂ : ℝ → Parameter → ℝ³ := fun s v ↦ (Γ s v).2.1.2
        IsTubeFamily L j M m₀ (params S.T A) ls γ e₁ e₂ ∧
        IsBoundedFamily j M (params S.T A) (timeRate S.T A S.c γ) ∧
        IsBoundedFamily j M (params S.T A) (timeRate S.T A S.c e₁) ∧
        IsBoundedFamily j M (params S.T A) (timeRate S.T A S.c e₂) ∧
        (∀ τ ∈ Icc 0 S.T, ls (endpoint 0 τ) = X.lam τ ∧
          ∀ s, Γ s (endpoint 0 τ) = chartGeometry L (fun t ↦ b (S.c*t)) X.z X.g X.lam s τ) ∧
        (∀ τ ∈ Icc 0 S.T, ls (endpoint A τ) = X'.lam τ ∧
          ∀ s, Γ s (endpoint A τ) = chartGeometry L (fun t ↦ b (S.c*t)) X'.z X'.g X'.lam s τ) := by
  have hc₀' : 0 ≤ c₀ := (abs_nonneg _).trans (hc₀ 1 le_rfl)
  obtain ⟨r,hr,m₀,hm₀,hChart⟩ := chart_all_orders (𝔞 := 𝔞) (c₀ := c₀) h𝔾
  choose B hB hBack using fun k ↦ stage_time_background hT hb hc₀' (k+1)
  refine ⟨min r ρ,lt_min hr h𝔾.pos.1,m₀,hm₀,?_⟩
  intro N J hJ
  let U₀ (k : ℕ) := orderBound N (k+10) + 1
  let V (k : ℕ) := B k + interpolationBound (k+9) (U₀ k) (J (k+9))
  obtain ⟨M,hM,H⟩ := hChart V
  refine ⟨M,hM,?_⟩
  intro S X X' G A W r₀ n j g hr₀ hj hA hA' hS hX hX' hEq hg
  obtain ⟨hc,hc₁,he,he₁,hRatio,_,hδ,hηe,hq₁,he₅⟩ := curve_scales hS
  have hT' := hS.scale.2.2.1
  have hce := hS.scale.2.2.2.1
  have h𝔠 := hc₀ _ hRatio
  have hA₁ := hA'.trans (he₅.trans he₁.le)
  have hη₁ := hηe.trans hq₁
  have hVK (k : ℕ) : B k ≤ V k := by
    dsimp [V,interpolationBound,U₀]
    linarith [orderBound_nonneg N (k+10),
      mul_nonneg (mul_nonneg (norm_nonneg (ContinuousLinearMap.lsmul ℝ ℝ (E := State)))
        (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) (k+9))) (hJ (k+9))]
  have hVI (k : ℕ) : interpolationBound (k+9) (U₀ k) (J (k+9)) ≤ V k :=
    le_add_of_nonneg_left (hB k)
  have hBG (k : ℕ) := hBack k hA hc hc₁ hce hδ h𝔠
  have hBn (k : ℕ) : IsBackgroundFamily L R 𝔞 |Real.log S.ε|⁻¹ (coreConstant w (S.δ/S.ε)) (k+1)
      (V k) (params S.T A) (fun v ↦ b (S.c*v.1)) :=
    ⟨(hBG k).1.slice,finite_family_mono (hBG k).1.jet le_rfl (fun _ _ ↦ hVK k),
      finite_family_mono (hBG k).1.curve le_rfl (fun _ _ ↦ hVK k)⟩
  have hz (k : ℕ) (hk : k ≤ j) : JetBound (k+9) (Slab S.T) (uncurry X.z) (U₀ k) := by
    refine (state_bound hT hS hX (by omega : k+9 ≤ n)).mono (add_le_add ?_ hη₁)
    unfold orderBound
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ ↦ abs_nonneg _)
  have hr (k : ℕ) (hk : k ≤ j) :
      JetBound (k+9) (Slab S.T) (uncurry fun s t ↦ S.c⁻¹ • derivWithin (X.z s) (Icc 0 S.T) t) (U₀ k) :=
    (graph_physical_rate hT hS hX (by omega : (k+9)+1 ≤ n)).mono (add_le_add le_rfl hη₁)
  have hI (k : ℕ) (hk : k ≤ j) :
      JetBound (k+9) (Domain (params S.T A)) (uncurry (interpolate A X.z g)) (V k) :=
    (interpolate_bound hT' hA hA₁ (hz k hk) (hg (k+9) (by omega)).1).mono (hVI k)
  have hGR (k : ℕ) (hk : k ≤ j) : JetBound (k+9) (Slab S.T)
      (uncurry fun s t ↦ S.c⁻¹ • derivWithin (g s) (Icc 0 S.T) t) (J (k+9)*A) := by
    have H' := DefectIncrement.scale_jet (unique hT') (hg (k+9) (by omega)).2 S.c⁻¹
    rw [abs_of_pos (inv_pos.mpr hc),← mul_assoc,mul_left_comm S.c⁻¹,inv_mul_cancel₀ hc.ne',mul_one] at H'
    exact H'
  have hIR (k : ℕ) (hk : k ≤ j) :
      JetBound (k+9) (Domain (params S.T A)) (uncurry (timeRate S.T A S.c (interpolate A X.z g))) (V k) := by
    refine ((interpolate_bound hT' hA hA₁ (hr k hk) (hGR k hk)).mono (hVI k)).congr ?_
    intro p hp
    exact interpolate_rate hT' hA (hz k hk).smooth (hg (k+9) (by omega)).1.smooth p.1 hp.2
  have hG' : IsGraphFamily L r₀ (Icc 0 S.T) (X.z+g) := hEq ▸ hX'.chart.1
  have hG := interpolate_graph hA hX.chart.1 hG' (hz j le_rfl).smooth (hg (j+9) (by omega)).1.smooth
  obtain ⟨gs,ls,hChart',hTube,hγ,he₁,he₂⟩ := H hT' hA hδ h𝔠
    (graph_small_mono hG (hr₀.trans (min_le_left _ _))) (fun k _ ↦ hBn k)
    (fun k hk ↦ family_of_jet (hI k hk))
    (fun k _ ↦ finite_family_mono (hBG k).2 le_rfl (fun _ _ ↦ hVK k))
    (fun k hk ↦ family_of_jet (hIR k hk))
  refine ⟨gs,ls,hTube,hγ,he₁,he₂,?_,?_⟩
  · apply chart_endpoint (b := b) (c := S.c) h𝔾 ⟨le_rfl,hA.le⟩ (hBn 0) (graph_small_mono hG (hr₀.trans (min_le_right _ _)))
      (hI j le_rfl).smooth hChart' hX.chart.2
    intro t ht
    funext s
    simp [interpolate]
  · apply chart_endpoint (b := b) (c := S.c) h𝔾 ⟨hA.le,le_rfl⟩ (hBn 0) (graph_small_mono hG (hr₀.trans (min_le_right _ _)))
      (hI j le_rfl).smooth hChart' hX'.chart.2
    intro t ht
    funext s
    simp [interpolate,hEq,hA.ne']

end GPFilament.CurveStep
