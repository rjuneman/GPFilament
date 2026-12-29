/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.TubeStep
public import GPFilament.Approximation.ChartForcingInputs

/-! # Comparison of the chart curves used by the outer wave estimate -/

@[expose] public noncomputable section

open Set Metric Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.Cycle

open CurveStep ChartForcing ModulationTime MotionTaylor PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "State" => ℝ² × ℝ

def physicalRate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T c : ℝ) (u : ℝ → ℝ → E) (s t : ℝ) : E :=
  c⁻¹ • derivWithin (u s) (Icc 0 T) t

theorem physicalRate_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T c : ℝ} {u : ℝ → ℝ → E} {s t : ℝ} :
    physicalRate T c u s t = c⁻¹ • fderivWithin ℝ (u s) (Icc 0 T) t 1 := by
  rw [physicalRate,← fderivWithin_derivWithin]

theorem physicalRate_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T c : ℝ) (u : ℝ → ℝ → E) :
    physicalRate T c u = fun s t ↦ c⁻¹ • fderivWithin ℝ (u s) (Icc 0 T) t 1 :=
  funext fun _ ↦ funext fun _ ↦ physicalRate_eq

theorem physicalRate_map {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T c t : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T)
    {u : ℝ → ℝ → E} (hu : ContDiffOn ℝ ∞ (uncurry u) (Slab T)) (s : ℝ) (P : E →L[ℝ] F) :
    physicalRate T c (fun s t ↦ P (u s t)) s t = P (physicalRate T c u s t) := by
  have H := ((time_slice hu s).differentiableOn (by simp) _ ht).hasDerivWithinAt
  have hD := (P.hasFDerivAt.comp_hasDerivWithinAt t H).derivWithin (uniqueDiffOn_Icc hT t ht)
  change c⁻¹ • derivWithin (P ∘ u s) (Icc 0 T) t = P (c⁻¹ • derivWithin (u s) (Icc 0 T) t)
  rw [hD,map_smul]

theorem chart_equality {L R ρ ρ₁ 𝔞 δ d T r B : ℝ} [Fact (0 < L)]
    {U : Set C(AddCircle L,StateJet × BackgroundJet)} {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,State)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background} {u : ℝ → ℝ → State} {k : ℕ}
    (hB : IsBackgroundFamily L R 𝔞 δ d k B (Icc 0 T) b) (hr : r ≤ ρ)
    (hu : IsGraphFamily L r (Icc 0 T) u) (hs : ContDiffOn ℝ ∞ (uncurry u) (Slab T))
    {g g' : ℝ → ℝ → ℝ} {lam lam' : ℝ → ℝ}
    (h₁ : IsChartFamily L ρ₁ (Icc 0 T) b u g lam)
    (h₂ : IsChartFamily L ρ₁ (Icc 0 T) b u g' lam') :
    ∀ t ∈ Icc 0 T, lam t = lam' t ∧
      ∀ s, chartGeometry L b u g lam s t = chartGeometry L b u g' lam' s t := by
  intro t ht
  have H : ((g · t),lam t) = ((g' · t),lam' t) :=
    (chart_slice_unique h𝔾 hB hr hu hs ht).unique (h₁ t ht) (h₂ t ht)
  exact ⟨congrArg Prod.snd H,fun s ↦ by
    have hg : (g · t) = (g' · t) := congrArg Prod.fst H
    have hl : lam t = lam' t := congrArg Prod.snd H
    simp only [chartGeometry,hg,hl]⟩

theorem chart_rate_congr {T c : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F H : ℝ → ℝ → E} (he : ∀ t ∈ Icc 0 T, ∀ s, F s t = H s t) :
    ∀ s t, t ∈ Icc 0 T → physicalRate T c F s t = physicalRate T c H s t := by
  intro s t ht
  unfold physicalRate
  rw [derivWithin_congr (fun t ht ↦ he t ht s) (he t ht s)]

theorem unturned_chart_controls {L R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)]
    {U : Set C(AddCircle L,StateJet × BackgroundJet)} {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,State)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) :
    ∃ r > 0, ∃ m₀ > 0, ∀ N : ℕ → ℝ, ∃ M : ℕ → ℝ, (∀ j, 0 ≤ M j) ∧
      ∀ {T c δ d : ℝ} {b : ℝ → Background} {u : ℝ → ℝ → State} {g : ℝ → ℝ → ℝ} {lam : ℝ → ℝ}
        {n : ℕ}, 0 < T → δ ∈ Icc 0 1 → |d| ≤ c₀ →
        IsGraphFamily L r (Icc 0 T) u → IsChartFamily L ρ₁ (Icc 0 T) b u g lam →
        (∀ j ≤ n, IsBackgroundFamily L R 𝔞 δ d (j+1) (N j) (Icc 0 T) b) →
        (∀ j ≤ n, IsBoundedFamily (j+9) (fun _ ↦ N j) (Icc 0 T) u) →
        let G := chartGeometry L b u g lam
        let γ (s t : ℝ) := (G s t).1
        let e₁ (s t : ℝ) := (G s t).2.1.1
        let e₂ (s t : ℝ) := (G s t).2.1.2
        let rates (j : ℕ) := IsBoundedFamily (j+1) (fun _ ↦ N j) (Icc 0 T)
          (physicalRate T c fun s t ↦ (backgroundJet (b t) δ d s,(b t).c s)) ∧
          IsBoundedFamily (j+9) (fun _ ↦ N j) (Icc 0 T) (physicalRate T c u)
        IsTubeFamily L n M m₀ (Icc 0 T) lam γ e₁ e₂ ∧
        ((∀ j ≤ n, rates j) → IsBoundedFamily n M (Icc 0 T) (physicalRate T c γ) ∧
          IsBoundedFamily n M (Icc 0 T) (physicalRate T c e₁) ∧
          IsBoundedFamily n M (Icc 0 T) (physicalRate T c e₂)) ∧
        ∀ {η : ℝ} {h : ℝ → ℝ → State} {g' : ℝ → ℝ → ℝ} {lam' : ℝ → ℝ},
          0 ≤ η → η ≤ 1 → IsGraphFamily L r (Icc 0 T) (u+h) →
          IsChartFamily L ρ₁ (Icc 0 T) b (u+h) g' lam' →
          IsBoundedFamily (n+9) (fun _ ↦ η) (Icc 0 T) h →
          let D := (fun s t ↦ (chartGeometry L b (u+h) g' lam' s t).1) - γ
          IsBoundedFamily n (fun j ↦ M j*η) (Icc 0 T) D ∧
          ((∀ j ≤ n, rates j) →
            IsBoundedFamily (n+9) (fun _ ↦ η) (Icc 0 T) (physicalRate T c h) →
            IsBoundedFamily n (fun j ↦ M j*η) (Icc 0 T) (physicalRate T c D)) := by
  obtain ⟨r,hr,hrρ,m₀,hm₀,hChart⟩ := chart_family (P := ℝ) (𝔞 := 𝔞) (c₀ := c₀) h𝔾
  refine ⟨r,hr,m₀,hm₀,?_⟩
  intro N
  choose C hC using fun j ↦ hChart j (N j)
  let M (j : ℕ) := max 0 (C j)
  refine ⟨M,fun j ↦ le_max_left _ _,?_⟩
  intro T c δ d b u g lam n hT hδ hd hu hc hb hU G γ e₁ e₂ rates
  have hK := uniqueDiffOn_Icc hT
  have hZ := unique hT
  have hConv := convex_Icc (𝕜 := ℝ) (0:ℝ) T
  have H (j : ℕ) (hj : j ≤ n) := hC j hδ hd hConv hK (hb j hj) hu (hU j hj)
  have hall (j : ℕ) (hj : j ≤ n) :
      IsTubeFamily L j (fun _ ↦ M j) m₀ (Icc 0 T) lam γ e₁ e₂ ∧
      (rates j → IsBoundedFamily j (fun _ ↦ M j) (Icc 0 T) (physicalRate T c γ) ∧
        IsBoundedFamily j (fun _ ↦ M j) (Icc 0 T) (physicalRate T c e₁) ∧
        IsBoundedFamily j (fun _ ↦ M j) (Icc 0 T) (physicalRate T c e₂)) := by
    obtain ⟨g₀,l₀,hc₀,hTub,hGeo,hRate,_⟩ := H j hj
    have he := chart_equality h𝔾 (hb j hj) hrρ hu (hU j hj).smooth hc₀ hc
    have hγ : ∀ s t, t ∈ Icc 0 T → (chartGeometry L b u g₀ l₀ s t).1 = γ s t :=
      fun s t ht ↦ congrArg Prod.fst ((he t ht).2 s)
    have h₁ : ∀ s t, t ∈ Icc 0 T → (chartGeometry L b u g₀ l₀ s t).2.1.1 = e₁ s t :=
      fun s t ht ↦ congrArg (fun p : ChartMotion.GeometryValue ↦ p.2.1.1) ((he t ht).2 s)
    have h₂ : ∀ s t, t ∈ Icc 0 T → (chartGeometry L b u g₀ l₀ s t).2.1.2 = e₂ s t :=
      fun s t ht ↦ congrArg (fun p : ChartMotion.GeometryValue ↦ p.2.1.2) ((he t ht).2 s)
    have bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F F' : ℝ → ℝ → E}
        (hF : IsBoundedFamily j (fun _ ↦ C j) (Icc 0 T) F)
        (hE : ∀ s t, t ∈ Icc 0 T → F s t = F' s t) :
        IsBoundedFamily j (fun _ ↦ M j) (Icc 0 T) F' :=
      family_congr (finite_family_mono hF le_rfl (fun _ _ ↦ le_max_right _ _)) (fun p hp ↦ (hE p.1 p.2 hp.2).symm)
    refine ⟨⟨?_,?_,?_,bound hTub.curve hγ,bound hTub.fst h₁,bound hTub.snd h₂⟩,?_⟩
    · intro t ht
      simpa only [funext fun s ↦ hγ s t ht,funext fun s ↦ h₁ s t ht,
        funext fun s ↦ h₂ s t ht,(he t ht).1] using hTub.framed t ht
    · intro t ht
      simpa only [funext fun s ↦ hγ s t ht,funext fun s ↦ h₁ s t ht,
        funext fun s ↦ h₂ s t ht] using hTub.periodic t ht
    · intro t ht s v hv
      rw [← hγ (s+v) t ht,← hγ s t ht]
      exact hTub.chord t ht s v hv
    · intro hIn
      have hh := hRate c⁻¹ 1 (by simpa only [rates,physicalRate_def] using hIn)
      have hh' : IsBoundedFamily j (fun _ ↦ M j) (Icc 0 T)
          (physicalRate T c (chartGeometry L b u g₀ l₀)) :=
        family_congr (finite_family_mono hh le_rfl (fun _ _ ↦ le_max_right _ _)) (by intro p hp; exact physicalRate_eq)
      have hB := jet_of_family (show 0 ≤ M j from le_max_left _ _) hh'
      let P₀ := fst ℝ ℝ³ ((ℝ³ × ℝ³) × ℝ)
      let P₁ := (fst ℝ ℝ³ ℝ³).comp ((fst ℝ (ℝ³ × ℝ³) ℝ).comp (snd ℝ ℝ³ ((ℝ³ × ℝ³) × ℝ)))
      let P₂ := (snd ℝ ℝ³ ℝ³).comp ((fst ℝ (ℝ³ × ℝ³) ℝ).comp (snd ℝ ℝ³ ((ℝ³ × ℝ³) × ℝ)))
      refine ⟨family_congr (ChartMotion.family_clm_fst hZ hB) ?_,
        family_congr (ChartMotion.family_clm_snd_fst_fst hZ hB) ?_,
        family_congr (ChartMotion.family_clm_snd_fst_snd hZ hB) ?_⟩
      · intro p hp
        change physicalRate T c γ p.1 p.2 = P₀ (physicalRate T c _ p.1 p.2)
        rw [← chart_rate_congr (fun t ht s ↦ hγ s t ht) p.1 p.2 hp.2]
        exact physicalRate_map hT hp.2 hGeo.smooth p.1 P₀
      · intro p hp
        change physicalRate T c e₁ p.1 p.2 = P₁ (physicalRate T c _ p.1 p.2)
        rw [← chart_rate_congr (fun t ht s ↦ h₁ s t ht) p.1 p.2 hp.2]
        exact physicalRate_map hT hp.2 hGeo.smooth p.1 P₁
      · intro p hp
        change physicalRate T c e₂ p.1 p.2 = P₂ (physicalRate T c _ p.1 p.2)
        rw [← chart_rate_congr (fun t ht s ↦ h₂ s t ht) p.1 p.2 hp.2]
        exact physicalRate_map hT hp.2 hGeo.smooth p.1 P₂
  have hTop := (hall n le_rfl).1
  refine ⟨⟨hTop.framed,hTop.periodic,hTop.chord,
    orderwise_family (fun j hj ↦ (hall j hj).1.curve),
    orderwise_family (fun j hj ↦ (hall j hj).1.fst),
    orderwise_family (fun j hj ↦ (hall j hj).1.snd)⟩,
    fun h ↦ ⟨orderwise_family fun j hj ↦ ((hall j hj).2 (h j hj)).1,
      orderwise_family fun j hj ↦ ((hall j hj).2 (h j hj)).2.1,
      orderwise_family fun j hj ↦ ((hall j hj).2 (h j hj)).2.2⟩,?_⟩
  intro η h g' lam' hη hη₁ hh hch hH D
  have result (j : ℕ) (hj : j ≤ n) :
      IsBoundedFamily j (fun _ ↦ M j*η) (Icc 0 T) D ∧
      (rates j → IsBoundedFamily (j+9) (fun _ ↦ η) (Icc 0 T) (physicalRate T c h) →
        IsBoundedFamily j (fun _ ↦ M j*η) (Icc 0 T) (physicalRate T c D)) := by
    obtain ⟨g₀,l₀,hc₀,_,_,_,hInc⟩ := H j hj
    have he := chart_equality h𝔾 (hb j hj) hrρ hu (hU j hj).smooth hc₀ hc
    let D₀ := chartGeometry L b (u+h) g' lam' - chartGeometry L b u g₀ l₀
    let E (s t : ℝ) := (D₀ s t).1
    have hE (t : ℝ) (ht : t ∈ Icc 0 T) (s : ℝ) : E s t = D s t := by
      change _ - (chartGeometry L b u g₀ l₀ s t).1 = _ - γ s t
      rw [(he t ht).2 s]
    have hBound := hInc hη hη₁ hh (finite_family_mono hH (by omega) (fun _ _ ↦ le_rfl)) hch
    have hCη : C j*η ≤ M j*η := mul_le_mul_of_nonneg_right (le_max_right _ _) hη
    have hMη : 0 ≤ M j*η := mul_nonneg (le_max_left _ _) hη
    have hD₀ : IsBoundedFamily j (fun _ ↦ M j*η) (Icc 0 T) D₀ := finite_family_mono hBound.1 le_rfl (fun _ _ ↦ hCη)
    refine ⟨family_congr (ChartMotion.family_clm_fst hZ (jet_of_family hMη hD₀))
      (fun p hp ↦ (hE p.2 hp.2 p.1).symm),?_⟩
    intro hQ hR
    have hD₁ : IsBoundedFamily j (fun _ ↦ M j*η) (Icc 0 T) (physicalRate T c D₀) :=
      family_congr (finite_family_mono (hBound.2 c⁻¹ 1 (by simpa only [rates,physicalRate_def] using hQ)
        (by simpa only [physicalRate_def] using hR)) le_rfl (fun _ _ ↦ hCη))
        (by intro p hp; exact physicalRate_eq)
    refine family_congr (ChartMotion.family_clm_fst hZ (jet_of_family hMη hD₁)) (fun p hp ↦ ?_)
    change physicalRate T c D p.1 p.2 = fst ℝ ℝ³ ((ℝ³ × ℝ³) × ℝ) (physicalRate T c D₀ p.1 p.2)
    rw [← chart_rate_congr hE p.1 p.2 hp.2]
    exact physicalRate_map (c := c) hT hp.2 hD₀.smooth p.1 (fst ℝ ℝ³ ((ℝ³ × ℝ³) × ℝ))
  exact ⟨orderwise_family (fun j hj ↦ (result j hj).1),
    fun hQ hR ↦ orderwise_family (fun j hj ↦ (result j hj).2 (hQ j hj)
      (finite_family_mono hR (by omega) (fun _ _ ↦ le_rfl)))⟩

end GPFilament.Cycle
