/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CurveStepFamilyGeometry
import GPFilament.Approximation.CycleChart
import GPFilament.Approximation.ChartMotion
import GPFilament.Approximation.MotionTaylorState
import GPFilament.Approximation.DefectIncrementBounds
public import GPFilament.Approximation.ChartForcingInputs

/-! # Comparison of the chart curves used by the outer wave estimate -/

@[expose] public noncomputable section

open Set Metric Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.CycleFamily

open CurveStep ChartForcing ModulationTime MotionTaylor PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "State" => ℝ² × ℝ

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem directional_rate_congr {F E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set F} {c : ℝ} {e : F} {f g : ℝ → F → E}
    (h : ∀ t ∈ K, ∀ s, f s t = g s t) (s : ℝ) (t : F) (ht : t ∈ K) :
    familyDirectionalRate K c e f s t = familyDirectionalRate K c e g s t := by
  unfold familyDirectionalRate
  rw [fderivWithin_congr (fun t ht ↦ h t ht s) (h t ht s)]

theorem directional_rate_map {F E E' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {K : Set F} {c : ℝ} {e : F} {f : ℝ → F → E}
    (hK : UniqueDiffOn ℝ K) {t : F} (ht : t ∈ K)
    (hf : ContDiffOn ℝ ∞ (uncurry f) (Domain K)) (s : ℝ) (D : E →L[ℝ] E') :
    familyDirectionalRate K c e (fun s t ↦ D (f s t)) s t =
      D (familyDirectionalRate K c e f s t) := by
  have H : ContDiffOn ℝ ∞ (f s) K :=
    hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ hz ↦ ⟨mem_univ _,hz⟩)
  change c⁻¹ • fderivWithin ℝ (D ∘ f s) K t e = D (c⁻¹ • fderivWithin ℝ (f s) K t e)
  rw [D.fderivWithin_comp_left ((H t ht).differentiableWithinAt (by simp)) (hK t ht),
    ContinuousLinearMap.comp_apply,map_smul]

set_option maxHeartbeats 1500000 in
theorem unturned_family_chart_controls {L R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)]
    {U : Set C(AddCircle L,StateJet × BackgroundJet)} {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,State)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) :
    ∃ r > 0, ∃ m₀ > 0, ∀ N : ℕ → ℝ, ∃ M : ℕ → ℝ, (∀ j, 0 ≤ M j) ∧
      ∀ {c δ d : ℝ} {K : Set P} {e : P} {b : P → Background} {u : ℝ → P → State} {g : ℝ → P → ℝ} {lam : P → ℝ}
        {n : ℕ}, Convex ℝ K → UniqueDiffOn ℝ K → δ ∈ Icc 0 1 → |d| ≤ c₀ →
        IsGraphFamily L r K u → IsChartFamily L ρ₁ K b u g lam →
        (∀ j ≤ n, IsBackgroundFamily L R 𝔞 δ d (j+1) (N j) K b) →
        (∀ j ≤ n, IsBoundedFamily (j+9) (fun _ ↦ N j) K u) →
        let G := chartGeometry L b u g lam
        let γ (s : ℝ) (t : P) := (G s t).1
        let e₁ (s : ℝ) (t : P) := (G s t).2.1.1
        let e₂ (s : ℝ) (t : P) := (G s t).2.1.2
        let rates (j : ℕ) := IsBoundedFamily (j+1) (fun _ ↦ N j) K
          (familyDirectionalRate K c e fun s t ↦ (backgroundJet (b t) δ d s,(b t).c s)) ∧
          IsBoundedFamily (j+9) (fun _ ↦ N j) K (familyDirectionalRate K c e u)
        IsTubeFamily L n M m₀ K lam γ e₁ e₂ ∧
        ((∀ j ≤ n, rates j) → IsBoundedFamily n M K (familyDirectionalRate K c e γ) ∧
          IsBoundedFamily n M K (familyDirectionalRate K c e e₁) ∧
          IsBoundedFamily n M K (familyDirectionalRate K c e e₂)) ∧
        ∀ {η : ℝ} {h : ℝ → P → State} {g' : ℝ → P → ℝ} {lam' : P → ℝ},
          0 ≤ η → η ≤ 1 → IsGraphFamily L r K (u+h) →
          IsChartFamily L ρ₁ K b (u+h) g' lam' →
          IsBoundedFamily (n+9) (fun _ ↦ η) K h →
          let D := (fun s t ↦ (chartGeometry L b (u+h) g' lam' s t).1) - γ
          IsBoundedFamily n (fun j ↦ M j*η) K D ∧
          ((∀ j ≤ n, rates j) →
            IsBoundedFamily (n+9) (fun _ ↦ η) K (familyDirectionalRate K c e h) →
            IsBoundedFamily n (fun j ↦ M j*η) K (familyDirectionalRate K c e D)) := by
  obtain ⟨r,hr,hrρ,m₀,hm₀,hChart⟩ := chart_family (P := P) (𝔞 := 𝔞) (c₀ := c₀) h𝔾
  refine ⟨r,hr,m₀,hm₀,?_⟩
  intro N
  choose C hC using fun j ↦ hChart j (N j)
  let M (j : ℕ) := max 0 (C j)
  refine ⟨M,fun j ↦ le_max_left _ _,?_⟩
  intro c δ d K e b u g lam n hConv hK hδ hd hu hc hb hU G γ e₁ e₂ rates
  have hZ : UniqueDiffOn ℝ (Domain K) := uniqueDiffOn_univ.prod hK
  have H (j : ℕ) (hj : j ≤ n) := hC j hδ hd hConv hK (hb j hj) hu (hU j hj)
  have hall (j : ℕ) (hj : j ≤ n) :
      IsTubeFamily L j (fun _ ↦ M j) m₀ K lam γ e₁ e₂ ∧
      (rates j → IsBoundedFamily j (fun _ ↦ M j) K (familyDirectionalRate K c e γ) ∧
        IsBoundedFamily j (fun _ ↦ M j) K (familyDirectionalRate K c e e₁) ∧
        IsBoundedFamily j (fun _ ↦ M j) K (familyDirectionalRate K c e e₂)) := by
    obtain ⟨g₀,l₀,hc₀,hTub,hGeo,hRate,_⟩ := H j hj
    have he (t : P) (ht : t ∈ K) : l₀ t = lam t ∧ ∀ s, chartGeometry L b u g₀ l₀ s t = G s t := by
      have eq : ((g₀ · t),l₀ t) = ((g · t),lam t) :=
        (chart_slice_unique h𝔾 (hb j hj) hrρ hu (hU j hj).smooth ht).unique
          (y₁ := ((g₀ · t),l₀ t)) (y₂ := ((g · t),lam t)) (hc₀ t ht) (hc t ht)
      have hg : (g₀ · t) = (g · t) := congrArg Prod.fst eq
      have hl : l₀ t = lam t := congrArg Prod.snd eq
      exact show l₀ t = lam t ∧ ∀ s, chartGeometry L b u g₀ l₀ s t = G s t from
        ⟨hl,fun s ↦ by simp only [G,chartGeometry,hg,hl]⟩
    have hγ : ∀ s t, t ∈ K → (chartGeometry L b u g₀ l₀ s t).1 = γ s t :=
      fun s t ht ↦ congrArg Prod.fst ((he t ht).2 s)
    have h₁ : ∀ s t, t ∈ K → (chartGeometry L b u g₀ l₀ s t).2.1.1 = e₁ s t :=
      fun s t ht ↦ congrArg (fun p : ChartMotion.GeometryValue ↦ p.2.1.1) ((he t ht).2 s)
    have h₂ : ∀ s t, t ∈ K → (chartGeometry L b u g₀ l₀ s t).2.1.2 = e₂ s t :=
      fun s t ht ↦ congrArg (fun p : ChartMotion.GeometryValue ↦ p.2.1.2) ((he t ht).2 s)
    have bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F F' : ℝ → P → E}
        (hF : IsBoundedFamily j (fun _ ↦ C j) K F)
        (hE : ∀ s t, t ∈ K → F s t = F' s t) :
        IsBoundedFamily j (fun _ ↦ M j) K F' :=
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
      have hh := hRate c⁻¹ e hIn
      have hh' : IsBoundedFamily j (fun _ ↦ M j) K
          (familyDirectionalRate K c e (chartGeometry L b u g₀ l₀)) :=
        finite_family_mono hh le_rfl (fun _ _ ↦ le_max_right _ _)
      have hB := jet_of_family (show 0 ≤ M j from le_max_left _ _) hh'
      let P₀ := fst ℝ ℝ³ ((ℝ³ × ℝ³) × ℝ)
      let P₁ := (fst ℝ ℝ³ ℝ³).comp ((fst ℝ (ℝ³ × ℝ³) ℝ).comp (snd ℝ ℝ³ ((ℝ³ × ℝ³) × ℝ)))
      let P₂ := (snd ℝ ℝ³ ℝ³).comp ((fst ℝ (ℝ³ × ℝ³) ℝ).comp (snd ℝ ℝ³ ((ℝ³ × ℝ³) × ℝ)))
      refine ⟨family_congr (ChartMotion.family_clm_fst hZ hB) ?_,
        family_congr (ChartMotion.family_clm_snd_fst_fst hZ hB) ?_,
        family_congr (ChartMotion.family_clm_snd_fst_snd hZ hB) ?_⟩
      · intro p hp
        change familyDirectionalRate K c e γ p.1 p.2 = P₀ (familyDirectionalRate K c e _ p.1 p.2)
        rw [← directional_rate_congr (fun t ht s ↦ hγ s t ht) p.1 p.2 hp.2]
        exact directional_rate_map hK hp.2 hGeo.smooth p.1 P₀
      · intro p hp
        change familyDirectionalRate K c e e₁ p.1 p.2 = P₁ (familyDirectionalRate K c e _ p.1 p.2)
        rw [← directional_rate_congr (fun t ht s ↦ h₁ s t ht) p.1 p.2 hp.2]
        exact directional_rate_map hK hp.2 hGeo.smooth p.1 P₁
      · intro p hp
        change familyDirectionalRate K c e e₂ p.1 p.2 = P₂ (familyDirectionalRate K c e _ p.1 p.2)
        rw [← directional_rate_congr (fun t ht s ↦ h₂ s t ht) p.1 p.2 hp.2]
        exact directional_rate_map hK hp.2 hGeo.smooth p.1 P₂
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
      IsBoundedFamily j (fun _ ↦ M j*η) K D ∧
      (rates j → IsBoundedFamily (j+9) (fun _ ↦ η) K (familyDirectionalRate K c e h) →
        IsBoundedFamily j (fun _ ↦ M j*η) K (familyDirectionalRate K c e D)) := by
    obtain ⟨g₀,l₀,hc₀,_,_,_,hInc⟩ := H j hj
    have he (t : P) (ht : t ∈ K) : l₀ t = lam t ∧ ∀ s, chartGeometry L b u g₀ l₀ s t = G s t := by
      have eq : ((g₀ · t),l₀ t) = ((g · t),lam t) :=
        (chart_slice_unique h𝔾 (hb j hj) hrρ hu (hU j hj).smooth ht).unique
          (y₁ := ((g₀ · t),l₀ t)) (y₂ := ((g · t),lam t)) (hc₀ t ht) (hc t ht)
      have hg : (g₀ · t) = (g · t) := congrArg Prod.fst eq
      have hl : l₀ t = lam t := congrArg Prod.snd eq
      exact show l₀ t = lam t ∧ ∀ s, chartGeometry L b u g₀ l₀ s t = G s t from
        ⟨hl,fun s ↦ by simp only [G,chartGeometry,hg,hl]⟩
    let D₀ := chartGeometry L b (u+h) g' lam' - chartGeometry L b u g₀ l₀
    let E (s : ℝ) (t : P) := (D₀ s t).1
    have hE (t : P) (ht : t ∈ K) (s : ℝ) : E s t = D s t := by
      change _ - (chartGeometry L b u g₀ l₀ s t).1 = _ - γ s t
      rw [(he t ht).2 s]
    have hBound := hInc hη hη₁ hh (finite_family_mono hH (by omega) (fun _ _ ↦ le_rfl)) hch
    have hCη : C j*η ≤ M j*η := mul_le_mul_of_nonneg_right (le_max_right _ _) hη
    have hMη : 0 ≤ M j*η := mul_nonneg (le_max_left _ _) hη
    have hD₀ : IsBoundedFamily j (fun _ ↦ M j*η) K D₀ := finite_family_mono hBound.1 le_rfl (fun _ _ ↦ hCη)
    refine ⟨family_congr (ChartMotion.family_clm_fst hZ (jet_of_family hMη hD₀))
      (fun p hp ↦ (hE p.2 hp.2 p.1).symm),?_⟩
    intro hQ hR
    have hD₁ : IsBoundedFamily j (fun _ ↦ M j*η) K (familyDirectionalRate K c e D₀) :=
      finite_family_mono (hBound.2 c⁻¹ e hQ hR) le_rfl (fun _ _ ↦ hCη)
    refine family_congr (ChartMotion.family_clm_fst hZ (jet_of_family hMη hD₁)) (fun p hp ↦ ?_)
    change familyDirectionalRate K c e D p.1 p.2 = fst ℝ ℝ³ ((ℝ³ × ℝ³) × ℝ) (familyDirectionalRate K c e D₀ p.1 p.2)
    rw [← directional_rate_congr hE p.1 p.2 hp.2]
    exact directional_rate_map (c := c) hK hp.2 hD₀.smooth p.1 (fst ℝ ℝ³ ((ℝ³ × ℝ³) × ℝ))
  exact ⟨orderwise_family (fun j hj ↦ (result j hj).1),
    fun hQ hR ↦ orderwise_family (fun j hj ↦ (result j hj).2 (hQ j hj)
      (finite_family_mono hR (by omega) (fun _ _ ↦ le_rfl)))⟩

end GPFilament.CycleFamily
