/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CurveStepRotation
import GPFilament.Approximation.ChartForcingInputs
import GPFilament.Inner.RelativePhaseUnique
import GPFilament.Phase.Symbols

/-! # The charts and relative phases at the interpolation endpoints -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.CurveStep

open ModulationTime MotionTaylor PhaseKernel ChartForcing FieldChart

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "State" => ℝ² × ℝ

abbrev endpoint (σ t : ℝ) : Parameter := (t,((),σ))

theorem endpoint_mem {T A σ t : ℝ} (hσ : σ ∈ Icc 0 A) (ht : t ∈ Icc 0 T) :
    endpoint σ t ∈ params T A := ⟨ht,mem_univ _,hσ⟩

theorem chart_endpoint {L R ρ ρ₁ 𝔞 δ d T A c σ : ℝ} [Fact (0 < L)]
    {U : Set C(AddCircle L,StateJet × BackgroundJet)} {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,State)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾)
    {b : ℝ → Background} {z z₀ : ℝ → ℝ → State} {g : ℝ → ℝ → State} {j : ℕ} {M : ℝ}
    {gs : ℝ → Parameter → ℝ} {ls : Parameter → ℝ} {gs₀ : ℝ → ℝ → ℝ} {ls₀ : ℝ → ℝ}
    (hσ : σ ∈ Icc 0 A)
    (hbg : IsBackgroundFamily L R 𝔞 δ d j M (params T A) (fun v ↦ b (c*v.1)))
    (hz : IsGraphFamily L ρ (params T A) (interpolate A z g))
    (hs : ContDiffOn ℝ ∞ (uncurry (interpolate A z g)) (Domain (params T A)))
    (hc : IsChartFamily L ρ₁ (params T A) (fun v ↦ b (c*v.1)) (interpolate A z g) gs ls)
    (hc₀ : IsChartFamily L ρ₁ (Icc 0 T) (fun τ ↦ b (c*τ)) z₀ gs₀ ls₀)
    (hz₀ : ∀ t ∈ Icc 0 T, (interpolate A z g · (endpoint σ t)) = (z₀ · t)) :
    ∀ t ∈ Icc 0 T, ls (endpoint σ t) = ls₀ t ∧
      ∀ s, chartGeometry L (fun v ↦ b (c*v.1)) (interpolate A z g) gs ls s (endpoint σ t) =
        chartGeometry L (fun τ ↦ b (c*τ)) z₀ gs₀ ls₀ s t := by
  intro t ht
  have hv := endpoint_mem hσ ht
  have h₀ : (b (c*t)).IsChart L ρ₁ (fun s ↦ (interpolate A z g s (endpoint σ t)).1)
      (interpolate A z g 0 (endpoint σ t)).2 (gs₀ · t) (ls₀ t) := by
    have E (s : ℝ) := congrFun (hz₀ t ht) s
    simpa only [E] using hc₀ t ht
  have H : ((gs · (endpoint σ t)),ls (endpoint σ t)) = ((gs₀ · t),ls₀ t) :=
    (chart_slice_unique h𝔾 hbg le_rfl hz hs hv).unique (hc _ hv) h₀
  have hg : (gs · (endpoint σ t)) = (gs₀ · t) := congrArg Prod.fst H
  have hl : ls (endpoint σ t) = ls₀ t := congrArg Prod.snd H
  refine ⟨hl,fun s ↦ ?_⟩
  have E (s : ℝ) := congrFun (hz₀ t ht) s
  simp only [chartGeometry,E,hg,hl]

theorem phase_pull {P Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {K : Set P} {V : Set Q} {L ρ C : ℝ} {k : ℕ}
    {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³} {Φ : ℝ → P → ℝ² → ℝ} {β : ℝ → P → ℝ}
    {q : Q → P} (hq : ContDiff ℝ ∞ q) (hmap : MapsTo q V K)
    (hp : IsRelativePhase L ρ K γ e₁ e₂ Φ β) (hb : IsPhaseBounded L ρ k C K lam γ e₁ e₂ Φ β) :
    let γ' := fun s v ↦ γ s (q v)
    let e₁' := fun s v ↦ e₁ s (q v)
    let e₂' := fun s v ↦ e₂ s (q v)
    let Φ' := fun s v y ↦ Φ s (q v) y
    let β' := fun s v ↦ β s (q v)
    IsRelativePhase L ρ V γ' e₁' e₂' Φ' β' ∧
      IsPhaseBounded L ρ 0 C V (lam ∘ q) γ' e₁' e₂' Φ' β' := by
  intro γ' e₁' e₂' Φ' β'
  have hS : ContDiff ℝ ∞ (fun p : ℝ × Q ↦ (p.1,q p.2)) :=
    contDiff_fst.prodMk (hq.comp contDiff_snd)
  have hMap : MapsTo (fun p : ℝ × Q ↦ (p.1,q p.2)) (univ ×ˢ V) (univ ×ˢ K) :=
    fun p hp ↦ ⟨hp.1,hmap hp.2⟩
  refine ⟨⟨fun v hv ↦ hp.phase _ (hmap hv),fun v hv ↦ hp.periodic _ (hmap hv),
    hp.smooth_axis.comp hS.contDiffOn hMap⟩,⟨fun j hj hj' ↦ by omega,⟨?_,?_⟩⟩⟩
  · exact hb.rest.smooth.comp (hS.comp contDiff_fst |>.prodMk contDiff_snd).contDiffOn
      (fun p hp ↦ ⟨hMap hp.1,hp.2⟩)
  · intro j i hji s v hv y hy hy'
    have hj : j = 0 := by omega
    have hi : i = 0 := by omega
    subst j; subst i
    simpa only [γ',e₁',e₂',Φ',β',comp_apply,norm_iteratedFDerivWithin_zero,norm_iteratedFDeriv_zero]
      using hb.rest.bound 0 0 (by omega) s (q v) (hmap hv) y hy hy'

theorem phase_congr_zero {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : Set P} {L ρ C : ℝ} {k : ℕ} {lam lam' : P → ℝ}
    {γ e₁ e₂ γ' e₁' e₂' : ℝ → P → ℝ³} {Φ : ℝ → P → ℝ² → ℝ} {β : ℝ → P → ℝ}
    (h : ∀ v ∈ K, lam' v = lam v ∧ (γ' · v) = (γ · v) ∧ (e₁' · v) = (e₁ · v) ∧ (e₂' · v) = (e₂ · v))
    (hΦ : IsRelativePhase L ρ K γ e₁ e₂ Φ β) (hB : IsPhaseBounded L ρ k C K lam γ e₁ e₂ Φ β) :
    IsRelativePhase L ρ K γ' e₁' e₂' Φ β ∧ IsPhaseBounded L ρ 0 C K lam' γ' e₁' e₂' Φ β := by
  refine ⟨⟨?_,hΦ.periodic,hΦ.smooth_axis⟩,⟨fun j hj hj' ↦ by omega,⟨?_,?_⟩⟩⟩
  · intro v hv
    rcases h v hv with ⟨h0,h1,h2,h3⟩
    rw [h1,h2,h3]
    exact hΦ.phase v hv
  · refine hB.rest.smooth.congr ?_
    intro p hp
    rcases h p.1.2 hp.1.2 with ⟨h0,h1,h2,h3⟩
    rw [h0,h1,h2,h3]
  · intro j i hji s v hv y hy hy'
    have hj : j = 0 := by omega
    have hi : i = 0 := by omega
    subst j; subst i
    rcases h v hv with ⟨h0,h1,h2,h3⟩
    simp only [norm_iteratedFDerivWithin_zero,norm_iteratedFDeriv_zero,h0,h1,h2,h3]
    simpa only [norm_iteratedFDerivWithin_zero,norm_iteratedFDeriv_zero] using
      hB.rest.bound 0 0 (by omega) s v hv y hy hy'

theorem phase_restrict {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : Set P} {L ρ σ B C : ℝ} {m : ℕ} {lam : P → ℝ}
    {γ e₁ e₂ : ℝ → P → ℝ³} {Φ : ℝ → P → ℝ² → ℝ} {β : ℝ → P → ℝ}
    (hΦ : IsRelativePhase L ρ K γ e₁ e₂ Φ β) (hB : IsPhaseBounded L ρ m B K lam γ e₁ e₂ Φ β)
    (hσ : σ ≤ ρ) (hC : B ≤ C) :
    IsRelativePhase L σ K γ e₁ e₂ Φ β ∧ IsPhaseBounded L σ m C K lam γ e₁ e₂ Φ β := by
  refine ⟨⟨fun v hv s z hz hr ↦ hΦ.phase v hv s z hz (hr.trans_le hσ),?_,hΦ.smooth_axis⟩,
    ⟨fun j hj hj' p hp ↦ (hB.axis j hj hj' p hp).trans hC,?_⟩⟩
  · intro v hv s
    exact ⟨(hΦ.periodic v hv s).1,fun z hz hr ↦ (hΦ.periodic v hv s).2 z hz (hr.trans_le hσ)⟩
  · have h := hB.rest.shrink hσ
    refine ⟨h.smooth,fun n k hnk s v hv z hz hr ↦ (h.bound n k hnk s v hv z hz hr).trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (zpow_nonneg (norm_nonneg _) _)) (pow_nonneg (by positivity) _)

theorem endpoint_turn_unique {L T A ρ m : ℝ} (hL : 0 < L) (hT : 0 < T) (hA : 0 < A)
    (hρ : 0 < ρ) (hm : 0 < m) {M : ℕ → ℝ} {C₀ C₁ : ℝ} {k₀ k₁ : ℕ}
    {lam : Parameter → ℝ} {γ e₁ e₂ : ℝ → Parameter → ℝ³} {n n₀ : ℤ}
    {Φ : ℝ → Parameter → ℝ² → ℝ} {β : ℝ → Parameter → ℝ}
    {Φ₀ : ℝ → ℝ → ℝ² → ℝ} {β₀ : ℝ → ℝ → ℝ}
    (hTube : IsTubeFamily L 7 M m (params T A) lam γ e₁ e₂)
    (hΦ : IsRelativePhase L ρ (params T A) γ
      (fun s v ↦ (turnFrame L n (e₁ · v) (e₂ · v)).1 s)
      (fun s v ↦ (turnFrame L n (e₁ · v) (e₂ · v)).2 s) Φ β)
    (hB : IsPhaseBounded L ρ k₁ C₁ (params T A) lam γ
      (fun s v ↦ (turnFrame L n (e₁ · v) (e₂ · v)).1 s)
      (fun s v ↦ (turnFrame L n (e₁ · v) (e₂ · v)).2 s) Φ β)
    (hΦ₀ : IsRelativePhase L ρ (Icc 0 T) (fun s t ↦ γ s (endpoint 0 t))
      (fun s t ↦ (turnFrame L n₀ (e₁ · (endpoint 0 t)) (e₂ · (endpoint 0 t))).1 s)
      (fun s t ↦ (turnFrame L n₀ (e₁ · (endpoint 0 t)) (e₂ · (endpoint 0 t))).2 s) Φ₀ β₀)
    (hB₀ : IsPhaseBounded L ρ k₀ C₀ (Icc 0 T) (lam ∘ endpoint 0) (fun s t ↦ γ s (endpoint 0 t))
      (fun s t ↦ (turnFrame L n₀ (e₁ · (endpoint 0 t)) (e₂ · (endpoint 0 t))).1 s)
      (fun s t ↦ (turnFrame L n₀ (e₁ · (endpoint 0 t)) (e₂ · (endpoint 0 t))).2 s) Φ₀ β₀) :
    n = n₀ := by
  let q := inl ℝ ℝ (Unit × ℝ)
  have hq : ‖q‖ ≤ 1 := norm_inl_le_one ..
  have hmap : MapsTo q (Icc 0 T) (params T A) := fun _ h ↦ endpoint_mem ⟨le_rfl,hA.le⟩ h
  have hRestrict {f : ℝ → Parameter → ℝ³} (hf : IsBoundedFamily 7 M (params T A) f) :
      IsBoundedFamily 7 (fun _ ↦ orderBound M 7) (Icc 0 T) (fun s t ↦ f s (endpoint 0 t)) :=
    family_comp q hq hmap (params_unique hT hA) (uniqueDiffOn_Icc hT)
      (orderBound_nonneg M 7) (finite_family_mono hf le_rfl (fun _ h ↦ le_orderBound M h))
  have hTub : IsTubeFamily L 7 (fun _ ↦ orderBound M 7) m (Icc 0 T) (lam ∘ endpoint 0)
      (fun s t ↦ γ s (endpoint 0 t)) (fun s t ↦ e₁ s (endpoint 0 t)) (fun s t ↦ e₂ s (endpoint 0 t)) :=
    ⟨fun t ht ↦ hTube.framed _ (hmap ht),fun t ht ↦ hTube.periodic _ (hmap ht),
      fun t ht ↦ hTube.chord _ (hmap ht),hRestrict hTube.curve,hRestrict hTube.fst,hRestrict hTube.snd⟩
  have h₁ := phase_pull q.contDiff hmap hΦ hB
  have h₀ := phase_pull (q := id) contDiff_id (mapsTo_id _) hΦ₀ hB₀
  exact (relative_phase_unique hL hm hρ (convex_Icc 0 T) ⟨0,le_rfl,hT.le⟩
    (uniqueDiffOn_Icc hT) hTub h₁.1 h₀.1 h₁.2 h₀.2).1

end GPFilament.CurveStep
