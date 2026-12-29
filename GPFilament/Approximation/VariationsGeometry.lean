/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InitialGraphFamily
public import GPFilament.Approximation.VariationData
public import GPFilament.Approximation.StageFamily
public import GPFilament.Conclusion.StageTerminal
import GPFilament.Approximation.ChartForcingInputs
import GPFilament.Approximation.CycleGeometry

/-! # The initial curve and the refined law in the family assembly -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament.Variations

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem state_slice_smooth {V : Set P} {T : ℝ} {u : ℝ → ℝ × P → ℝ² × ℝ}
    (hu : ContDiffOn ℝ ∞ (uncurry u) (univ ×ˢ (Icc 0 T ×ˢ V))) {p : P} (hp : p ∈ V) :
    ContDiffOn ℝ ∞ (uncurry (fun s t ↦ u s (t,p))) (univ ×ˢ Icc 0 T) :=
  hu.comp (show ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ (z.1,z.2,p)) by fun_prop).contDiffOn
    (fun z hz ↦ ⟨hz.1,hz.2,hp⟩)

theorem refined_law_congr {w : ℝ → ℝ} {L T δ ε : ℝ} {γ Γ : ℝ → ℝ → ℝ³}
    {a : ℝ → ℝ → ℝ}
    (h : SolvesRefinedLaw L T δ ε w (fun s _ ↦ γ s 0) γ a)
    (hΓ : ∀ s, ∀ t ∈ Icc 0 T, Γ s t = γ s t) :
    SolvesRefinedLaw L T δ ε w (fun s _ ↦ Γ s 0) Γ a := by
  have heq t (ht : t ∈ Icc 0 T) : (Γ · t) = (γ · t) := funext (fun s ↦ hΓ s t ht)
  have he (t : ℝ) (ht : t ∈ Icc 0 T) : speed Γ t = speed γ t := by rw [speed,speed,heq t ht]
  have hcur (t : ℝ) (ht : t ∈ Icc 0 T) (s : ℝ) : curvature Γ s t = curvature γ s t := by
    simp only [curvature,he t ht,heq t ht]
  have htan (t : ℝ) (ht : t ∈ Icc 0 T) (s : ℝ) :
      unitTangent Γ s t = unitTangent γ s t := by
    simp only [unitTangent,he t ht,heq t ht]
  have hpart (t : ℝ) (ht : t ∈ Icc 0 T) (s : ℝ) :
      finitePartIntegrand Γ s t = finitePartIntegrand γ s t := by
    funext σ
    unfold finitePartIntegrand
    rw [hΓ s t ht,hΓ (s+σ) t ht,heq t ht,hcur t ht,htan t ht]
  have hvel (t : ℝ) (ht : t ∈ Icc 0 T) (s : ℝ) :
      correctedVelocity L δ ε w Γ s t = correctedVelocity L δ ε w γ s t := by
    simp only [correctedVelocity,finitePart,he t ht,hpart t ht,hcur t ht,htan t ht]
  refine ⟨⟨⟨h.constant_speed.embedded.smooth.congr (fun z hz ↦ hΓ z.1 z.2 hz.2),
    fun t ht ↦ by rw [heq t ht]; exact h.constant_speed.embedded.periodic t ht,
    fun t ht ↦ by rw [heq t ht]; exact h.constant_speed.embedded.injOn t ht,
    fun t ht s ↦ by rw [heq t ht]; exact h.constant_speed.embedded.deriv_ne_zero t ht s⟩,
    fun t ht s ↦ by rw [heq t ht,he t ht]; exact h.constant_speed.norm_deriv t ht s⟩,
    fun _ ↦ rfl,h.smooth,h.periodic,?_,?_,h.mean_zero,⟨h.well_defined.1,h.well_defined.2.1,?_⟩⟩
  · intro t ht s
    rw [derivWithin_congr (fun τ hτ ↦ hΓ s τ hτ) (hΓ s t ht),
      hvel t ht, htan t ht]
    exact h.velocity t ht s
  · intro t ht s
    simpa only [he t ht,hcur t ht,hvel t ht] using h.gauge t ht s
  · intro t ht
    simpa only [hpart t ht,hcur t ht,hvel t ht] using h.well_defined.2.2 t ht

theorem initial_charts {w : ℝ → ℝ} {L T R ρ ρ₁ r₀ 𝔞 : ℝ} [Fact (0 < L)]
    {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) (hr : r₀ ≤ ρ) (hT : 0 ≤ T)
    {b : ℝ → Background} {B : ℝ} (hb : IsBackgroundFamily L R 𝔞 0 0 0 B (Icc 0 T) b)
    {V : Set P} {p : P} (hp : p ∈ V) {S : SettingFamily P} {X : StageFamily P}
    {u : ℝ → ℝ × P → ℝ² × ℝ} {g : ℝ → ℝ × P → ℝ} {lam : ℝ × P → ℝ}
    {gInit : ℝ → P → ℝ² × ℝ} {gTan : ℝ → P → ℝ} {lamInit : P → ℝ}
    (hu : IsGraphFamily L r₀ (Icc 0 T ×ˢ V) u)
    (hus : ContDiffOn ℝ ∞ (uncurry u) (univ ×ˢ (Icc 0 T ×ˢ V)))
    (hchart : IsChartFamily L ρ₁ (Icc 0 T ×ˢ V) (fun v ↦ b v.1) u g lam)
    {m : ℕ} {G A : ℝ} (hX : IsFamilyBase w V L r₀ ρ₁ 𝔾 b S m G A X)
    (hST : 0 ≤ S.T) (hU : ∀ s, u s (0,p) = gInit s p)
    (hS : ∀ s, S.u s (0,p) = gInit s p)
    (hInit : (b 0).IsChart L ρ₁ (fun s ↦ (gInit s p).1) (gInit 0 p).2 (gTan · p) (lamInit p))
    (β : ℝ → ℝ → ℝ) :
    (∀ s, (chartGeometry L (fun v : ℝ × P ↦ b v.1) u g lam s (0,p)).1 =
      (b 0).graph (fun s ↦ (gInit s p).1) (gTan · p) s) ∧
    ∀ s, (stageTerminal L b (S.member p) (X.member p) β).Γ s 0 =
      (b 0).graph (fun s ↦ (gInit s p).1) (gTan · p) s := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl,hT⟩
  have hUgraph : IsGraphFamily L r₀ (Icc 0 T) (fun s t ↦ u s (t,p)) := fun t ht ↦ hu (t,p) ⟨ht,hp⟩
  have hex := ChartForcing.chart_slice_unique h𝔾 hb hr hUgraph (state_slice_smooth hus hp) h0
  have ha := hchart (0,p) ⟨h0,hp⟩
  have hinit := hInit
  simp only [← hU] at hinit
  have hxa := (hX.base p hp).chart.2 0 ⟨le_rfl,hST⟩
  have hZ (s : ℝ) : X.z s (0,p) = gInit s p :=
    ((hX.base p hp).start s).trans (hS s)
  have hxb : (b 0).IsChart L ρ₁ (fun s ↦ (u s (0,p)).1) (u 0 (0,p)).2
      (fun s ↦ X.g s (0,p)) (X.lam (0,p)) := by
    simpa only [SettingFamily.member, StageFamily.member, StageSetting.c, mul_zero,hZ,hU] using hxa
  have hga : (fun s ↦ g s (0,p)) = (gTan · p) :=
    congrArg Prod.fst (hex.unique
      (y₁ := ((fun s ↦ g s (0,p)),lam (0,p))) (y₂ := ((fun s ↦ gTan s p),lamInit p)) ha hinit)
  have hgx : (fun s ↦ X.g s (0,p)) = (gTan · p) :=
    congrArg Prod.fst (hex.unique
      (y₁ := ((fun s ↦ X.g s (0,p)),X.lam (0,p))) (y₂ := ((fun s ↦ gTan s p),lamInit p)) hxb hinit)
  refine ⟨fun s ↦ ?_,fun s ↦ ?_⟩
  · change (b 0).graph (fun x ↦ (u x (0,p)).1) (fun x ↦ g x (0,p)) s = _
    rw [hga]
    simp only [hU]
  · change (stageGeometry L b (S.member p) (X.member p) s (0/(S.member p).c)).1 = _
    rw [zero_div]
    change (b ((S.member p).c * 0)).graph (fun x ↦ (X.z x (0,p)).1) (fun x ↦ X.g x (0,p)) s = _
    rw [mul_zero,hgx]
    simp only [hZ]

theorem bounded_zero {V : Set P} {N : ℕ} {B : ℝ} (hB : 0 ≤ B) :
    IsBoundedFamily N (fun _ ↦ B) V (0 : ℝ → P → ℝ³) :=
  ⟨contDiffOn_const,fun k hk x hx ↦ by
    change ‖iteratedFDerivWithin ℝ k (0 : ℝ × P → ℝ³) (univ ×ˢ V) x‖ ≤ B
    cases k with
    | zero => simpa only [norm_iteratedFDerivWithin_zero,Pi.zero_apply,norm_zero] using hB
    | succ k =>
      rw [show (0 : ℝ × P → ℝ³) = (fun _ ↦ 0) from rfl,iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero _),Pi.zero_apply,norm_zero]
      exact hB⟩

end GPFilament.Variations
