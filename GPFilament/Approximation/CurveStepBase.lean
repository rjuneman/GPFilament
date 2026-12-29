/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CurveStepRemainder
import GPFilament.Approximation.ModulationForcing
import GPFilament.Approximation.DefectIncrementBounds

/-! # The estimates that pass from the old stage to the new base -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament.CurveStep

open ModulationTime MotionTaylor PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def stageDefect (w₀ : ℝ → ℝ) (L : ℝ) (b : ℝ → Background)
    (S : StageSetting) (X : StageData) (s τ : ℝ) : ℝ² :=
  let Γ := chartGeometry L (fun t ↦ b (S.c*t)) X.z X.g X.lam
  curveDefect w₀ L (X.lam τ) S.ε (S.δ/S.ε) (fun u ↦ (Γ u τ).1)
    (fun u ↦ (Γ u τ).2.1.1) (fun u ↦ (Γ u τ).2.1.2)
    (fun u ↦ S.c⁻¹ • derivWithin (fun t ↦ (Γ u t).1) (Icc 0 S.T) τ) s

def defectChange (w : ℝ → ℝ) (L : ℝ) (b : ℝ → Background)
    (S : StageSetting) (X X' : StageData) (s τ : ℝ) : ℝ² :=
  let Γ := chartGeometry L (fun t ↦ b (S.c*t)) X.z X.g X.lam
  stageDefect w L b S X' s τ - stageDefect w L b S X s τ +
    (2:ℝ) • normalComponents (fun u ↦ (Γ u τ).2.1.1) (fun u ↦ (Γ u τ).2.1.2) s
      (gradient (X.a · τ) (Γ s τ).1)

theorem symbol_mono {Q E : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n l : ℕ} {B B' p : ℝ} {K : Set Q} {D : Set ℝ²}
    {f : Q → ℝ² → E} (h : IsSymbol n B p K D f) (hn : l ≤ n) (hB : B ≤ B') :
    IsSymbol l B' p K D f :=
  ⟨h.smooth,fun v hv y hy i hi ↦ (h.bound v hv y hy i (hi.trans hn)).trans
    (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg (by positivity) _))⟩

theorem base_mono {L r ρ₁ G A : ℝ} [Fact (0 < L)] {w : ℝ → ℝ}
    {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,State)}
    {b : ℝ → Background} {S : StageSetting} {X : StageData} {n l : ℕ}
    (h : IsStageBase w L r ρ₁ 𝔾 b S n G A X) (hl : l ≤ n) :
    IsStageBase w L r ρ₁ 𝔾 b S l G A X :=
  ⟨h.chart,h.start,
    ⟨finite_family_mono h.near.1 hl (fun _ _ ↦ le_rfl),
      finite_family_mono h.near.2 hl (fun _ _ ↦ le_rfl)⟩,
    ⟨finite_family_mono h.rest.1 hl (fun _ _ ↦ le_rfl),h.rest.2⟩,
    ⟨h.outer.1,fun i hi hi' ↦ h.outer.2 i hi (hi'.trans hl)⟩,
    ⟨h.correction.1,h.correction.2.1,h.correction.2.2.1,
      symbol_mono h.correction.2.2.2.core hl le_rfl,
      symbol_mono h.correction.2.2.2.phase hl le_rfl,
      symbol_mono h.correction.2.2.2.amplitude hl le_rfl⟩⟩

theorem increment_graph {L T r ρ₁ G A H : ℝ} [Fact (0 < L)] {w : ℝ → ℝ}
    {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,State)}
    {b : ℝ → Background} {N : ℕ → ℝ} {S : StageSetting} {X : StageData} {n j : ℕ}
    {g : ℝ → ℝ → State} (hr : 0 < r)
    (hS : IsStageSetting L T r ρ₁ N b j G S) (hX : IsStageBase w L r ρ₁ 𝔾 b S n G A X)
    (hn : 3 ≤ n) (hη : S.ε^(5/4:ℝ)*G ≤ r/4) (hH : H < r/4)
    (hg : SmoothState L S.T g) (hGB : JetBound n (Slab S.T) (uncurry g) H) :
    IsGraphFamily L r (Icc 0 S.T) (X.z+g) := by
  obtain ⟨hc,hc₁,he,_,_,_,_,_,_,_⟩ := curve_scales hS
  have hT := hS.scale.2.2.1
  let u (s t : ℝ) := S.u s (S.c*t)
  let d := X.z-u
  have hu := family_rescale (show 0 < T from hS.scale.2.2.2.1 ▸ mul_pos hc hT) hT hc hc₁
    hS.scale.2.2.2.1 (show 0 ≤ r/2 by positivity) hS.small
  have hdiff : IsBoundedFamily n (fun _ ↦ S.ε^(5/4:ℝ)*G) (Icc 0 S.T) d := hX.near.1
  intro t ht
  have hXg := hX.chart.1 t ht
  have hG := hg.periodic t ht
  refine ⟨hXg.1.add hG.1,fun s ↦ ?_,fun s i hi ↦ ?_⟩
  · change (X.z s t).2 + (g s t).2 = (X.z 0 t).2 + (g 0 t).2
    rw [hXg.2.1 s,hG.2 s]
  · have huS : IsBoundedFamily 60 (fun _ ↦ r/2) (Icc 0 S.T) u := hu
    have hsU := slice_bound (uniqueDiffOn_Icc hT) huS ht (show i ≤ 60 by omega) s
    have hsD := slice_bound (uniqueDiffOn_Icc hT) hdiff ht (hi.trans hn) s
    have hsG := slice_bound (uniqueDiffOn_Icc hT) (family_of_jet hGB) ht (hi.trans hn) s
    have Hs : ((X.z+g) · t) = (u · t) + (d · t) + (g · t) := by
      funext a
      change X.z a t + g a t = u a t + (X.z a t-u a t) + g a t
      abel
    have hs₀ := space_slice huS.smooth ht
    have hs₁ := space_slice hdiff.smooth ht
    have hs₂ := space_slice hg.smooth ht
    have H := norm_add_le (iteratedDeriv i (u · t) s + iteratedDeriv i (d · t) s)
      (iteratedDeriv i (g · t) s)
    rw [Hs,iteratedDeriv_add (f := (u · t)+(d · t)) (g := (g · t))
      ((hs₀.add hs₁).contDiffAt.of_le (by simp)) (hs₂.contDiffAt.of_le (by simp)),
      iteratedDeriv_add (f := (u · t)) (g := (d · t))
        (hs₀.contDiffAt.of_le (by simp)) (hs₁.contDiffAt.of_le (by simp))]
    linarith [norm_add_le (iteratedDeriv i (u · t) s) (iteratedDeriv i (d · t) s)]

def updatedStage (X : StageData) (g : ℝ → ℝ → State) (g₁ : ℝ → ℝ → ℝ)
    (lam₁ : ℝ → ℝ) (D : ℝ → ℝ → State) : StageData :=
  {X with z := X.z+g, g := g₁, lam := lam₁, D := D, α := X.α+X.a, β := X.β+X.b}

theorem updated_base {L T r ρ₁ G A H W : ℝ} [Fact (0 < L)] {w : ℝ → ℝ}
    {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,State)}
    {b : ℝ → Background} {N : ℕ → ℝ} {S : StageSetting} {X : StageData} {n j : ℕ}
    {g : ℝ → ℝ → State} {g₁ : ℝ → ℝ → ℝ} {lam₁ : ℝ → ℝ} {D : ℝ → ℝ → State}
    (hS : IsStageSetting L T r ρ₁ N b j G S) (hX : IsStageBase w L r ρ₁ 𝔾 b S n G A X)
    (hG : G ≤ W) (hGW : S.ε^(5/4:ℝ)*G + H ≤ S.ε^(5/4:ℝ)*W)
    (hAW : S.ε^(5/4:ℝ)*G + A ≤ S.ε^(5/4:ℝ)*W)
    (hg : SmoothState L S.T g) (hg₀ : ∀ s, g s 0 = 0)
    (hGB : JetBound n (Slab S.T) (uncurry g) H)
    (hGR : JetBound n (Slab S.T) (uncurry fun s ↦ derivWithin (g s) (Icc 0 S.T)) (S.c*H))
    (hGraph : IsGraphFamily L r (Icc 0 S.T) (X.z+g))
    (hChart : IsChartFamily L ρ₁ (Icc 0 S.T) (fun τ ↦ b (S.c*τ)) (X.z+g) g₁ lam₁)
    (hD : IsBoundedFamily n (fun _ ↦ S.ε*(S.ε^(1/4:ℝ)*A)*W) (Icc 0 S.T) D)
    (hRest : ∀ τ ∈ Icc 0 S.T, Periodic (D · τ) L ∧ (∀ s, (D s τ).2 = (D 0 τ).2) ∧ ∀ s,
      chartDefect L S.c |Real.log S.ε|⁻¹ (coreConstant w (S.δ/S.ε)) S.T 𝔾 b (X.z+g) g₁ lam₁ (X.α+X.a) s τ =
        S.r s (S.c*τ) + D s τ)
    (ha : ContDiffOn ℝ ∞ (uncurry X.a) (univ ×ˢ Icc 0 S.T))
    (hβ : ContDiffOn ℝ ∞ (uncurry X.b) (univ ×ˢ Icc 0 S.T))
    (haB : HasSlabBound S.T n A X.a) :
    IsStageBase w L r ρ₁ 𝔾 b S n W (S.ε^(1/4:ℝ)*A) (updatedStage X g g₁ lam₁ D) := by
  obtain ⟨hc,_,he,_,_,_,_,_,_,_⟩ := curve_scales hS
  have hT := hS.scale.2.2.1
  let u (s t : ℝ) := S.u s (S.c*t)
  let v (s t : ℝ) := X.z s t - S.u s (S.c*t)
  let η := S.ε^(5/4:ℝ)*G
  have hη : 0 ≤ η := mul_nonneg (Real.rpow_nonneg he.le _) (zero_le_one.trans hS.logs.1)
  have heq : X.z+g-u = v+g := by
    funext s t
    change X.z s t + g s t - u s t = (X.z s t-u s t)+g s t
    abel
  refine ⟨⟨hGraph,hChart⟩,fun s ↦ ?_,⟨?_,?_⟩,⟨hD,hRest⟩,⟨?_,?_⟩,
    ⟨hX.correction.1,hX.correction.2.1,hX.correction.2.2.1,?_⟩⟩
  · change X.z s 0 + g s 0 = S.u s 0
    rw [hg₀,add_zero,hX.start]
  · change IsBoundedFamily n _ _ (X.z+g-u)
    rw [heq]
    exact family_of_jet (((jet_of_family hη hX.near.1).add hGB (unique hT)).mono hGW)
  · change IsBoundedFamily n _ _ (fun s ↦ derivWithin ((X.z+g-u) s) (Icc 0 S.T))
    rw [heq]
    have hRate : IsBoundedFamily n (fun _ ↦ S.c*η) (Icc 0 S.T)
        (fun s ↦ derivWithin (v s) (Icc 0 S.T)) := by
      simpa only [η,mul_assoc] using hX.near.2
    have H := (jet_of_family (mul_nonneg hc.le hη) hRate).add hGR (unique hT)
    refine family_of_jet ((H.mono (by
      rw [← mul_add]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hGW hc.le)).congr ?_)
    intro p hp
    change derivWithin (v p.1 + g p.1) (Icc 0 S.T) p.2 = _
    exact derivWithin_add ((time_slice hX.near.1.smooth p.1).differentiableOn (by simp) _ hp.2)
      ((time_slice hg.smooth p.1).differentiableOn (by simp) _ hp.2)
  · exact ⟨hX.outer.1.1.add ha,hX.outer.1.2.add hβ⟩
  · intro j hj hj' p hp
    exact (positive_jets_add hT hX.outer.1.1 ha hp (hX.outer.2 j hj hj' p hp)
      (haB.2 j hj' p.1 p.2 hp.2)).trans hAW
  · have hB := mul_le_mul_of_nonneg_left hG (sq_nonneg S.ε)
    exact ⟨symbol_mono hX.correction.2.2.2.core le_rfl hB,
      symbol_mono hX.correction.2.2.2.phase le_rfl hB,symbol_mono hX.correction.2.2.2.amplitude le_rfl hB⟩

end GPFilament.CurveStep
