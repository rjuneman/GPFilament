/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.SeedFamilyTime
public import GPFilament.Approximation.SeedTime
public import GPFilament.Approximation.CycleFamilyMotion
public import GPFilament.Approximation.CycleFamilyErrors

/-! # The initial family of stage records in fast time -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.SeedFamily

open PhaseKernel ProfileUpdate SymbolCalculus TubeComparison TubeStep CycleFamily ModulationTime

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

def draft (S : SettingFamily P) (Θ : Family (ℝ × P)) : StageFamily P :=
  ⟨fun s v ↦ S.u s (S.c*v.1,v.2),0,fun s v ↦ S.gᵤ s (S.c*v.1,v.2),
    fun v ↦ S.lamᵤ (S.c*v.1,v.2),0,0,0,0,fun v y ↦ Θ (v.1,(S.c*v.2.1,v.2.2)) y,0,0⟩

theorem zero_slab_bound {T B : ℝ} {m : ℕ} (hB : 0 ≤ B) :
    HasSlabBound T m B (0 : ℝ³ → ℝ → ℝ) :=
  ⟨hB,fun j hj x t ht ↦ by
    have H := (JetBound.const (N := m) (S := (univ : Set ℝ³) ×ˢ Icc 0 T) (0:ℝ)).bound j hj (x,t)
      ⟨mem_univ _,ht⟩
    exact H.trans (by simpa using hB)⟩

theorem zero_outer_jets {V : Set P} {T : ℝ} {m : ℕ} :
    OnJets V m (0 : P → ℝ³ → ℝ → ℝ) (HasSlabBound T m 0) := by
  intro j hj p hp v hv
  have he : paramJet V (0 : P → ℝ³ → ℝ → ℝ) j v p = 0 := by
    funext x t
    change iteratedFDerivWithin ℝ j (fun _ : P ↦ (0:ℝ)) V p v = 0
    cases j with
    | zero => simp
    | succ j => simp [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero j)]
  rw [he]
  exact zero_slab_bound le_rfl

set_option maxHeartbeats 2800000 in
theorem draft_family_base {w : ℝ → ℝ} {L T r₀ ρ₁ A G : ℝ} [Fact (0 < L)]
    {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,ℝ² × ℝ)}
    {b : ℝ → Background} {S : SettingFamily P} {m : ℕ} {N : ℕ → ℝ} {V : Set P}
    {Θ : Family (ℝ × P)}
    (hT : 0 < T) (hV : IsOpen V) (hc : 0 < S.c) (hc₁ : S.c ≤ 1) (hT' : 0 < S.T)
    (ht : S.c*S.T = T) (hε : 0 ≤ S.ε) (hG : 0 ≤ G) (hA : 0 ≤ A)
    (hS : IsSettingFamily V L T r₀ ρ₁ N b m G S)
    (hDef : ∀ p ∈ V, ∀ s, ∀ t ∈ Icc 0 T, chartDefect L 1 |Real.log S.ε|⁻¹
      (coreConstant w (S.δ/S.ε)) T 𝔾 b (S.member p).u (S.member p).gᵤ (S.member p).lamᵤ 0 s t = (S.member p).r s t)
    (hΘ₀ : ∀ v, Θ v 0 = 0) (hΘP : ∀ s t y, Θ (s+L,t) y = Θ (s,t) y)
    (hΘcut : ∀ v y, 15/32*S.R ≤ ‖y‖ → Θ v y = 0)
    (hΘB : IsFieldSymbol w m (S.ε^2*G) 0 0 (uSet (Icc 0 T ×ˢ V)) S.R Θ) :
    IsFamilyBase w V L r₀ ρ₁ 𝔾 b S m G A (draft S Θ) := by
  have zero_bound {B : ℝ} (hB : 0 ≤ B) :
      IsBoundedFamily m (fun _ ↦ B) (Icc 0 S.T ×ˢ V) (0 : ℝ → ℝ × P → ℝ² × ℝ) :=
    family_of_jet ((JetBound.const (N := m) (S := univ ×ˢ (Icc 0 S.T ×ˢ V)) (0 : ℝ² × ℝ)).mono
      (by simpa using hB))
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro p hp
    let θ : Family ℝ := fun v y ↦ Θ (v.1,v.2,p) y
    change IsStageBase w L r₀ ρ₁ 𝔾 b (S.member p) m G A (Seed.draft (S.member p) θ 0 0 0 0)
    have hθ : IsFieldSymbol w m (S.ε^2*G) 0 0 (uSet (Icc 0 T)) S.R θ :=
      familyField_slice hT hV.uniqueDiffOn hp hΘB
    exact Seed.stage_base hT hc hc₁ (mul_nonneg hA hG) (hS.member p hp) (hDef p hp)
      (fun _ ↦ hΘ₀ _) (fun s t y ↦ hΘP s (t,p) y) (fun _ y hy ↦ hΘcut _ y hy) hθ
  · let h : ℝ → ℝ × P → ℝ² × ℝ := fun s v ↦ (draft S Θ).z s v - S.u s (S.c*v.1,v.2)
    change IsBoundedFamily m _ _ h ∧
      IsBoundedFamily m _ _ (fun s (v : ℝ × P) ↦ derivWithin (fun τ ↦ h s (τ,v.2)) (Icc 0 S.T) v.1)
    have he : h = 0 := by
      funext s v
      exact sub_self _
    rw [he]
    refine ⟨zero_bound (by positivity),?_⟩
    have hr : (fun s (v : ℝ × P) ↦ derivWithin
        (fun τ ↦ (0 : ℝ → ℝ × P → ℝ² × ℝ) s (τ,v.2)) (Icc 0 S.T) v.1) = 0 := by
      funext s v
      exact congrFun (derivWithin_const (Icc 0 S.T) (0 : ℝ² × ℝ)) v.1
    rw [hr]
    exact zero_bound (by positivity)
  · exact zero_bound (by positivity)
  · refine ⟨⟨contDiffOn_const,contDiffOn_const⟩,?_⟩
    intro j hj hj' z hz
    change ‖iteratedFDerivWithin ℝ j (fun _ : P × ℝ³ × ℝ ↦ (0:ℝ))
      (V ×ˢ univ ×ˢ Icc 0 S.T) z‖ ≤ _
    rw [iteratedFDerivWithin_const_of_ne (by omega : j ≠ 0),Pi.zero_apply,norm_zero]
    positivity
  · let τ := (timeMap (P := P) S.c).toContinuousAffineMap
    change IsFieldSymbol w m (S.ε^2*G) 0 0 (uSet (Icc 0 S.T ×ˢ V)) S.R (fun v y ↦ Θ (paramAffine τ v) y)
    exact pull_field (paramAffine τ) (paramAffine_norm τ (timeMap_norm (P := P) hc.le hc₁)) (timeMap_maps_axial hc ht)
      (uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc hT').prod hV.uniqueDiffOn))
      (uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc hT).prod hV.uniqueDiffOn)) hΘB

theorem enlarge_seed_phase_order {w : ℝ → ℝ} {V : Set P} {T B R : ℝ} {J m : ℕ}
    {F : Family (ℝ × P)} (hB : 0 ≤ B)
    (h : IsFieldSymbol w m B (J-3) (J-1) (uSet (Icc 0 T ×ˢ V)) R F) :
    IsFieldSymbol w m B (J-2) (J-1) (uSet (Icc 0 T ×ˢ V)) R F := by
  refine ⟨h.core,⟨h.phase.smooth,?_⟩,h.amplitude⟩
  intro v hv y hy j hj
  exact (h.phase.bound v hv y hy j hj).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (one_le_scale y) (by linarith)) hB)

end GPFilament.SeedFamily

end
