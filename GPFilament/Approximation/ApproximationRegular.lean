/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TerminalBackgroundRegular

/-! # Qualitative bounds propagated along the stage sequence -/

@[expose] public noncomputable section

open Set MeasureTheory

namespace GPFilament.Approximation

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The regularity of the two outer fields, including square integrability of the amplitude. -/
def RegularExterior (T : ℝ) (α β : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) : Prop :=
  IsOuterRegular T α ∧ IsOuterRegular T β ∧ ∀ k, ∃ B, HasSobolevBound T k B β

/-- The qualitative regularity and energy conclusions for a stage. -/
def StageRegularity (T : ℝ) (S : StageSetting) (X : StageData) : Prop :=
  RegularExterior S.T X.a X.b ∧ IsSlabBounded T X.U ∧ IsSlabSobolev T (gpResidual S.ε T X.U) ∧
    ∀ t ∈ Icc 0 T, MemLp (fderiv ℝ (X.U · t)) 2 ∧ MemLp (fun x ↦ 1 - ‖X.U x t‖ ^ 2) 2

theorem regular_chain {w : ℝ → ℝ} {hw : IsVortexProfile w}
    {L T r₀ ρ₀ ρ₁ G : ℝ} [Fact (0 < L)]
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)}
    {b : ℝ → Background} {C₀ : ℕ → ℝ} {S : StageSetting} {m K : ℕ}
    {A : ℕ → ℝ} {X : ℕ → StageData}
    (hT : 0 < S.T) (hA : ∀ k, 0 < A k)
    (hX : ∀ k ≤ K, IsStage hw L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m G (A k) (X k))
    (hα₀ : (X 0).α = 0) (hβ₀ : (X 0).β = 0)
    (hStep : ∀ k < K, (X (k+1)).α = (X k).α + (X k).a ∧ (X (k+1)).β = (X k).β + (X k).b)
    (hReg : ∀ {A : ℝ} {X : StageData}, 0 < A → IsStage hw L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m G A X →
      RegularExterior S.T X.α X.β → StageRegularity T S X) :
    RegularExterior S.T (X K).α (X K).β ∧ StageRegularity T S (X K) := by
  open TerminalBackground in
  have hRegular (k : ℕ) (hk : k ≤ K) : RegularExterior S.T (X k).α (X k).β := by
    induction k with
    | zero =>
      rw [hα₀,hβ₀]
      exact ⟨(regular_zero hT).1,regular_zero hT⟩
    | succ k ih =>
      have hk' : k < K := by omega
      obtain ⟨hα,hβ,hβs⟩ := ih hk'.le
      obtain ⟨ha,hb,hbs⟩ := (hReg (hA k) (hX k hk'.le) ⟨hα,hβ,hβs⟩).1
      rw [(hStep k hk').1,(hStep k hk').2]
      exact ⟨regular_add hT hα ha,regular_add hT hβ hb,regular_sobolev_add hT hβ hb hβs hbs⟩
  exact ⟨hRegular K le_rfl,hReg (hA K) (hX K le_rfl) (hRegular K le_rfl)⟩

end GPFilament.Approximation
