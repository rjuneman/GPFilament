/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageRegular
import all GPFilament.Approximation.StageRegularWave
import all GPFilament.Approximation.StageRegularField

/-! # Square integrability of the terminal residual -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament.TerminalBackground

open StageRegular

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem regular_zero {T : ℝ} (hT : 0 < T) :
    IsOuterRegular T (0 : ℝ³ → ℝ → ℝ) ∧
      ∀ k, ∃ A, HasSobolevBound T k A (0 : ℝ³ → ℝ → ℝ) := by
  have hS : Square univ T (uncurry (0 : ℝ³ → ℝ → ℝ)) := Square.zero
  have hu := unique (W := (univ : Set ℝ³)) isOpen_univ hT
  exact ⟨outer_of_directions hT (fun n ↦ ⟨0,by
    change PhaseKernel.JetBound n (domain univ T) (fun _ ↦ (0:ℝ)) 0
    simpa only [norm_zero] using
      (PhaseKernel.JetBound.const (N := n) (S := domain univ T) (0:ℝ))⟩)
    (fun j ↦ hS.dir hu _) (hS.dir hu _),hS.sobolev hT⟩

theorem regular_add {T : ℝ} (hT : 0 < T) {f g : ℝ³ → ℝ → ℝ}
    (hf : IsOuterRegular T f) (hg : IsOuterRegular T g) : IsOuterRegular T (f+g) := by
  have hu := unique (W := (univ : Set ℝ³)) isOpen_univ hT
  obtain ⟨hfs,hft⟩ := outerDirections hT hf
  obtain ⟨hgs,hgt⟩ := outerDirections hT hg
  have hs (v : Point) (hF : Square univ T (direction univ T v (uncurry f)))
      (hG : Square univ T (direction univ T v (uncurry g))) :
      Square univ T (direction univ T v (uncurry (f+g))) := by
    refine (hF.add MeasurableSet.univ hu hG).congr ?_
    intro z hz
    exact add_direction hu hf.smooth hg.smooth hz v
  exact outer_of_directions hT ((outerBounded hf).add hu (outerBounded hg))
    (fun j ↦ hs _ (hfs j) (hgs j)) (hs _ hft hgt)

theorem regular_sobolev_add {T : ℝ} (hT : 0 < T) {f g : ℝ³ → ℝ → ℝ}
    (hf : IsOuterRegular T f) (hg : IsOuterRegular T g)
    (hfs : ∀ k, ∃ A, HasSobolevBound T k A f) (hgs : ∀ k, ∃ A, HasSobolevBound T k A g) :
    ∀ k, ∃ A, HasSobolevBound T k A (f+g) := by
  have H := (square_of_sobolev hT hf.smooth hfs).add MeasurableSet.univ
    (unique isOpen_univ hT) (square_of_sobolev hT hg.smooth hgs)
  exact Square.sobolev (f := f+g) hT H

theorem terminal_residual_sobolev {w : ℝ → ℝ} {hw : IsVortexProfile w}
    {L T₀ r₀ ρ₀ ρ₁ G : ℝ} [Fact (0 < L)]
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)}
    {b : ℝ → Background} {C₀ : ℕ → ℝ} {S : StageSetting} {m K : ℕ}
    {A : ℕ → ℝ} {X : ℕ → StageData}
    (hT : 0 < S.T) (hA : ∀ k, 0 < A k)
    (hX : ∀ k ≤ K, IsStage hw L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m G (A k) (X k))
    (hα₀ : (X 0).α = 0) (hβ₀ : (X 0).β = 0)
    (hStep : ∀ k < K, (X (k+1)).α = (X k).α + (X k).a ∧ (X (k+1)).β = (X k).β + (X k).b)
    (hReg : ∀ {A : ℝ} {X : StageData}, 0 < A → IsStage hw L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m G A X →
      IsOuterRegular S.T X.α → IsOuterRegular S.T X.β → (∀ k, ∃ B, HasSobolevBound S.T k B X.β) →
      IsOuterRegular S.T X.a ∧ IsOuterRegular S.T X.b ∧ (∀ k, ∃ B, HasSobolevBound S.T k B X.b) ∧
        IsSlabBounded T₀ X.U ∧ IsSlabSobolev T₀ (gpResidual S.ε T₀ X.U) ∧
        ∀ t ∈ Icc 0 T₀, MeasureTheory.MemLp (fderiv ℝ (X.U · t)) 2 ∧
          MeasureTheory.MemLp (fun x ↦ 1 - ‖X.U x t‖ ^ 2) 2) :
    IsSlabSobolev T₀ (gpResidual S.ε T₀ (X K).U) := by
  have hRegular (k : ℕ) (hk : k ≤ K) : IsOuterRegular S.T (X k).α ∧
      IsOuterRegular S.T (X k).β ∧ (∀ j, ∃ B, HasSobolevBound S.T j B (X k).β) := by
    induction k with
    | zero =>
      rw [hα₀,hβ₀]
      exact ⟨(regular_zero hT).1,regular_zero hT⟩
    | succ k ih =>
      have hk' : k < K := by omega
      obtain ⟨hα,hβ,hβs⟩ := ih hk'.le
      obtain ⟨ha,hb,hbs,_⟩ := hReg (hA k) (hX k hk'.le) hα hβ hβs
      rw [(hStep k hk').1,(hStep k hk').2]
      exact ⟨regular_add hT hα ha,regular_add hT hβ hb,regular_sobolev_add hT hβ hb hβs hbs⟩
  obtain ⟨ha,hb,hbs⟩ := hRegular K le_rfl
  exact (hReg (hA K) (hX K le_rfl) ha hb hbs).2.2.2.2.1

end GPFilament.TerminalBackground
