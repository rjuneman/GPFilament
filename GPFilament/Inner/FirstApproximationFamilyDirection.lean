/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageResidualFamilyTransfer

/-! # Coordinate rescaling and joint tensor bounds from unit directions -/

@[expose] public noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.FirstApproximationFamily

open PhaseKernel

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Recover a positive-order tensor estimate from bounds on every unit directional derivative. -/
theorem derivative_jet_bound {S : Set X} {f : X → E} {C : ℝ} {n : ℕ}
    (hu : UniqueDiffOn ℝ S) (hf : ContDiffOn ℝ ∞ f S) (hC : 0 ≤ C)
    (h : ∀ a : X, ‖a‖ ≤ 1 → JetBound n S (fun z ↦ fderivWithin ℝ f S z a) C)
    {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n+1) {x : X} (hx : x ∈ S) :
    ‖iteratedFDerivWithin ℝ k f S x‖ ≤ C := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  have hj : j ≤ n := by omega
  rw [Nat.add_comm 1 j,← norm_iteratedFDerivWithin_fderivWithin hu hx]
  have H := StageResidualFamily.operator_jet_of_unit hu hC
    (hf.fderivWithin hu (by simp : (∞:ℕ∞ω)+1 ≤ ∞)) h
  exact H.bound j hj x hx

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Fiber" => ℝ × ℝ²

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

def scaleTime (ε : ℝ) : (ℝ × P) →L[ℝ] (ℝ × P) :=
  (ε • fst ℝ ℝ P).prod (snd ℝ ℝ P)

def scaleInput (ε : ℝ) : (Fiber × (ℝ × P)) →L[ℝ] (Fiber × (ℝ × P)) :=
  (ε • fst ℝ Fiber (ℝ × P)).prod ((scaleTime ε).comp (snd ℝ Fiber (ℝ × P)))

abbrev scaledDomain (V : Set P) (T ε : ℝ) : Set (ℝ³ × (ℝ × P)) :=
  univ ×ˢ (Icc 0 (T/ε) ×ˢ V)

def physicalScale (ε : ℝ) : (ℝ³ × (ℝ × P)) →L[ℝ] (ℝ³ × (ℝ × P)) :=
  (ε • fst ℝ ℝ³ (ℝ × P)).prod ((scaleTime ε).comp (snd ℝ ℝ³ (ℝ × P)))

theorem scaleTime_mem {V : Set P} {ε T : ℝ} (hε : 0 < ε) :
    MapsTo (scaleTime ε) (Icc 0 (T/ε) ×ˢ V) (Icc 0 T ×ˢ V) := by
  intro z hz
  change (ε*z.1,z.2) ∈ Icc 0 T ×ˢ V
  exact ⟨⟨mul_nonneg hε.le hz.1.1,by
    rw [mul_comm]; exact (le_div_iff₀ hε).mp hz.1.2⟩,hz.2⟩

end GPFilament.FirstApproximationFamily

end
