/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Geometry.EmbeddedFamilies
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Stability of the chord bound of a closed curve -/

@[expose] public section

open Set Function Metric Filter
open scoped Topology InnerProductSpace

noncomputable section

namespace GPFilament.Prelim

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private theorem short_rep (L s a : ℝ) :
    ∃ d : ℝ, ((a + d : ℝ) : AddCircle L) = (s : AddCircle L) ∧
      |d| = ‖((s - a : ℝ) : AddCircle L)‖ := by
  let d := s - a - (round (L⁻¹ * (s - a)) : ℝ) * L
  refine ⟨d, ?_, (AddCircle.norm_eq L).symm⟩
  have hd : (d : AddCircle L) = ((s - a : ℝ) : AddCircle L) := by
    dsimp [d]
    simp only [← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, sub_zero]
  rw [AddCircle.coe_add, hd, AddCircle.coe_sub]
  abel

private theorem increment_bound {f : ℝ → ℝ³} (hf : Differentiable ℝ f) {K : ℝ}
    (hK : ∀ s, ‖deriv f s‖ ≤ K) (s t : ℝ) : ‖f t - f s‖ ≤ K * |t - s| :=
  (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hf s).hasDerivAt.hasDerivWithinAt) (fun s _ => hK s)
    (mem_univ s) (mem_univ t)

/-- If the derivatives of two curves differ by at most `δ`, the constant of the chord bound changes by at most `δ`. -/
theorem chordArc_of_close {L c δ : ℝ} (hL : 0 < L) {γ γ' : ℝ → ℝ³} (hγ : ContDiff ℝ 1 γ)
    (hγ' : ContDiff ℝ 1 γ') (hp : Periodic γ L) (hp' : Periodic γ' L)
    (hd : ∀ s, ‖deriv γ' s - deriv γ s‖ ≤ δ)
    (h : ∀ s s' : ℝ, c * ‖((s - s' : ℝ) : AddCircle L)‖ ≤ ‖γ s - γ s'‖) :
    ∀ s s' : ℝ, (c - δ) * ‖((s - s' : ℝ) : AddCircle L)‖ ≤ ‖γ' s - γ' s'‖ := by
  intro s a
  let : Fact (0 < L) := ⟨hL⟩
  obtain ⟨d, hd', hdist⟩ := short_rep L s a
  let f := γ' - γ
  have ha := hγ.differentiable (by norm_num)
  have ha' := hγ'.differentiable (by norm_num)
  have hb (s : ℝ) : ‖deriv f s‖ ≤ δ := by
    simpa only [f, deriv_sub (ha' s) (ha s)] using hd s
  have he := increment_bound (ha'.sub ha) hb a (a+d)
  rw [add_sub_cancel_left, hdist] at he
  change ‖(γ' (a+d) - γ (a+d)) - (γ' a - γ a)‖ ≤ _ at he
  have hshift : γ (a+d) = γ s := congrArg hp.lift hd'
  have hshift' : γ' (a+d) = γ' s := congrArg hp'.lift hd'
  rw [hshift, hshift'] at he
  have he' : (γ' s - γ s) - (γ' a - γ a) = (γ' s - γ' a) - (γ s - γ a) := by abel
  rw [he'] at he
  have hh := norm_le_norm_sub_add (γ s - γ a) (γ' s - γ' a)
  rw [norm_sub_rev (γ s - γ a)] at hh
  linarith [h s a]

end GPFilament.Prelim
