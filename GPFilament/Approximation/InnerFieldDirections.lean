/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.UpdateOperatorBounds
public import GPFilament.Approximation.InnerFieldSymbol

/-! # Directional and core symbol estimates for the stage operator -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament.InnerField

open ProfileUpdate SymbolCalculus WaveResidual

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {P F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem directional_symbol {K : Set P} {V : Set ℝ²} {B p : ℝ} {n : ℕ} {f : Family P}
    (hK : UniqueDiffOn ℝ K) (hV : IsOpen V) (hB : 0 ≤ B)
    {τ : P} (hτ : ‖τ‖ ≤ 1) (hf : IsSymbol (n+1) B p (uSet K) V f) (i : Direction) :
    IsSymbol n B (p-i.normalCount) (uSet K) V (D K τ i f) := by
  let S := uSet K
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hK
  have eval {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : E) (hu : ‖u‖ ≤ 1) :
      ‖ContinuousLinearMap.apply ℝ ℂ u‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ ?_
    exact (T.le_opNorm u).trans ((mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans_eq (by ring))
  cases i with
  | along =>
    let e : ℝ × P := (1,0)
    have H := SymbolCalculus.linear (ContinuousLinearMap.apply ℝ ℂ e) hS hV (hf.fderiv_param hS hV)
    have he : ‖e‖ ≤ 1 := by simp [e,Prod.norm_def]
    simp only [Direction.normalCount,Nat.cast_zero,sub_zero]
    exact symbol_congr (H.mono le_rfl (mul_le_of_le_one_left hB (eval _ he)))
      (fun z hz ↦ (along_eq_paramOp hK hV hf.smooth hz.1 hz.2).symm)
  | time =>
    let e : ℝ × P := (0,τ)
    have H := SymbolCalculus.linear (ContinuousLinearMap.apply ℝ ℂ e) hS hV (hf.fderiv_param hS hV)
    have he : ‖e‖ ≤ 1 := by simpa [e,Prod.norm_def] using hτ
    simp only [Direction.normalCount,Nat.cast_zero,sub_zero]
    exact symbol_congr (H.mono le_rfl (mul_le_of_le_one_left hB (eval _ he)))
      (fun z hz ↦ (time_eq_paramOp hK hV hf.smooth hz.1 hz.2 τ).symm)
  | normal j =>
    let e : ℝ² := EuclideanSpace.single j 1
    have H := SymbolCalculus.linear (ContinuousLinearMap.apply ℝ ℂ e) hS hV (hf.fderiv_normal hS hV)
    simp only [Direction.normalCount,Nat.cast_one]
    change IsSymbol n B (p-1) S V (fun v y ↦ (ContinuousLinearMap.apply ℝ ℂ e) (fderiv ℝ (f v) y))
    exact
      (H.mono le_rfl (mul_le_of_le_one_left hB (eval _ (EuclideanSpace.orthonormal_single.1 j).le)))

theorem core_forget_order {K : Set P} {n : ℕ} {B p : ℝ} {f : P → ℝ² → F}
    (hB : 0 ≤ B) (hf : IsSymbol n B p K (ball 0 5) f) :
    IsSymbol n (B*(6:ℝ)^max p 0) 0 K (ball 0 5) f := by
  simpa only [sub_zero,show (1:ℝ)+5 = 6 by norm_num] using hf.weaken (p' := 0) hB (by norm_num : (0:ℝ) ≤ 5) (Subset.rfl : ball (0:ℝ²) 5 ⊆ ball 0 5)

theorem normal_sub_axis {K : Set P} {τ : P} {V : Set ℝ²} {f g : Family P} {β : ℝ × P → ℂ}
    (hV : IsOpen V) (he : ∀ v ∈ uSet K, ∀ y ∈ V, f v y = β v + g v y)
    (j : Fin 2) :
    EqOn (uncurry (D K τ (.normal j) f)) (uncurry (D K τ (.normal j) g)) (uSet K ×ˢ V) := by
  intro z hz
  have H : f z.1 =ᶠ[𝓝 z.2] fun y ↦ β z.1 + g z.1 y := (show ∀ᶠ y in 𝓝 z.2, y ∈ V from hV.mem_nhds hz.2).mono (he z.1 hz.1)
  change fderiv ℝ (f z.1) z.2 (EuclideanSpace.single j 1) =
    fderiv ℝ (g z.1) z.2 (EuclideanSpace.single j 1)
  rw [H.fderiv_eq,fderiv_const_add]

end GPFilament.InnerField
