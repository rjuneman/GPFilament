/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.ParamJetCalculus
import GPFilament.Phase.Derivatives

/-! # Bounds for mixed space-time and parameter derivatives -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament

open PhaseKernel

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Slab" T => Set.prod (Set.univ : Set ℝ³) (Set.Icc (0 : ℝ) T)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {V : Set P} {T : ℝ} {f : P → ℝ³ → ℝ → ℝ}

/-- Taking a unit-direction parameter jet and then a slab derivative costs at most
the norm of the joint derivative of the sum of the two orders. -/
theorem norm_iteratedFDerivWithin_paramJet_le (hf : IsSmoothSlabFamily V T f)
    (hV : UniqueDiffOn ℝ V) (hT : 0 < T) {p : P} (hp : p ∈ V) (x : ℝ³)
    {t : ℝ} (ht : t ∈ Icc 0 T) (j k : ℕ) (v : Fin j → P) (hv : ∀ i, ‖v i‖ ≤ 1) :
    ‖iteratedFDerivWithin ℝ k (uncurry (paramJet V f j v p)) (Slab T) (x,t)‖ ≤
      ‖iteratedFDerivWithin ℝ (j+k) (fun z : P × ℝ³ × ℝ ↦ f z.1 z.2.1 z.2.2)
        (V ×ˢ Slab T) (p,x,t)‖ := by
  let S := V ×ˢ Slab T
  let F (z : P × ℝ³ × ℝ) := f z.1 z.2.1 z.2.2
  let D := iteratedFDerivWithin ℝ j F S
  let A := freezeLeft (J := ℝ³ × ℝ) p
  let w (i : Fin j) : P × ℝ³ × ℝ := (v i,0,0)
  let L : ((P × ℝ³ × ℝ) [×j]→L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousMultilinearMap.apply ℝ _ ℝ w
  have hu : UniqueDiffOn ℝ (Slab T) := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have hS : UniqueDiffOn ℝ S := hV.prod hu
  have hpt : (x,t) ∈ Slab T := ⟨mem_univ _,ht⟩
  have hA : MapsTo A (Slab T) S := fun y hy ↦ ⟨hp,hy⟩
  have hAn : ‖A.contLinear‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ P (ℝ³ × ℝ)
  have hLn : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun B ↦ ?_
    have hw : ∀ i, ‖w i‖ ≤ 1 := fun i ↦ by simpa [w,Prod.norm_def] using hv i
    exact (B.le_opNorm w).trans (by
      rw [one_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hw i)))
  have he : EqOn (uncurry (paramJet V f j v p)) (L ∘ D ∘ A) (Slab T) :=
    fun y hy ↦ paramJet_eq_joint hf hV hT j v hp y.1 hy.2
  have hd := iterated_smooth hS hf j
  rw [he.iteratedFDerivWithin k hpt]
  calc
    _ ≤ ‖iteratedFDerivWithin ℝ k (D ∘ A) (Slab T) (x,t)‖ :=
      (L.norm_iteratedFDerivWithin_comp_left ((hd.comp A.contDiff.contDiffOn hA) _ hpt) hu hpt
        (by simp : (k : ℕ∞ω) ≤ ∞)).trans (mul_le_of_le_one_left (norm_nonneg _) hLn)
    _ ≤ ‖iteratedFDerivWithin ℝ k D S (p,x,t)‖ :=
      (affine_iterated_bound A hS hu hA hpt (hd.of_le (by simp))).trans
        (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hAn))
    _ = _ := norm_iterated_iterated hS ⟨hp,hpt⟩ hf k j

end GPFilament

end
