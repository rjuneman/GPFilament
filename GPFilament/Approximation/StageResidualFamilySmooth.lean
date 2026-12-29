/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageResidualFamilyJets
public import GPFilament.Approximation.CutSource

/-! # Joint smoothness of the Gross–Pitaevskii residual -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff Laplacian

namespace GPFilament.StageResidualFamily

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Set.Icc (0 : ℝ) T)
local notation "e" j => EuclideanSpace.single (j : Fin 3) (1 : ℝ)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem residual_smooth {V : Set P} (hV : UniqueDiffOn ℝ V) {ε T : ℝ} (hT : 0 < T)
    {F : P → ℝ³ → ℝ → ℂ} (hF : Smooth V T F) :
    Smooth V T (fun p ↦ gpResidual ε T (F p)) := by
  have hLap : Smooth V T (fun p x t ↦ (Δ (F p · t)) x) := by
    have H : ContDiffOn ℝ ∞
        (fun z : P × ℝ³ × ℝ ↦ ∑ j : Fin 3,
          fderiv ℝ (fun y ↦ fderiv ℝ (F z.1 · z.2.2) y (e j)) z.2.1 (e j)) (V ×ˢ slab T) :=
      ContDiffOn.sum (fun j _ ↦ (hF.space hV hT (e j)).space hV hT (e j))
    refine H.congr (fun z hz ↦ ?_)
    let f (x : ℝ³) := F z.1 x z.2.2
    have hf : ContDiff ℝ ∞ f := contDiffOn_univ.mp (show ContDiffOn ℝ ∞ f univ from (hF.slice hz.1).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn (fun x _ ↦ ⟨mem_univ x,hz.2.2⟩))
    change (Δ f) z.2.1 = ∑ j : Fin 3, fderiv ℝ (fun y ↦ fderiv ℝ f y (e j)) z.2.1 (e j)
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin 3) ℝ)]
    apply Finset.sum_congr rfl
    intro j _
    rw [EuclideanSpace.basisFun_apply,iteratedFDeriv_two_apply]
    have H := ((ContinuousLinearMap.apply ℝ ℂ (e j)).hasFDerivAt.comp z.2.1
      ((hf.fderiv_right (m := 1) (by simp)).differentiable (by simp) z.2.1).hasFDerivAt).fderiv
    have H' := (congrArg (fun D : ℝ³ →L[ℝ] ℂ ↦ D (e j)) H).symm
    change fderiv ℝ (fderiv ℝ f) z.2.1 (e j) (e j) =
      fderiv ℝ (fun y ↦ fderiv ℝ f y (e j)) z.2.1 (e j) at H'
    simpa only [Matrix.cons_val_zero,Matrix.cons_val_one] using H'
  have hf : ContDiffOn ℝ ∞ (fun z : P × ℝ³ × ℝ ↦ F z.1 z.2.1 z.2.2) (V ×ˢ slab T) := hF
  have hnorm := (contDiff_norm_sq (𝕜 := ℝ) (E := ℂ)).comp_contDiffOn hf
  exact (((hF.rate hV hT).const_smul Complex.I).const_smul (ε ^ 2 * |Real.log ε|)).add
    (hLap.const_smul (ε ^ 2)) |>.add ((contDiffOn_const.sub hnorm).smul hf)

end GPFilament.StageResidualFamily

end
