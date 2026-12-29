/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerResidualVortexDrift
public import GPFilament.Approximation.InnerFieldValueBounds
public import GPFilament.Approximation.InnerFieldExteriorSymbol
public import GPFilament.Approximation.UpdateProfiles

/-! # Uniform core-coordinate symbols for the normalized residual -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.FirstApproximation

open WaveResidual SymbolCalculus ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem residual_symbol {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    ∃ B ≥ 0, ∀ {K : Set P} {R A : ℝ} {f : Family P}, UniqueDiffOn ℝ K → 5 ≤ R →
      0 ≤ A → IsFieldSymbol w n A (-2) 0 (uSet K) R f →
      IsSymbol n (B*A) 0 (uSet K) (ball 0 R) f := by
  obtain ⟨C,hC,hW⟩ := vortex_weighted_symbol (Q := ℝ × P) hw n
  let B₀ := (2:ℝ)^n*C*(‖Complex.ofRealCLM‖+‖Complex.ofRealCLM‖)
  let B := max 1 B₀
  have hB : 0 ≤ B := zero_le_one.trans (le_max_left _ _)
  refine ⟨B,hB,?_⟩
  intro K R A f hK hR hA hf
  let S := uSet K
  let V := {y : ℝ² | 3 < ‖y‖ ∧ ‖y‖ < R}
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hK
  have hsub : V ⊆ {y : ℝ² | 1 < ‖y‖ ∧ ‖y‖ < R} := fun y hy ↦ ⟨(by norm_num : (1:ℝ)<3).trans hy.1,hy.2⟩
  have hphase := restrict_normal hf.phase hV hsub
  have hi := restrict_normal hf.amplitude hV hsub
  have hr : IsSymbol n A 0 S V _ := Envelope.toSymbol ((Envelope.ofSymbol hphase).mono (by
    intro y hy
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (one_le_scale y) (by norm_num)) hA))
  let Li : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
  have hLi : ‖Li‖ = ‖Complex.ofRealCLM‖ := by simp [Li,norm_smul]
  have hΨ := (SymbolCalculus.linear Complex.ofRealCLM hS hV hr).add hS hV (SymbolCalculus.linear Li hS hV hi)
  have hΨ' : IsSymbol n ((‖Complex.ofRealCLM‖+‖Complex.ofRealCLM‖)*A) 0 S V
      (fun v y ↦ GLSolvability.psi w (f v) y) := by
    refine symbol_congr (hΨ.mono le_rfl ?_) ?_
    · rw [hLi,add_mul]
    · intro z hz
      change ((GLSolvability.psi w (f z.1) z.2).re : ℂ) +
        Complex.I * ((GLSolvability.psi w (f z.1) z.2).im : ℂ) = _
      rw [mul_comm Complex.I]
      exact Complex.re_add_im _
  have W := Envelope.ofSymbol (hW hS hV (fun _ hy ↦ hy.1))
  have V' : IsSymbol n (B*A) 0 S V f := Envelope.toSymbol
    ((((W.scalar hS hV Complex.I).mul hS hV (Envelope.ofSymbol hΨ')).congr
      (g := f) (by
        intro z hz
        change Complex.I*GLSolvability.vortex w z.2 * (f z.1 z.2/(Complex.I*GLSolvability.vortex w z.2)) = f z.1 z.2
        have h0 := hw.toGL.vortex_ne_zero (norm_pos_iff.mp ((by norm_num : (0:ℝ) < 3).trans hz.2.1))
        rw [mul_comm (Complex.I * GLSolvability.vortex w z.2),
          div_mul_cancel₀ _ (mul_ne_zero Complex.I_ne_zero h0)])).mono (by
          intro y hy
          simp only [Complex.norm_I,one_mul,Real.rpow_zero,mul_one]
          calc
            _ = B₀*A := by unfold B₀; ring
            _ ≤ B*A := mul_le_mul_of_nonneg_right (le_max_right _ _) hA
            _ = _ := rfl))
  have U' : IsSymbol n (B*A) 0 S (ball 0 5) f :=
    hf.core.mono le_rfl (le_mul_of_one_le_left hA (le_max_left _ _))
  apply restrict_normal (union_normal U' V' isOpen_ball hV) isOpen_ball
  intro y hy
  by_cases h : ‖y‖ < 5
  · exact Or.inl (mem_ball_zero_iff.mpr h)
  · exact Or.inr ⟨(by norm_num : (3:ℝ)<5).trans_le (le_of_not_gt h),mem_ball_zero_iff.mp hy⟩

end GPFilament.FirstApproximation
