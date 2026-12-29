/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerFieldGlobalSymbols

/-! # Uniform jets of nonpositive-order symbols in the core variables -/

@[expose] public noncomputable section

open Set Metric Function GLSolvability ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.StageResidual

open PhaseKernel SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {Q E : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Passing from the normalized symbol at a point to the core coordinates scales the normal directions by at most one. -/
theorem symbol_jet {n : ℕ} {B p : ℝ} {S : Set Q} {U : Set ℝ²}
    {f : Q → ℝ² → E} (hp : p ≤ 0) (hB : 0 ≤ B)
    (hS : UniqueDiffOn ℝ S) (hU : IsOpen U) (hf : IsSymbol n B p S U f) :
    JetBound n (S ×ˢ U) (uncurry f) B := by
  refine ⟨hB,hf.smooth,?_⟩
  intro k hk q hq
  let y := q.2
  let r := scale y
  have hr : 0 < r := scale_pos y
  let L : (Q × ℝ²) →L[ℝ] (Q × ℝ²) := (fst ℝ Q ℝ²).prod (r⁻¹ • snd ℝ Q ℝ²)
  let A := L.toContinuousAffineMap + ContinuousAffineMap.const ℝ (Q × ℝ²) (0,-(r⁻¹ • y))
  have hA (z : Q × ℝ²) : A z = (z.1,r⁻¹ • (z.2-y)) := by
    change (z.1+0,r⁻¹ • z.2 + -(r⁻¹ • y)) = _
    rw [add_zero,smul_sub,sub_eq_add_neg]
  have hAz : rescale y ∘ A = id := by
    funext z
    rw [comp_apply,hA]
    change (z.1,y+r • (r⁻¹ • (z.2-y))) = z
    rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul,add_sub_cancel]
  have hAq : A q = (q.1,0) := by
    rw [hA,show y = q.2 from rfl,sub_self,smul_zero]
  have hm : MapsTo A (S ×ˢ U) (domain S U y) := fun z hz ↦ by
    have H := congrFun hAz z
    refine ⟨(congrArg Prod.fst H).symm ▸ hz.1,?_⟩
    change (rescale y (A z)).2 ∈ U
    rw [show rescale y (A z) = z from H]
    exact hz.2
  have hL : ‖A.contLinear‖ ≤ 1 := by
    change ‖L+0‖ ≤ 1
    rw [add_zero]
    refine opNorm_le_bound _ zero_le_one fun z ↦ ?_
    change ‖(z.1,r⁻¹ • z.2)‖ ≤ 1*‖z‖
    rw [one_mul,Prod.norm_def,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact max_le_max le_rfl (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (one_le_scale y)))
  have hb := affine_iterated_bound A (domain_uniqueDiff hS hU y) (hS.prod hU.uniqueDiffOn)
    hm hq ((smooth_rescale hf.smooth y).of_le (by simp : (k : ℕ∞ω) ≤ ∞))
  have he : (uncurry f ∘ rescale y) ∘ A = uncurry f := by rw [Function.comp_assoc,hAz,comp_id]
  rw [he,hAq] at hb
  exact (hb.trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL))).trans
    ((symbol_bound hf hq.1 hq.2 hk).trans (mul_le_of_le_one_right hB
      ((Real.rpow_le_rpow_of_exponent_le (one_le_scale y) hp).trans_eq (Real.rpow_zero _))))

/-- The cut core residual uses a fixed disc, so its phase and amplitude orders can be converted to a common jet bound there. -/
theorem core_symbol_jet {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    ∃ C ≥ 0, ∀ {T R B : ℝ} {f : (ℝ × ℝ) → ℝ² → ℂ},
      0 < T → 9 ≤ R → 0 ≤ B →
      IsFieldSymbol w n B (-1) 0 (univ ×ˢ Icc 0 T) R f →
      JetBound n ((univ ×ˢ Icc 0 T) ×ˢ ball 0 9) (uncurry f) (C*B) := by
  obtain ⟨C,hC,hField⟩ := InnerField.complex_field_symbol (P := ℝ) hw n
  refine ⟨10*C,by positivity,?_⟩
  intro T R B f hT hR hB hf
  let V := {y : ℝ² | 1 < ‖y‖ ∧ ‖y‖ < 9}
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hsub : V ⊆ {y : ℝ² | 1 < ‖y‖ ∧ ‖y‖ < R} :=
    fun _ hy ↦ ⟨hy.1,hy.2.trans_le hR⟩
  have hdisc : V ⊆ ball (0:ℝ²) 9 := fun _ hy ↦ mem_ball_zero_iff.mpr hy.2
  have hphase := (restrict_normal hf.phase hV hsub).weaken (p' := 0) hB (by norm_num) hdisc
  have hamp := (restrict_normal hf.amplitude hV hsub).weaken (p' := -1) hB (by norm_num) hdisc
  have h : IsFieldSymbol w n (10*B) 0 (-1) (univ ×ˢ Icc 0 T) 9 f := by
    refine ⟨hf.core.mono le_rfl (by linarith),?_,?_⟩
    · have hphase₀ : IsSymbol n B 0 (univ ×ˢ Icc 0 T) V
        (fun v y ↦ (GLSolvability.psi w (f v) y).re) := by
        simpa only [sub_zero,max_eq_right (by norm_num : (-1:ℝ) ≤ 0),Real.rpow_zero,mul_one] using hphase
      exact hphase₀.mono le_rfl (by linarith)
    · simpa only [zero_sub,neg_neg,max_eq_left (by norm_num : (0:ℝ) ≤ 1),Real.rpow_one,
        show (1:ℝ)+9 = 10 by norm_num,mul_comm B] using hamp
  have hK := uniqueDiffOn_Icc hT
  have H := hField hK (by norm_num) (by positivity) h
  convert symbol_jet le_rfl (show 0 ≤ C*(10*B) by positivity)
    (uniqueDiffOn_univ.prod hK) isOpen_ball H using 1
  ring

/-- The tube residual has an amplitude of order zero. One factor of the tube radius converts it to the complex profile bound. -/
theorem tube_residual_symbol_jet {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    ∃ C ≥ 0, ∀ {T R B : ℝ} {f : (ℝ × ℝ) → ℝ² → ℂ},
      0 < T → 5 ≤ R → 0 ≤ B →
      IsFieldSymbol w n B (-1) 0 (univ ×ˢ Icc 0 T) R f →
      JetBound n ((univ ×ˢ Icc 0 T) ×ˢ ball 0 R) (uncurry f) (C*(B*(1+R))) := by
  obtain ⟨C,hC,hField⟩ := InnerField.complex_field_symbol (P := ℝ) hw n
  refine ⟨C,hC,?_⟩
  intro T R B f hT hR hB hf
  let V := {y : ℝ² | 1 < ‖y‖ ∧ ‖y‖ < R}
  have hdisc : V ⊆ ball (0:ℝ²) R := fun _ hy ↦ mem_ball_zero_iff.mpr hy.2
  have hR₀ : 0 ≤ R := by linarith
  have hBR : B ≤ B*(1+R) := le_mul_of_one_le_right hB (le_add_of_nonneg_right hR₀)
  have hphase := hf.phase.weaken (p' := 0) hB hR₀ hdisc
  have hamp := hf.amplitude.weaken (p' := -1) hB hR₀ hdisc
  have h : IsFieldSymbol w n (B*(1+R)) 0 (-1) (univ ×ˢ Icc 0 T) R f := by
    refine ⟨hf.core.mono le_rfl hBR,?_,?_⟩
    · have hphase₀ : IsSymbol n B 0 (univ ×ˢ Icc 0 T) V
        (fun v y ↦ (GLSolvability.psi w (f v) y).re) := by
        simpa only [sub_zero,max_eq_right (by norm_num : (-1:ℝ) ≤ 0),Real.rpow_zero,mul_one] using hphase
      exact hphase₀.mono le_rfl hBR
    · simpa only [zero_sub,neg_neg,max_eq_left (by norm_num : (0:ℝ) ≤ 1),Real.rpow_one] using hamp
  have hK := uniqueDiffOn_Icc hT
  exact symbol_jet le_rfl (by positivity) (uniqueDiffOn_univ.prod hK) isOpen_ball
    (hField hK hR (by positivity) h)

end GPFilament.StageResidual
