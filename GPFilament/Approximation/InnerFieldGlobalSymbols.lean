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

/-! # Symbols of the correction and its logarithm on the full inner disc -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.InnerField

open WaveResidual SymbolCalculus ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem complex_field_symbol {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    ∃ B ≥ 0, ∀ {K : Set P} {R A : ℝ} {f : Family P}, UniqueDiffOn ℝ K → 5 ≤ R →
      0 ≤ A → IsFieldSymbol w n A 0 (-1) (uSet K) R f →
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
  have hr := restrict_normal hf.phase hV hsub
  have hi := restrict_normal hf.amplitude hV hsub
  have hi' : IsSymbol n A 0 S V _ := Envelope.toSymbol ((Envelope.ofSymbol hi).mono (by
    intro y hy
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (one_le_scale y) (by norm_num)) hA))
  let Li : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
  have hLi : ‖Li‖ = ‖Complex.ofRealCLM‖ := by simp [Li,norm_smul]
  have hΨ := (SymbolCalculus.linear Complex.ofRealCLM hS hV hr).add hS hV (SymbolCalculus.linear Li hS hV hi')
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

theorem vortex_family_symbol {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    ∃ B ≥ 0, ∀ {K : Set P} {R : ℝ}, UniqueDiffOn ℝ K →
      IsSymbol n B 0 (uSet K) (ball 0 R) (vortexFamily w) := by
  obtain ⟨A,hA,hCore⟩ := core_fixed_symbol (Q := ℝ × P) hw.toGL.contDiff_vortex n
  obtain ⟨B,hB,hOut⟩ := vortex_weighted_symbol (Q := ℝ × P) hw n
  refine ⟨max A B,hA.trans (le_max_left _ _),?_⟩
  intro K R hK
  let S := uSet K
  let V := {y : ℝ² | 3 < ‖y‖ ∧ ‖y‖ < R}
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hK
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hU' := (hCore hS).mono le_rfl (le_max_left _ B)
  have hV' := (hOut hS hV (fun _ hy ↦ hy.1)).mono le_rfl (le_max_right A _)
  apply restrict_normal (union_normal hU' hV' isOpen_ball hV) isOpen_ball
  intro y hy
  by_cases h : ‖y‖ < 5
  · exact Or.inl (mem_ball_zero_iff.mpr h)
  · exact Or.inr ⟨(by norm_num : (3:ℝ)<5).trans_le (le_of_not_gt h),mem_ball_zero_iff.mp hy⟩

theorem compact_symbol_map {Q E F : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} (hg : ContDiff ℝ ∞ g)
    (n : ℕ) (H : ℝ) :
    ∃ C ≥ 0, ∀ {S : Set Q} {V : Set ℝ²} {A : ℝ} {f : Q → ℝ² → E},
      UniqueDiffOn ℝ S → IsOpen V → 1 ≤ A → IsSymbol n A 0 S V f →
      (∀ v ∈ S, ∀ y ∈ V, ‖f v y‖ ≤ H) →
      IsSymbol n (C*A^n) 0 S V (fun v y ↦ g (f v y)) := by
  obtain ⟨C,hC,h⟩ := PhaseKernel.compact_model_bound isOpen_univ
    (isCompact_closedBall (0:E) H) (subset_univ _) hg.contDiffOn n
  refine ⟨n.factorial*C,by positivity,?_⟩
  intro S V A f hS hV hA hf hH
  have hf' : Envelope n S V f (fun _ ↦ A) := by
    simpa only [Real.rpow_zero,mul_one] using Envelope.ofSymbol hf
  have H' := Envelope.compUniform (U := univ) isOpen_univ hg.contDiffOn hA hC hS hV hf'
    (mapsTo_univ _ _) (fun v hv y hy i hi ↦ h i hi _ (mem_closedBall_zero_iff.mpr (hH v hv y hy)))
  apply Envelope.toSymbol
  simpa only [Real.rpow_zero,mul_one] using H'

theorem reciprocal_vortex_symbol {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    ∃ B ≥ 0, ∀ {K : Set P} {V : Set ℝ²}, UniqueDiffOn ℝ K → IsOpen V →
      (∀ y ∈ V, 3 < ‖y‖) → IsSymbol n B 0 (uSet K) V (fun _ y ↦ (GLSolvability.vortex w y)⁻¹) := by
  have h₀ := hw.pos (by norm_num : (0:ℝ) < 1)
  obtain ⟨C,hC,h⟩ := compact_symbol_map (Q := ℝ × P) (reciprocal_smooth h₀) n 1
  obtain ⟨A,hA,hv⟩ := vortex_weighted_symbol (Q := ℝ × P) hw n
  let B := max 1 A
  refine ⟨C*B^n,by positivity,?_⟩
  intro K V hK hV hV'
  have hu : UniqueDiffOn ℝ (uSet K) := uniqueDiffOn_univ.prod hK
  have H := h hu hV (le_max_left 1 A) ((hv hu hV hV').mono le_rfl (le_max_right _ _))
    (fun v hv y hy ↦ vortex_norm_le_one hw y)
  refine symbol_congr H ?_
  intro z hz
  have hy : 1 ≤ ‖z.2‖ := (by norm_num : (1:ℝ) ≤ 3).trans (hV' _ hz.2).le
  have hne := norm_pos_iff.mp (zero_lt_one.trans_le hy)
  exact reciprocal_eq h₀ (by
    rw [hw.toGL.norm_vortex_eq hne]
    exact hw.toGL.strictMonoOn.monotoneOn (by norm_num) (zero_le_one.trans hy) hy)

theorem correction_parts_symbol {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    ∃ C ≥ 0, ∀ {K : Set P} {R A : ℝ} {f : Family P}, UniqueDiffOn ℝ K → 5 ≤ R →
      0 ≤ A → IsSymbol n A 0 (uSet K) (ball 0 R) f →
      IsSymbol n (C*A) 0 (uSet K) (ball 0 R) (cutPart f) ∧
      IsSymbol n (C*A) 0 (uSet K) (ball 0 R) (logFamily w f) := by
  obtain ⟨B,hB,hCut⟩ := core_fixed_symbol (Q := ℝ × P)
    (Complex.ofRealCLM.contDiff.comp coreCut_smooth) n
  obtain ⟨D,hD,hLog⟩ := core_fixed_symbol (Q := ℝ × P) (logCoeff_smooth hw) n
  obtain ⟨E,hE,hInv⟩ := reciprocal_vortex_symbol (P := P) hw n
  let C := (2:ℝ)^n*max B (max D E)
  refine ⟨C,by unfold C; positivity,?_⟩
  intro K R A f hK hR hA hf
  let S := uSet K
  let V := exteriorDisc R
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hK
  have hV := exteriorDisc_open R
  have hU : IsOpen (ball (0:ℝ²) 5) := isOpen_ball
  have fU := Envelope.ofSymbol (restrict_normal hf hU (ball_subset_ball hR))
  have fV := Envelope.ofSymbol (restrict_normal hf hV (exteriorDisc_subset R))
  have hscale {D' : ℝ} (hD' : D' ≤ max B (max D E)) (y : ℝ²) :
      2^n*(D'*scale y^(0:ℝ))*(A*scale y^(0:ℝ)) ≤ C*A*scale y^(0:ℝ) := by
    simp only [Real.rpow_zero,mul_one,C]
    gcongr
  have hCover : ball (0:ℝ²) R ⊆ ball 0 5 ∪ V := by
    intro y hy
    by_cases h : ‖y‖ < 5
    · exact Or.inl (mem_ball_zero_iff.mpr h)
    · exact Or.inr ⟨(by norm_num : (3:ℝ) < 5).trans_le (le_of_not_gt h),mem_ball_zero_iff.mp hy⟩
  have hCutU : IsSymbol n (C*A) 0 S (ball 0 5) (cutPart f) := Envelope.toSymbol
    ((((Envelope.ofSymbol (hCut hS)).mul hS hU fU).congr (fun _ _ ↦ rfl)).mono
      (fun y hy ↦ hscale (le_max_left _ _) y))
  have hCutV : IsSymbol n (C*A) 0 S V (cutPart f) := Envelope.toSymbol
    (((Envelope.const (Q := ℝ × P) (m := n) (S := S) (D := V) (0:ℂ)).congr
      (fun z hz ↦ (cutPart_outer (V := V) (fun y hy ↦ (by norm_num : (2:ℝ) ≤ 3).trans hy.1.le) K f hz).symm)).mono
        (by intro y hy; simp only [norm_zero,Real.rpow_zero,mul_one]; positivity))
  have hLogU : IsSymbol n (C*A) 0 S (ball 0 5) (logFamily w f) := Envelope.toSymbol
    ((((Envelope.ofSymbol (hLog hS)).mul hS hU fU).congr (by
      intro z hz
      change ((1-coreCut z.2 : ℝ) : ℂ) * (1 / GLSolvability.vortex w z.2) * f z.1 z.2 =
        ((1-coreCut z.2 : ℝ) : ℂ) * (f z.1 z.2 / GLSolvability.vortex w z.2)
      simp only [div_eq_mul_inv,one_mul]
      ring)).mono (fun y hy ↦ hscale ((le_max_left D E).trans (le_max_right B _)) y))
  have hLogV : IsSymbol n (C*A) 0 S V (logFamily w f) := Envelope.toSymbol
    ((((Envelope.ofSymbol (hInv hK hV (fun y hy ↦ hy.1))).mul hS hV fV).congr (by
      intro z hz
      change (GLSolvability.vortex w z.2)⁻¹ * f z.1 z.2 =
        ((1-coreCut z.2 : ℝ) : ℂ) * (f z.1 z.2 / GLSolvability.vortex w z.2)
      rw [coreCut_zero ((by norm_num : (2:ℝ) ≤ 3).trans hz.2.1.le),sub_zero,Complex.ofReal_one,
        one_mul,div_eq_mul_inv,mul_comm])).mono
      (fun y hy ↦ hscale ((le_max_right D E).trans (le_max_right B _)) y))
  exact ⟨restrict_normal (union_normal hCutU hCutV hU hV) isOpen_ball hCover,
    restrict_normal (union_normal hLogU hLogV hU hV) isOpen_ball hCover⟩

theorem global_symbol_to_field {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    ∃ B ≥ 0, ∀ {K : Set P} {R A : ℝ} {f : Family P}, UniqueDiffOn ℝ K → 5 ≤ R →
      0 ≤ A → IsSymbol n A 0 (uSet K) (ball 0 R) f →
      IsFieldSymbol w n (B*A) 0 0 (uSet K) R f := by
  obtain ⟨C,hC,hInv⟩ := reciprocal_vortex_symbol (P := P) hw n
  obtain ⟨D,hPatch⟩ := IsFieldSymbol.of_core (Q := ℝ × P) hw n 0 0
  let c := max 1 ((2:ℝ)^n*C)
  let B := max 0 D*c
  have hc : 0 ≤ c := zero_le_one.trans (le_max_left _ _)
  refine ⟨B,by unfold B; positivity,?_⟩
  intro K R A f hK hR hA hf
  let S := uSet K
  let V := exteriorDisc R
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hK
  have hV := exteriorDisc_open R
  have H := (Envelope.ofSymbol (restrict_normal hf hV (exteriorDisc_subset R))).mul hS hV
    ((Envelope.ofSymbol (hInv hK hV (fun y hy ↦ hy.1))).scalar hS hV (-Complex.I))
  have H' : Envelope n S V (fun v ↦ GLSolvability.psi w (f v)) (fun y ↦ c*A*scale y^(0:ℝ)) :=
    (H.congr (by
      intro z hz
      change f z.1 z.2 * (-Complex.I * (GLSolvability.vortex w z.2)⁻¹) =
        f z.1 z.2 / (Complex.I * GLSolvability.vortex w z.2)
      rw [div_eq_mul_inv,mul_inv,show (Complex.I : ℂ)⁻¹ = -Complex.I from RCLike.inv_I])).mono (by
        intro y hy
        simp only [norm_neg,Complex.norm_I,one_mul,Real.rpow_zero,mul_one]
        calc
          _ = ((2:ℝ)^n*C)*A := by ring
          _ ≤ c*A := mul_le_mul_of_nonneg_right (le_max_right _ _) hA)
  have hp := hPatch hS (mul_nonneg hc hA) hR
    ((restrict_normal hf isOpen_ball (ball_subset_ball hR)).mono le_rfl
      (le_mul_of_one_le_left hA (le_max_left _ _)))
    ((H'.re hS hV).toSymbol) ((H'.im hS hV).toSymbol)
  have hB' : D*(c*A) ≤ B*A := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hc) hA
  exact ⟨hp.core.mono le_rfl hB',hp.phase.mono le_rfl hB',hp.amplitude.mono le_rfl hB'⟩

theorem combine_psi_symbols {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {w : ℝ → ℝ} {S : Set Q} {V : Set ℝ²} {n : ℕ} {A p : ℝ} {f : Q → ℝ² → ℂ}
    (hS : UniqueDiffOn ℝ S) (hV : IsOpen V)
    (hRe : IsSymbol n A p S V (fun v y ↦ (GLSolvability.psi w (f v) y).re))
    (hIm : IsSymbol n A p S V (fun v y ↦ (GLSolvability.psi w (f v) y).im)) :
    IsSymbol n (2*A) p S V (fun v ↦ GLSolvability.psi w (f v)) := Envelope.toSymbol (by
  have H := ((Envelope.ofSymbol hRe).ofReal hS hV).add hS hV
    (((Envelope.ofSymbol hIm).ofReal hS hV).scalar hS hV Complex.I)
  refine (H.congr ?_).mono ?_
  · intro z hz
    change ((GLSolvability.psi w (f z.1) z.2).re : ℂ) +
      Complex.I * ((GLSolvability.psi w (f z.1) z.2).im : ℂ) =
      GLSolvability.psi w (f z.1) z.2
    rw [mul_comm Complex.I]
    exact Complex.re_add_im _
  · intro y hy
    rw [Complex.norm_I,one_mul,two_mul,add_mul])

end GPFilament.InnerField
