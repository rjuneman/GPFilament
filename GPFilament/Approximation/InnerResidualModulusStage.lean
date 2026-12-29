/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerResidualModulusEstimate
public import GPFilament.Approximation.InnerResidualExterior
public import GPFilament.Approximation.WaveResidualDifferential

/-! # The uncut exponent and the matching-modulus estimate for stage data -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.InnerField

open WaveResidual SymbolCalculus ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem uncut_exponent_eq_im {w : ℝ → ℝ} {ε R : ℝ} {Φ : ℝ → P → ℝ² → ℝ} {β : ℝ → P → ℝ} :
    uncutExponent ε Φ β =
      fun v y ↦ Complex.I * ((innerExponent w ε R Φ β v y).im : ℂ) := by
  funext v y
  simp [uncutExponent,innerExponent,Complex.mul_im]

theorem uncut_exponent_smooth {w : ℝ → ℝ} {ε R : ℝ} {Φ : ℝ → P → ℝ² → ℝ} {β : ℝ → P → ℝ}
    {K : Set P} {V : Set ℝ²} (hκ : Smooth K V (innerExponent w ε R Φ β)) :
    Smooth K V (uncutExponent ε Φ β) := by
  rw [uncut_exponent_eq_im (w := w) (R := R)]
  exact contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
    (Complex.imCLM.contDiff.comp_contDiffOn hκ))

theorem uncut_exponent_directions {w : ℝ → ℝ} {ε R : ℝ} {Φ : ℝ → P → ℝ² → ℝ} {β : ℝ → P → ℝ}
    {K : Set P} {V : Set ℝ²} {A p : ℝ} {n : ℕ} {τ : P} {i : Direction}
    (hK : UniqueDiffOn ℝ K) (hV : IsOpen V) (hA : 0 ≤ A)
    (hκ : Smooth K V (innerExponent w ε R Φ β))
    (h : IsSymbol n A p (uSet K) V (D K τ i (innerExponent w ε R Φ β))) :
    IsSymbol n A p (uSet K) V (D K τ i (uncutExponent ε Φ β)) := by
  let L : ℂ →L[ℝ] ℂ := Complex.I • (Complex.ofRealCLM.comp Complex.imCLM)
  have hL : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
    change ‖Complex.I * (z.im : ℂ)‖ ≤ 1*‖z‖
    simpa using Complex.abs_im_le_norm z
  have H := SymbolCalculus.linear L (uniqueDiffOn_univ.prod hK) hV h
  refine symbol_congr (H.mono le_rfl (mul_le_of_le_one_left hA hL)) ?_
  intro z hz
  have he := D_linear L hK hV hκ hz.1 hz.2 τ i
  rw [uncut_exponent_eq_im (w := w) (R := R)]
  exact he.symm

theorem matching_modulus_stage_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    ∃ B ≥ 0, ∀ {K : Set P} {R ε G A : ℝ} {T : TubeCoefficients P}
      {Φ : ℝ → P → ℝ² → ℝ} {β : ℝ → P → ℝ} {Ξ : Family P},
      UniqueDiffOn ℝ K → 20 ≤ R → 0 < ε → ε ≤ 1 → ε*R ≤ 1 → 1 ≤ G → 1 ≤ G*ε*R →
      1 ≤ A → G ≤ A → IsSmallOperator n A ε K R T →
      IsSmallBackground w n A ε K R (innerExponent w ε R Φ β) Ξ →
      let S := uSet K
      let V := exteriorDisc R
      let F : Family P := fun v y ↦ stageResidual w T K (innerExponent w ε R Φ β) 0 v y -
        stageResidual w T K (uncutExponent ε Φ β) 0 v y
      IsSymbol n (B*ε^2*A^(2*n+6)) (-2) S V (fun v y ↦ (GLSolvability.psi w (F v) y).re) ∧
        IsSymbol n (B*ε^2*A^(2*n+6)) 0 S V (fun v y ↦ (GLSolvability.psi w (F v) y).im) := by
  obtain ⟨H,hH,hVal⟩ := modulus_envelope (Q := ℝ × P) hw 0
  obtain ⟨C,hC,hChange⟩ := exterior_modulus_change_bound (P := P) hw n hH
  obtain ⟨D,hD,hMod⟩ := matching_modulus_symbol (P := ℝ × P) hw (n+2)
  let c := max 4 D
  let B := C*D*c^(n+2)
  have hc : 0 ≤ c := (by norm_num : (0:ℝ) ≤ 4).trans (le_max_left _ _)
  refine ⟨B,by unfold B; positivity,?_⟩
  intro K R ε G A T Φ β Ξ hK hR hε hε' hεR hG hAnn hA hGA hT hBg
  let S := uSet K
  let V := exteriorDisc R
  let κ := innerExponent w ε R Φ β
  let κ₀ := uncutExponent ε Φ β
  let μ (y : ℝ²) := -(1-matchingCutoff (R/2) y)*Real.log (w ‖y‖)
  let U : Family P := fun _ y ↦ (μ y : ℂ)
  let J := c*A^2
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hK
  have hV := exteriorDisc_open R
  have hSb := exteriorDisc_subset R
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hAJ : A ≤ J := calc
    _ ≤ A^2 := le_self_pow₀ hA (by norm_num)
    _ ≤ _ := le_mul_of_one_le_left (sq_nonneg _) ((by norm_num : (1:ℝ) ≤ 4).trans (le_max_left _ _))
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  have heA : 0 ≤ ε*A := mul_nonneg hε.le hA₀
  have hεScale (y : ℝ²) (hy : y ∈ V) : ε*scale y ≤ 2 := by
    unfold scale
    rw [mul_add,mul_one]
    linarith [(mul_le_mul_of_nonneg_left hy.2.le hε.le).trans hεR]
  have hκ : Smooth K V κ := hBg.smooth.mono (prod_mono_right hSb)
  have hκ₀ : Smooth K V κ₀ := uncut_exponent_smooth hκ
  have hMod' := restrict_normal (hMod hS hR hε hG hAnn) hV hSb
  have hM : D*ε^2*G^2 ≤ J := calc
    _ ≤ D*A^2 := by
      have hε₂ : ε^2 ≤ 1 := pow_le_one₀ hε.le hε'
      calc
        _ ≤ D*1*A^2 := by gcongr
        _ = _ := by ring
    _ ≤ J := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  have hμV (y : ℝ²) (hy : y ∈ V) : |μ y| ≤ H := by
    have H' := (Envelope.ofSymbol (hVal hR (uniqueDiffOn_univ : UniqueDiffOn ℝ (univ : Set (ℝ × P)))).1).value
      (mem_univ ((0:ℝ),(0:P))) (hSb hy)
    rw [Real.norm_eq_abs] at H'
    exact H'.trans (mul_le_of_le_one_right hH
      ((Real.rpow_le_rpow_of_exponent_le (one_le_scale y) (by norm_num : (-2:ℝ) ≤ 0)).trans_eq (Real.rpow_zero _)))
  have hN (j : Fin 2) : IsSymbol n (ε*J) 0 S V (ProfileUpdate.D K T.τ (.normal j) κ₀) :=
    (uncut_exponent_directions hK hV heA hκ (restrict_normal (hBg.normal j) hV hSb)).mono le_rfl
      (mul_le_mul_of_nonneg_left hAJ hε.le)
  have hL : IsSymbol n J 0 S V (ProfileUpdate.D K T.τ .along κ₀) :=
    (uncut_exponent_directions hK hV hA₀ hκ (restrict_normal hBg.along hV hSb)).mono le_rfl hAJ
  have hCoef {p : ℝ} {f : ℝ × P → ℝ² → ℝ} (hp : 0 ≤ p) (hf : IsSymbol n (ε^2*A) p S (ball 0 R) f) :
      IsSymbol n ((ε^2*A)*(2/ε)^p) 0 S V (fun v y ↦ (f v y : ℂ)) := by
    have H := lower_symbol_order (show 0 ≤ ε^2*A by positivity) hp hε hεScale (restrict_normal hf hV hSb)
    apply Envelope.toSymbol
    simpa only [sub_zero] using (Envelope.ofSymbol H).ofReal hS hV
  have h₁ (j : Fin 2) : IsSymbol n (ε*J) 0 S V (fun v y ↦ (T.a₁ j v y : ℂ)) := by
    refine (hCoef (by norm_num) (hT.mixed j)).mono le_rfl ?_
    rw [Real.rpow_one]
    have h : 2*A ≤ J := (mul_le_mul_of_nonneg_left (le_self_pow₀ hA (by norm_num : 2 ≠ 0)) (by norm_num)).trans
      (mul_le_mul_of_nonneg_right ((by norm_num : (2:ℝ) ≤ 4).trans (le_max_left _ _)) (sq_nonneg _))
    rw [show ε^2*A*(2/ε) = ε*(2*A) by field_simp [hε.ne']]
    exact mul_le_mul_of_nonneg_left h hε.le
  have h₂ (j k : Fin 2) : IsSymbol n J 0 S V (fun v y ↦ (T.a₂ j k v y : ℂ)) := by
    refine (hCoef (by norm_num) (hT.normal j k)).mono le_rfl ?_
    rw [Real.rpow_two,show ε^2*A*(2/ε)^2 = 4*A by field_simp [hε.ne']; ring]
    exact (mul_le_mul_of_nonneg_left (le_self_pow₀ hA (by norm_num : 2 ≠ 0)) (by norm_num)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have hb (j : Fin 2) := (restrict_normal (hT.drift j) hV hSb).mono le_rfl
    (mul_le_mul_of_nonneg_left hAJ hε.le)
  have hκμ : κ₀+U = κ := by
    funext v y
    simp [κ₀,U,κ,μ,innerExponent,uncutExponent,sub_eq_add_neg]
    ring
  obtain ⟨hRe,hIm⟩ := hChange hK (show 5 ≤ R by linarith) hε hε' hεR
    (show 0 ≤ D*ε^2*G^2 by positivity) (hA.trans hAJ) hM hT.time.2 hκ₀
    (fun v hv y hy ↦ by simp [κ₀,uncutExponent,Complex.mul_re])
    hμV hMod' h₁ h₂ hb hN hL
  rw [hκμ] at hRe hIm
  have hRate : C*(D*ε^2*G^2)*J^(n+2) ≤ B*ε^2*A^(2*n+6) := by
    calc
      _ ≤ C*(D*ε^2*A^2)*J^(n+2) := by gcongr
      _ = _ := by
        unfold B J
        rw [show 2*n+6 = 2+2*(n+2) by omega,pow_add A 2 (2*(n+2)),
          pow_mul A 2 (n+2),mul_pow c (A^2) (n+2)]
        ring
  exact ⟨hRe.mono le_rfl hRate,hIm.mono le_rfl hRate⟩

end GPFilament.InnerField
