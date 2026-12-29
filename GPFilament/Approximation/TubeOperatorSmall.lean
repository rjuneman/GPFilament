/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.TubeOperatorBounds
public import GPFilament.Approximation.TubeOperatorMetric

@[expose] public noncomputable section

open Set Function Metric
open scoped ContDiff InnerProductSpace Matrix Real BigOperators

namespace GPFilament.TubeOperator

open PhaseKernel SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {Q E : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem symbol_scale {k : ℕ} {B p : ℝ} {K : Set Q} {D : Set ℝ²} {f : Q → ℝ² → E}
    (hK : UniqueDiffOn ℝ K) (hD : IsOpen D) (hf : IsSymbol k B p K D f) {c : ℝ} (hc : 0 ≤ c) :
    IsSymbol k (c*B) p K D (fun v y ↦ c • f v y) := by
  refine ⟨hf.smooth.const_smul c,fun v hv y hy i hi ↦ ?_⟩
  have H := symbol_bound hf hv hy hi
  change ‖iteratedFDerivWithin ℝ i (c • (uncurry f ∘ rescale y)) (domain K D y) (v,0)‖ ≤ _
  rw [iteratedFDerivWithin_const_smul_apply
    (((smooth_rescale hf.smooth y) (v,0) (center_mem hv hy)).of_le (by simp))
    (domain_uniqueDiff hK hD y) (center_mem hv hy),norm_smul,Real.norm_of_nonneg hc,mul_assoc]
  exact mul_le_mul_of_nonneg_left H hc

theorem log_lower {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/2) : Real.log 2 ≤ |Real.log ε| := by
  rw [abs_of_nonpos (Real.log_nonpos hε.le (by linarith)),← Real.log_inv]
  exact Real.log_le_log (by norm_num) ((le_inv_comm₀ (by norm_num) hε).mpr (by simpa using hε'))

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem small_coefficients (k : ℕ) {m B₀ : ℝ} (hm : 0 < m) (_hB₀ : 0 ≤ B₀) :
    ∃ C : ℝ, ∀ {K : Set (ℝ × P)} {R ε d G a : ℝ} {u : ℝ × (ℝ × P) → Data},
      UniqueDiffOn ℝ K → JetBound k (univ ×ˢ K) u B₀ → 0 < ε → ε ≤ 1/2 →
      ε*R ≤ d → d ≤ 1 → |Real.log ε| ≤ G →
      (∀ p ∈ univ ×ˢ K, m ≤ ‖tangent (u p)‖) →
      (∀ p ∈ univ ×ˢ K, ∀ y ∈ ball (0:ℝ²) R, 1/2 ≤ factor (u p) (ε • y)) →
      IsSmallOperator k (C*G) ε K R (coefficients ε a u) := by
  let B := max B₀ (max 2 (Real.log 2)⁻¹)
  have hB : 2 ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨A,hA,hAlong⟩ := modelSymbol (Q := ℝ × (ℝ × P)) modelAlong_smooth k 0 hm hB
  choose D hD hMixed using fun j ↦
    modelSymbol (Q := ℝ × (ℝ × P)) (modelMixed_smooth j) k 1 hm hB
  choose F hF hNormal using fun j l ↦
    modelSymbol (Q := ℝ × (ℝ × P)) (modelNormal_smooth j l) k 2 hm hB
  choose U hU hParam using fun i ↦
    modelSymbol (Q := ℝ × (ℝ × P)) (modelParam_smooth i) k 0 hm hB
  choose W hW hDrift using fun j ↦
    modelSymbol (Q := ℝ × (ℝ × P)) (modelDrift_smooth j) k 0 hm hB
  let C := A + (∑ j, D j) + (∑ j, ∑ l, F j l) + (∑ i, U i) + (∑ j, W j)
  have hD' (j : Fin 2) : D j ≤ C := by
    have H := Finset.single_le_sum (f := D) (fun j _ ↦ hD j) (Finset.mem_univ j)
    dsimp [C]; linarith [Finset.sum_nonneg (s := Finset.univ) (fun (j : Fin 2) _ ↦ Finset.sum_nonneg (s := Finset.univ) (fun (l : Fin 2) _ ↦ hF j l)),
      Finset.sum_nonneg (s := Finset.univ) (fun (i : Fin 2) _ ↦ hU i),Finset.sum_nonneg (s := Finset.univ) (fun (j : Fin 2) _ ↦ hW j)]
  have hF' (j l : Fin 2) : F j l ≤ C := by
    have H := Finset.single_le_sum (f := F j) (fun l _ ↦ hF j l) (Finset.mem_univ l)
    have H' := Finset.single_le_sum (f := fun j ↦ ∑ l, F j l)
      (fun j _ ↦ Finset.sum_nonneg (s := Finset.univ) (fun (l : Fin 2) _ ↦ hF j l)) (Finset.mem_univ j)
    dsimp [C]; linarith [Finset.sum_nonneg (s := Finset.univ) (fun (j : Fin 2) _ ↦ hD j),
      Finset.sum_nonneg (s := Finset.univ) (fun (i : Fin 2) _ ↦ hU i),Finset.sum_nonneg (s := Finset.univ) (fun (j : Fin 2) _ ↦ hW j)]
  have hU' (i : Fin 2) : U i ≤ C := by
    have H := Finset.single_le_sum (f := U) (fun i _ ↦ hU i) (Finset.mem_univ i)
    dsimp [C]; linarith [Finset.sum_nonneg (s := Finset.univ) (fun (j : Fin 2) _ ↦ hD j),
      Finset.sum_nonneg (s := Finset.univ) (fun (j : Fin 2) _ ↦ Finset.sum_nonneg (s := Finset.univ) (fun (l : Fin 2) _ ↦ hF j l)),
      Finset.sum_nonneg (s := Finset.univ) (fun (j : Fin 2) _ ↦ hW j)]
  have hW' (j : Fin 2) : W j ≤ C := by
    have H := Finset.single_le_sum (f := W) (fun j _ ↦ hW j) (Finset.mem_univ j)
    dsimp [C]; linarith [Finset.sum_nonneg (s := Finset.univ) (fun (j : Fin 2) _ ↦ hD j),
      Finset.sum_nonneg (s := Finset.univ) (fun (j : Fin 2) _ ↦ Finset.sum_nonneg (s := Finset.univ) (fun (l : Fin 2) _ ↦ hF j l)),
      Finset.sum_nonneg (s := Finset.univ) (fun (i : Fin 2) _ ↦ hU i)]
  have hA' : A ≤ C := by
    dsimp [C]; linarith [Finset.sum_nonneg (s := Finset.univ) (fun (j : Fin 2) _ ↦ hD j),
      Finset.sum_nonneg (s := Finset.univ) (fun (j : Fin 2) _ ↦ Finset.sum_nonneg (s := Finset.univ) (fun (l : Fin 2) _ ↦ hF j l)),
      Finset.sum_nonneg (s := Finset.univ) (fun (i : Fin 2) _ ↦ hU i),Finset.sum_nonneg (s := Finset.univ) (fun (j : Fin 2) _ ↦ hW j)]
  refine ⟨C,?_⟩
  intro K R ε d G a u hK hu hε hε' hd hd' hG ht hf
  let S : Set (ℝ × (ℝ × P)) := univ ×ˢ K
  let slow : ℝ := if a = 1 then 1 else 0
  have hs : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hK
  have hu' := hu.mono (le_max_left B₀ (max 2 (Real.log 2)⁻¹))
  have hg : 0 < G := (Real.log_pos (by norm_num : (1:ℝ) < 2)).trans_le
    ((log_lower hε hε').trans hG)
  have hr : |G⁻¹| ≤ B := by
    rw [abs_of_nonneg (inv_nonneg.mpr hg.le)]
    exact (inv_le_inv₀ hg (Real.log_pos (by norm_num)) |>.mpr ((log_lower hε hε').trans hG)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  have hl : |(|Real.log ε|) / G| ≤ B := by
    rw [abs_of_nonneg (div_nonneg (abs_nonneg _) hg.le)]
    exact ((div_le_one hg).mpr hG).trans (by linarith)
  have ha : |slow| ≤ B := by dsimp [slow]; split <;> simp <;> linarith
  have scale₂ {f : ℝ × (ℝ × P) → ℝ² → ℝ} {p c : ℝ} (hc : c ≤ C)
      (H : IsSymbol k c p S (ball 0 R) f) :
      IsSymbol k (ε^2*(C*G)) p S (ball 0 R) (fun v y ↦ (ε^2*G) • f v y) :=
    (symbol_scale hs isOpen_ball H (show 0 ≤ ε^2*G by positivity)).mono le_rfl (by
      calc
        _ ≤ (ε^2*G)*C := mul_le_mul_of_nonneg_left hc (by positivity)
        _ = _ := by ring)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · constructor
    · change |if a = 1 then 0 else √2 * ε| ≤ 2*ε
      split
      · simp; positivity
      · rw [abs_of_nonneg (by positivity : 0 ≤ √2 * ε)]
        exact mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_left (by norm_num)]; norm_num) hε.le
    · simp [coefficients,Prod.norm_def]
  · have H := scale₂ hA' (hAlong hs hu' hε hε' hd hd' hr hl ha ht hf
        (fun p t ↦ by simp [modelAlong]))
    norm_num at H
    convert H using 1
    funext p y
    simp only [coefficients,modelAlong]
    field_simp [hg.ne']
  · intro j
    have H := scale₂ (hD' j) (hMixed j hs hu' hε hε' hd hd' hr hl ha ht hf
      (fun p t ↦ by simp only [modelMixed,modelAlong,pow_one,rotate_smul_apply,smul_eq_mul]; ring))
    norm_num at H
    convert H using 1
    funext p y
    simp only [coefficients,modelMixed,modelAlong]
    field_simp [hg.ne']
  · intro j l
    have H := scale₂ (hF' j l) (hNormal j l hs hu' hε hε' hd hd' hr hl ha ht hf
      (fun p t ↦ by simp only [modelNormal,modelAlong,rotate_smul_apply,smul_eq_mul]; ring))
    norm_num at H
    convert H using 1
    funext p y
    simp only [coefficients,modelNormal,modelAlong]
    field_simp [hg.ne']
  · intro i
    have H := hParam i hs hu' hε hε' hd hd' hr hl ha ht hf (fun p t ↦ by simp [modelParam])
    have H' := (symbol_scale hs isOpen_ball H (show 0 ≤ ε^2*G by positivity)).mono le_rfl
      (show (ε^2*G)*U i ≤ ε^2*(C*G) by
        calc
          _ ≤ (ε^2*G)*C := mul_le_mul_of_nonneg_left (hU' i) (by positivity)
          _ = _ := by ring)
    norm_num at H'
    convert H' using 1
    funext p y
    simp only [coefficients,modelParam,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_div,Complex.ofReal_pow]
    by_cases h : i = 0
    · rw [ite_eq_left h,ite_eq_left h]
      field_simp [show (G:ℂ) ≠ 0 by exact_mod_cast hg.ne']
    · rw [ite_eq_right h,ite_eq_right h]
      (by_cases hh : a = 1 <;> simp [slow,hh])
      field_simp [show (G:ℂ) ≠ 0 by exact_mod_cast hg.ne']
  · intro j
    have H := hDrift j hs hu' hε hε' hd hd' hr hl ha ht hf (fun p t ↦ by simp [modelDrift])
    have H' := (symbol_scale hs isOpen_ball H (show 0 ≤ ε*G by positivity)).mono le_rfl
      (show (ε*G)*W j ≤ ε*(C*G) by
        calc
          _ ≤ (ε*G)*C := mul_le_mul_of_nonneg_left (hW' j) (by positivity)
          _ = _ := by ring)
    norm_num at H'
    convert H' using 1
    funext p y
    simp only [coefficients,modelDrift,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_div]
    field_simp [show (G:ℂ) ≠ 0 by exact_mod_cast hg.ne']

end GPFilament.TubeOperator
