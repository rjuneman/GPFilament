/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.LinearInverseData
public import GPFilament.Curve.LinearInverseSystem

/-! # Returning from the complex system to real directions -/

@[expose] public noncomputable section

open Set
open scoped ContDiff

namespace GPFilament.LinearInverse

open CurveMap TimeScaled

local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)
local notation "Mat" => OpMatrix ℂ³

variable {L T : ℝ} [Fact (0 < L)]

theorem initialCoeff_mean (d : initialSpace L) : HasMeanMode (stateFourier L d.1) := by
  intro n hn
  let A : ℂ³ →L[ℂ] ℂ := EuclideanSpace.proj 2
  have H := KernelFourier.coefficient_map A (toCircle L (complexState ∘ d.1)) n
  have he (x : AddCircle L) : A (toCircle L (complexState ∘ d.1) x) = (d.1 0 2 : ℂ) := by
    obtain ⟨s,rfl⟩ := Quotient.exists_rep x
    have hd : IsSmoothPeriodic L d.1 := d.2.1
    rw [toCircle_apply (complexState.continuous.comp hd.smooth.continuous) (hd.periodic.comp complexState)]
    change (d.1 s 2 : ℂ) = _
    rw [d.2.2 s 0]
  simp_rw [he] at H
  rw [AddCircle.fourierCoeff_const,Pi.single_apply,ite_eq_right hn] at H
  exact H.symm

private theorem mean_add_I {V W : ℤ → ℂ³} (hV : HasMeanMode V) (hW : HasMeanMode W) :
    HasMeanMode (V + Complex.I • W) := fun n hn ↦ by
  simp [PiLp.add_apply,PiLp.smul_apply,hV n hn,hW n hn]

private theorem graphCoeff_split_eq {z₁ z₂ z : graphSpace L T}
    (h : ∀ t ∈ Icc 0 T, graphCoeff z₁ t + Complex.I • graphCoeff z₂ t = graphCoeff z t) :
    z₁ = z := by
  apply Subtype.ext
  apply Subtype.ext
  funext s t
  by_cases ht : t ∈ Icc 0 T
  · have H := h t ht
    dsimp only [graphCoeff] at H
    rw [← graphCoeff_eq,← graphCoeff_eq,← graphCoeff_eq] at H
    exact congrFun (stateFourier_split_inj (pathSpace.smooth_space z₁.1 t)
      (pathSpace.smooth_space z₂.1 t) (pathSpace.smooth_space z.1 t) H) s
  · rw [pathSpace.zero_outside z₁.1 ht s,pathSpace.zero_outside z.1 ht s]

theorem real_direction_of_system (hT : 0 < T) {δ : ℝ}
    {sys : CurveSystem ℂ³} {S S' : ℝ → Mat}
    {D : graphSpace L T → graphSpace L T × initialSpace L}
    (hS : IsSmoothMatrix T S)
    (hinv : ∀ t ∈ Icc 0 T, ∀ V : ℤ → ℂ³, IsRapid V → HasMeanMode V →
      HasMeanMode ((S t).apply V) ∧ HasMeanMode ((S' t).apply V) ∧
      (S t).apply ((S' t).apply V) = V ∧ (S' t).apply ((S t).apply V) = V)
    (hlinear : ∀ t ∈ Icc 0 T, ∀ V W : ℤ → ℂ³, IsRapid V → IsRapid W → ∀ n,
      sys.apply δ⁻¹ t (V+Complex.I • W) n =
        sys.apply δ⁻¹ t V n + Complex.I • sys.apply δ⁻¹ t W n)
    (hD₀ : ∀ w s, (D w).2.1 s = (w.1 : ℝ → ℝ → StateValue) s 0)
    (hD : ∀ w, ∀ t ∈ Icc 0 T, ∀ n,
      HasDerivWithinAt (fun τ ↦ (S τ).apply (graphCoeff w τ) n)
        (sys.apply δ⁻¹ t ((S t).apply (graphCoeff w t)) n +
          (S t).apply (graphCoeff (D w).1 t) n) (Icc 0 T) t)
    {d : graphSpace L T × initialSpace L} {V : ℝ → ℤ → ℂ³}
    (hV : sys.IsSolution δ⁻¹ T (fun t ↦ (S t).apply (graphCoeff d.1 t))
      ((S 0).apply (stateFourier L d.2.1)) V)
    (hUnique : ∀ V', sys.IsSolution δ⁻¹ T (fun t ↦ (S t).apply (graphCoeff d.1 t))
      ((S 0).apply (stateFourier L d.2.1)) V' → ∀ t ∈ Icc 0 T, V' t = V t)
    {w₁ w₂ : graphSpace L T}
    (hw : ∀ t ∈ Icc 0 T, graphCoeff w₁ t + Complex.I • graphCoeff w₂ t = (S' t).apply (V t))
    (hVr : ∀ t ∈ Icc 0 T, IsRapid (V t)) (hVm : ∀ t ∈ Icc 0 T, HasMeanMode (V t)) :
    D w₁ = d ∧ ∀ w, D w = d → w = w₁ := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  let Y (w : graphSpace L T) (t : ℝ) := (S t).apply (graphCoeff w t)
  obtain ⟨_,_,hG⟩ := graphCoeff_tame (L := L) hT
  have hY (w : graphSpace L T) : IsSmoothSeq T (Y w) := smooth_action hT hS (hG w).1
  have hYr (w : graphSpace L T) (t : ℝ) (ht : t ∈ Icc 0 T) : IsRapid (Y w t) := by
    simpa only [seqJet,iteratedDerivWithin_zero] using (((hY w).2 0 0).choose_spec t ht).1
  have hsplit (t : ℝ) (ht : t ∈ Icc 0 T) : Y w₁ t + Complex.I • Y w₂ t = V t := by
    dsimp only [Y]
    rw [← matrix_apply_smul,← matrix_apply_add _ (graphCoeff_rapid w₁ t)
      (rapid_smul_complex Complex.I (graphCoeff_rapid w₂ t)),hw t ht]
    exact (hinv t ht _ (hVr t ht) (hVm t ht)).2.2.1
  have hforce (t : ℝ) (ht : t ∈ Icc 0 T) :
      Y (D w₁).1 t + Complex.I • Y (D w₂).1 t = Y d.1 t := by
    funext n
    let I : ℂ³ →L[ℝ] ℂ³ := (Complex.I • ContinuousLinearMap.id ℂ ℂ³).restrictScalars ℝ
    have H := (hD w₁ t ht n).add (I.hasFDerivAt.comp_hasDerivWithinAt t (hD w₂ t ht n))
    have he (τ : ℝ) (hτ : τ ∈ Icc 0 T) : Y w₁ τ n + I (Y w₂ τ n) = V τ n :=
      congrFun (hsplit τ hτ) n
    have HH := H.congr (fun τ hτ ↦ (he τ hτ).symm) (he t ht).symm
    have hdiff := uniqueDiffOn_Icc hT t ht
    have H' := (HH.derivWithin hdiff).symm.trans ((hV.equation t ht n).derivWithin hdiff)
    change (sys.apply δ⁻¹ t (Y w₁ t) n + Y (D w₁).1 t n) +
      I (sys.apply δ⁻¹ t (Y w₂ t) n + Y (D w₂).1 t n) =
        sys.apply δ⁻¹ t (V t) n + Y d.1 t n at H'
    rw [map_add,← hsplit t ht,hlinear t ht _ _ (hYr w₁ t ht) (hYr w₂ t ht)] at H'
    change _ = sys.apply δ⁻¹ t (Y w₁ t) n + I (sys.apply δ⁻¹ t (Y w₂ t) n) + Y d.1 t n at H'
    change Y (D w₁).1 t n + I (Y (D w₂).1 t n) = _
    apply add_left_cancel (a := sys.apply δ⁻¹ t (Y w₁ t) n + I (sys.apply δ⁻¹ t (Y w₂ t) n))
    rw [← H']
    abel
  have hres (t : ℝ) (ht : t ∈ Icc 0 T) :
      graphCoeff (D w₁).1 t + Complex.I • graphCoeff (D w₂).1 t = graphCoeff d.1 t := by
    have H := congrArg (S' t).apply (hforce t ht)
    have h₁ := graphCoeff_rapid (D w₁).1 t
    have h₂ := graphCoeff_rapid (D w₂).1 t
    change (S' t).apply (Y (D w₁).1 t + Complex.I • Y (D w₂).1 t) =
      (S' t).apply (Y d.1 t) at H
    have H' : (S t).apply (graphCoeff (D w₁).1 t + Complex.I • graphCoeff (D w₂).1 t) =
        Y (D w₁).1 t + Complex.I • Y (D w₂).1 t := by
      rw [matrix_apply_add _ h₁ (rapid_smul_complex Complex.I h₂),matrix_apply_smul]
    rw [← H'] at H
    change _ = (S' t).apply ((S t).apply (graphCoeff d.1 t)) at H
    rw [(hinv t ht _ (rapid_add h₁ (rapid_smul_complex Complex.I h₂))
      (mean_add_I (graphCoeff_mean _ _) (graphCoeff_mean _ _))).2.2.2,
      (hinv t ht _ (graphCoeff_rapid _ _) (graphCoeff_mean _ _)).2.2.2] at H
    exact H
  have hinit (w : graphSpace L T) : stateFourier L (D w).2.1 = graphCoeff w 0 := by
    rw [graphCoeff,← graphCoeff_eq]
    exact congrArg (stateFourier L) (funext (hD₀ w))
  have hi : (D w₁).2 = d.2 := by
    have HH : graphCoeff w₁ 0 + Complex.I • graphCoeff w₂ 0 = stateFourier L d.2.1 := by
      rw [hw 0 h0,hV.initial,(hinv 0 h0 _ (stateFourier_rapid d.2.2.1) (initialCoeff_mean d.2)).2.2.2]
    apply Subtype.ext
    apply stateFourier_split_inj (D w₁).2.2.1 (D w₂).2.2.1 d.2.2.1
    simpa only [hinit] using HH
  refine ⟨Prod.ext (graphCoeff_split_eq hres) hi,fun w hw' ↦ ?_⟩
  have hsol : sys.IsSolution δ⁻¹ T (fun t ↦ (S t).apply (graphCoeff d.1 t))
      ((S 0).apply (stateFourier L d.2.1)) (Y w) := by
    refine ⟨fun q ↦ ?_,?_,?_⟩
    · obtain ⟨R,H⟩ := (hY w).2 0 q
      exact ⟨R,fun t ht ↦ by simpa [seqJet,and_comm] using H t ht⟩
    · rw [← hw',hinit]
    · simpa only [hw'] using hD w
  have hcoef (t : ℝ) (ht : t ∈ Icc 0 T) : graphCoeff w₁ t+Complex.I • graphCoeff w₂ t = graphCoeff w t := by
    rw [hw t ht,← hUnique (Y w) hsol t ht]
    exact (hinv t ht _ (graphCoeff_rapid _ _) (graphCoeff_mean _ _)).2.2.2
  exact (graphCoeff_split_eq hcoef).symm

end GPFilament.LinearInverse

end
