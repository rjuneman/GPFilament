/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.Calculus

/-! # Smooth supported source families and their directional derivatives -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace SymbolCalculus

theorem field_family_smooth {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {w : ℝ → ℝ} (hw : IsVortexProfile w) {m : ℕ} {B a b R : ℝ}
    {U : Set X} {f : X → ℝ² → ℂ} (hR : 20 ≤ R)
    (h : IsFieldSymbol w m B a b U (2*R) f)
    (hzero : ∀ v ∈ U, ∀ y, R ≤ ‖y‖ → f v y = 0) :
    ContDiffOn ℝ ∞ (uncurry f) (U ×ˢ univ) := by
  let V := {y : ℝ² | 1 < ‖y‖ ∧ ‖y‖ < 2*R}
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  let a₀ (z : X × ℝ²) : ℝ := (GLSolvability.psi w (f z.1) z.2).re
  let b₀ (z : X × ℝ²) : ℝ := (GLSolvability.psi w (f z.1) z.2).im
  have ha : ContDiffOn ℝ ∞ a₀ (U ×ˢ V) := h.phase.smooth
  have hb : ContDiffOn ℝ ∞ b₀ (U ×ˢ V) := h.amplitude.smooth
  have hW : ContDiff ℝ ∞ (fun z : X × ℝ² ↦ Complex.I * GLSolvability.vortex w z.2) :=
    contDiff_const.mul (hw.toGL.contDiff_vortex.comp contDiff_snd)
  have hA := (Complex.ofRealCLM.contDiff.comp_contDiffOn ha).add
    ((contDiffOn_const (c := Complex.I)).mul (Complex.ofRealCLM.contDiff.comp_contDiffOn hb))
  have hS : ContDiffOn ℝ ∞ (uncurry f) (U ×ˢ V) :=
    (hW.contDiffOn.mul hA).congr fun z hz ↦ by
      have hy : z.2 ≠ 0 := fun h0 ↦ by have hh := hz.2.1; norm_num [h0] at hh
      have hN := mul_ne_zero Complex.I_ne_zero (hw.toGL.vortex_ne_zero hy)
      change f z.1 z.2 = (Complex.I * GLSolvability.vortex w z.2) *
        ((a₀ z : ℂ) + Complex.I * (b₀ z : ℂ))
      have hC : (a₀ z : ℂ) + Complex.I * (b₀ z : ℂ) = GLSolvability.psi w (f z.1) z.2 := by
        simpa [a₀,b₀,mul_comm] using Complex.re_add_im (GLSolvability.psi w (f z.1) z.2)
      rw [hC,GLSolvability.psi,mul_comm,div_mul_cancel₀ _ hN]
  let Z := {y : ℝ² | R < ‖y‖}
  have hZ : IsOpen Z := isOpen_lt continuous_const continuous_norm
  have hS' : ContDiffOn ℝ ∞ (uncurry f) (U ×ˢ Z) :=
    contDiffOn_const.congr (fun z hz ↦ hzero z.1 hz.1 z.2 (le_of_lt hz.2))
  intro z hz
  by_cases h5 : ‖z.2‖ < 5
  · have hy := mem_ball_zero_iff.mpr h5
    exact (h.core.smooth z ⟨hz.1,hy⟩).congr_set (prod_eventuallyEq isOpen_ball (subset_univ _) z.1 hy)
  by_cases hRz : R < ‖z.2‖
  · exact (hS' z ⟨hz.1,hRz⟩).congr_set (prod_eventuallyEq hZ (subset_univ _) z.1 hRz)
  · have hy : z.2 ∈ V := ⟨(by norm_num : (1:ℝ)<5).trans_le (le_of_not_gt h5),
      (le_of_not_gt hRz).trans_lt (by linarith)⟩
    exact (hS z ⟨hz.1,hy⟩).congr_set (prod_eventuallyEq hV (subset_univ _) z.1 hy)

end SymbolCalculus

namespace FamilyInverse

open SymbolCalculus

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set X} {R : ℝ}

structure SourceFamily (U : Set X) (R : ℝ) where
  source : X → planarSource
  smooth : ContDiffOn ℝ ∞ (fun z : X × ℝ² ↦ (source z.1 : ℝ² → ℂ) z.2) (U ×ˢ univ)
  support : ∀ v ∈ U, ∀ y, R ≤ ‖y‖ → (source v : ℝ² → ℂ) y = 0

def SourceFamily.eval (H : SourceFamily (X := X) U R) (v : X) (y : ℝ²) : ℂ :=
  (H.source v : ℝ² → ℂ) y

theorem SourceFamily.param_zero (H : SourceFamily (X := X) U R) {v : X} (hv : v ∈ U)
    (a : X) {y : ℝ²} (hy : R ≤ ‖y‖) : paramOp U a H.eval v y = 0 := by
  unfold paramOp
  have he : EqOn (H.eval · y) (fun _ ↦ (0:ℂ)) U := fun z hz ↦ H.support z hz y hy
  rw [fderivWithin_congr he (he hv)]
  change fderivWithin ℝ (Function.const X (0:ℂ)) U v a = 0
  simp

def SourceFamily.derivative (H : SourceFamily (X := X) U R) (hU : UniqueDiffOn ℝ U) (a : X) :
    SourceFamily U R := by
  classical
  let J := paramOp U a H.eval
  have hs : ContDiffOn ℝ ∞ (uncurry J) (U ×ˢ univ) := smooth_paramOp hU isOpen_univ (f := H.eval) H.smooth a
  let G (v : X) : planarSource := if hv : v ∈ U then
    ⟨J v,contDiffOn_univ.mp (smooth_section_left hs hv),
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℝ²) R)
        (fun y hy ↦ mem_closedBall_zero_iff.mpr (le_of_not_gt fun hgt ↦ hy (H.param_zero hv a hgt.le)))⟩
    else 0
  have he (v : X) (hv : v ∈ U) (y : ℝ²) : (G v : ℝ² → ℂ) y = J v y := by
    simp [G,hv]
  exact ⟨G,hs.congr (fun z hz ↦ he z.1 hz.1 z.2),
    fun v hv y hy ↦ (he v hv y).trans (H.param_zero hv a hy)⟩

theorem SourceFamily.derivative_eval (H : SourceFamily (X := X) U R) (hU : UniqueDiffOn ℝ U)
    (a : X) {v : X} (hv : v ∈ U) (y : ℝ²) :
    (H.derivative hU a).eval v y = paramOp U a H.eval v y := by
  classical
  unfold SourceFamily.derivative SourceFamily.eval
  simp [hv]

def SourceFamily.jet (H : SourceFamily (X := X) U R) (hU : UniqueDiffOn ℝ U)
    (n : ℕ) (u : Fin n → X) : SourceFamily U R :=
  match n with
  | 0 => H
  | n+1 => (H.derivative hU (u (Fin.last n))).jet hU n (Fin.init u)

theorem iterated_family_eval {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hU : UniqueDiffOn ℝ U) {D : Set ℝ²} (hD : IsOpen D)
    (F : SourceFamily (X := X) U R → X → ℝ² → E)
    (hF : ∀ H, ContDiffOn ℝ ∞ (uncurry (F H)) (U ×ˢ D))
    (hder : ∀ H a v, v ∈ U → ∀ y ∈ D,
      F (H.derivative hU a) v y = paramOp U a (F H) v y)
    (H : SourceFamily (X := X) U R) {v : X} (hv : v ∈ U) {y : ℝ²} (hy : y ∈ D)
    (j k : ℕ) (a : Fin j → X) :
    iteratedFDerivWithin ℝ j (fun z ↦ iteratedFDeriv ℝ k (F H z) y) U v a =
      iteratedFDeriv ℝ k (F (H.jet hU j a) v) y := by
  induction j generalizing H with
  | zero =>
    rw [iteratedFDerivWithin_zero_apply]
    rfl
  | succ j ih =>
    let u := a (Fin.last j)
    let g (z : X) := iteratedFDeriv ℝ k (F H z) y
    have hg : ContDiffOn ℝ ∞ g U := PhaseKernel.partial_iterated_smooth hU hD hy (hF H) k
    rw [iterated_eval hU hv hg j a]
    change iteratedFDerivWithin ℝ j (fun z ↦ fderivWithin ℝ g U z u) U v (Fin.init a) = _
    have he : EqOn (fun z ↦ fderivWithin ℝ g U z u)
        (fun z ↦ iteratedFDeriv ℝ k (F (H.derivative hU u) z) y) U := by
      intro z hz
      ext b
      let L : (ℝ² [×k]→L[ℝ] E) →L[ℝ] E := ContinuousMultilinearMap.apply ℝ _ _ b
      have hL := (L.hasFDerivAt.comp_hasFDerivWithinAt z
        (((hg.differentiableOn (by simp)) z hz).hasFDerivWithinAt)).fderivWithin (hU z hz)
      have hEq : EqOn (F (H.derivative hU u) z) (paramOp U u (F H) z) D :=
        fun t ht ↦ hder H u z hz t ht
      change fderivWithin ℝ g U z u b = iteratedFDeriv ℝ k (F (H.derivative hU u) z) y b
      rw [← iteratedFDerivWithin_of_isOpen _ hD hy,hEq.iteratedFDerivWithin k hy,
        iteratedFDerivWithin_of_isOpen _ hD hy,paramOp_iterated_apply hU hD (hF H) hz hy]
      exact (congrArg (fun A : X →L[ℝ] E ↦ A u) hL).symm
    rw [he.iteratedFDerivWithin j hv,ih]
    rfl

end FamilyInverse
end GPFilament
