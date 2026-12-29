/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Bounds for a coefficient and its first time derivative -/

@[expose] public noncomputable section

open Set

namespace GPFilament.LiftRate

/-- A bound for a moving coefficient and its first derivative at a time in the slab. -/
structure TimeBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set ℝ) (t : ℝ) (f : ℝ → E) (M : ℝ) : Prop where
  value : ‖f t‖ ≤ M
  rate : ∃ f₁, HasDerivWithinAt f f₁ S t ∧ ‖f₁‖ ≤ M

namespace TimeBound

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set ℝ} {t M N : ℝ} {f g : ℝ → E}

theorem mono (hf : TimeBound S t f M) (h : M ≤ N) : TimeBound S t f N :=
  ⟨hf.value.trans h,hf.rate.imp fun _ hz ↦ ⟨hz.1,hz.2.trans h⟩⟩

theorem congr (hf : TimeBound S t f M) (ht : t ∈ S) (he : ∀ r ∈ S, g r = f r) :
    TimeBound S t g M :=
  ⟨by rw [he t ht]; exact hf.value,hf.rate.imp fun _ hz ↦ ⟨hz.1.congr he (he t ht),hz.2⟩⟩

theorem of_const (v : E) (h : ‖v‖ ≤ M) : TimeBound S t (fun _ ↦ v) M :=
  ⟨h,0,hasDerivWithinAt_const _ _ _,by simpa using (norm_nonneg v).trans h⟩

theorem add (hf : TimeBound S t f M) (hg : TimeBound S t g N) :
    TimeBound S t (fun r ↦ f r+g r) (M+N) := by
  obtain ⟨v,hv,hvM⟩ := hf.rate
  obtain ⟨w,hw,hwN⟩ := hg.rate
  exact ⟨(norm_add_le ..).trans (add_le_add hf.value hg.value),_,hv.add hw,
    (norm_add_le ..).trans (add_le_add hvM hwN)⟩

theorem neg (hf : TimeBound S t f M) : TimeBound S t (fun r ↦ -f r) M := by
  obtain ⟨v,hv,hvM⟩ := hf.rate
  exact ⟨by simpa using hf.value,-v,hv.neg,by simpa using hvM⟩

theorem sub (hf : TimeBound S t f M) (hg : TimeBound S t g N) :
    TimeBound S t (fun r ↦ f r-g r) (M+N) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem map (L : E →L[ℝ] F) (hf : TimeBound S t f M) :
    TimeBound S t (fun r ↦ L (f r)) (‖L‖*M) := by
  obtain ⟨v,hv,hvM⟩ := hf.rate
  have h (z : E) (hz : ‖z‖ ≤ M) : ‖L z‖ ≤ ‖L‖*M :=
    (L.le_opNorm z).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
  exact ⟨h _ hf.value,L v,L.hasFDerivAt.comp_hasDerivWithinAt t hv,h _ hvM⟩

theorem const_smul (v : ℝ) (hf : TimeBound S t f M) :
    TimeBound S t (fun r ↦ v • f r) (|v| * M) := by
  obtain ⟨z,hz,hzM⟩ := hf.rate
  have h (z : E) (hz : ‖z‖ ≤ M) : ‖v • z‖ ≤ |v| * M := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
  exact ⟨h _ hf.value,v • z,hz.const_smul v,h _ hzM⟩

theorem smul {a : ℝ → ℝ} (ha : TimeBound S t a M) (hf : TimeBound S t f N) :
    TimeBound S t (fun r ↦ a r • f r) (2*M*N) := by
  obtain ⟨b,hb,hbM⟩ := ha.rate
  obtain ⟨v,hv,hvN⟩ := hf.rate
  have h (z : ℝ) (u : E) (hz : ‖z‖ ≤ M) (hu : ‖u‖ ≤ N) : ‖z • u‖ ≤ M*N := by
    rw [norm_smul]
    exact mul_le_mul hz hu (norm_nonneg _) ((norm_nonneg _).trans hz)
  refine ⟨(h _ _ ha.value hf.value).trans ?_,_,hb.smul hv,?_⟩
  · nlinarith only [mul_nonneg ((norm_nonneg _).trans ha.value) ((norm_nonneg _).trans hf.value)]
  · exact ((norm_add_le ..).trans (add_le_add (h _ _ ha.value hvN) (h _ _ hbM hf.value))).trans_eq (by ring)

theorem mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {a b : ℝ → A}
    (ha : TimeBound S t a M) (hb : TimeBound S t b N) :
    TimeBound S t (fun r ↦ a r*b r) (2*M*N) := by
  obtain ⟨a₁,ha₁,haM⟩ := ha.rate
  obtain ⟨b₁,hb₁,hbN⟩ := hb.rate
  have h (u v : A) (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ N) : ‖u*v‖ ≤ M*N :=
    (norm_mul_le ..).trans (mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu))
  refine ⟨(h _ _ ha.value hb.value).trans ?_,_,ha₁.mul hb₁,?_⟩
  · nlinarith only [mul_nonneg ((norm_nonneg _).trans ha.value) ((norm_nonneg _).trans hb.value)]
  · exact ((norm_add_le ..).trans (add_le_add (h _ _ haM hb.value) (h _ _ ha.value hbN))).trans_eq (by ring)

theorem const_mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {a : ℝ → A}
    (v : A) (ha : TimeBound S t a M) : TimeBound S t (fun r ↦ v*a r) (‖v‖*M) := by
  obtain ⟨z,hz,hzM⟩ := ha.rate
  exact ⟨(norm_mul_le ..).trans (mul_le_mul_of_nonneg_left ha.value (norm_nonneg _)),v*z,hz.const_mul v,
    (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left hzM (norm_nonneg _))⟩

theorem real_inv {a : ℝ → ℝ} (ha : TimeBound S t a M) {l : ℝ} (hl : 0 < l)
    (h : l ≤ |a t|) : TimeBound S t (fun r ↦ (a r)⁻¹) (max l⁻¹ (M/l^2)) := by
  obtain ⟨a₁,ha₁,haM⟩ := ha.rate
  have hn : a t ≠ 0 := abs_ne_zero.mp (hl.trans_le h).ne'
  refine ⟨?_,_,ha₁.inv hn,?_⟩
  · rw [norm_inv,Real.norm_eq_abs]
    exact (inv_anti₀ hl h).trans (le_max_left _ _)
  · simp only [Real.norm_eq_abs,abs_div,abs_neg,abs_of_nonneg (sq_nonneg (a t))]
    rw [← sq_abs (a t)]
    exact (div_le_div₀ ((norm_nonneg _).trans haM) haM (sq_pos_of_pos hl)
      (pow_le_pow_left₀ hl.le h 2)).trans (le_max_right _ _)

theorem complex_inv {a : ℝ → ℂ} (ha : TimeBound S t a M) {l : ℝ} (hl : 0 < l)
    (h : l ≤ ‖a t‖) : TimeBound S t (fun r ↦ (a r)⁻¹) (max l⁻¹ (M/l^2)) := by
  obtain ⟨v,hv,hvB⟩ := ha.rate
  have hn := norm_pos_iff.mp (hl.trans_le h)
  have hx := ((hasFDerivAt_inv hn).restrictScalars ℝ).comp_hasDerivWithinAt t hv
  change HasDerivWithinAt (fun r ↦ (a r)⁻¹) (v*(-((a t)^2)⁻¹)) S t at hx
  refine ⟨?_,_,hx,?_⟩
  · rw [norm_inv]
    exact (inv_anti₀ hl h).trans (le_max_left _ _)
  · rw [norm_mul,norm_neg,norm_inv,norm_pow,← div_eq_mul_inv]
    exact (div_le_div₀ ((norm_nonneg _).trans hvB) hvB (sq_pos_of_pos hl)
      (pow_le_pow_left₀ hl.le h 2)).trans (le_max_right _ _)

theorem re {a : ℝ → ℂ} (ha : TimeBound S t a M) : TimeBound S t (fun r ↦ (a r).re) M := by
  obtain ⟨v,hv,hvM⟩ := ha.rate
  refine ⟨?_,v.re,Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t hv,?_⟩ <;>
    rw [Real.norm_eq_abs]
  · exact (Complex.abs_re_le_norm _).trans ha.value
  · exact (Complex.abs_re_le_norm _).trans hvM

theorem im {a : ℝ → ℂ} (ha : TimeBound S t a M) : TimeBound S t (fun r ↦ (a r).im) M := by
  obtain ⟨v,hv,hvM⟩ := ha.rate
  refine ⟨?_,v.im,Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t hv,?_⟩ <;>
    rw [Real.norm_eq_abs]
  · exact (Complex.abs_im_le_norm _).trans ha.value
  · exact (Complex.abs_im_le_norm _).trans hvM

theorem ofReal {a : ℝ → ℝ} (ha : TimeBound S t a M) : TimeBound S t (fun r ↦ (a r : ℂ)) M := by
  obtain ⟨v,hv,hvM⟩ := ha.rate
  exact ⟨by simpa using ha.value,(v:ℂ),Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t hv,
    by simpa using hvM⟩

open scoped InnerProductSpace in
theorem inner {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A] {a b : ℝ → A}
    (ha : TimeBound S t a M) (hb : TimeBound S t b N) :
    TimeBound S t (fun r ↦ ⟪a r,b r⟫_ℝ) (2*M*N) := by
  obtain ⟨a₁,ha₁,haM⟩ := ha.rate
  obtain ⟨b₁,hb₁,hbN⟩ := hb.rate
  have h (u v : A) (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ N) : ‖⟪u,v⟫_ℝ‖ ≤ M*N := by
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm ..).trans (mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu))
  refine ⟨(h _ _ ha.value hb.value).trans ?_,_,ha₁.inner ℝ hb₁,?_⟩
  · nlinarith only [mul_nonneg ((norm_nonneg _).trans ha.value) ((norm_nonneg _).trans hb.value)]
  · exact ((norm_add_le ..).trans (add_le_add (h _ _ ha.value hbN) (h _ _ haM hb.value))).trans_eq (by ring)

end TimeBound

end GPFilament.LiftRate

end
