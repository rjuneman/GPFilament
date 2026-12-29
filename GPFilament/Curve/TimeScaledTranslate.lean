/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.TimeScaledBasic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Algebra.Order.Floor.Semiring

/-! # Translation derivatives control the masses of shifted diagonals -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function BigOperators
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace GPFilament

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

namespace TimeScaled

private theorem linear_iteratedWithin {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {s : Set ℝ} {f : ℝ → E}
    (A : E →L[ℝ] G) (hf : ContDiffOn ℝ ∞ f s) (hs : UniqueDiffOn ℝ s)
    (j : ℕ) {t : ℝ} (ht : t ∈ s) :
    iteratedDerivWithin j (A ∘ f) s t = A (iteratedDerivWithin j f s t) := by
  simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
  rw [A.iteratedFDerivWithin_comp_left (hf t ht) hs ht (by simp)]
  rfl

private theorem partial_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 < T) {G : ℝ → ℝ → E}
    (hG : ContDiffOn ℝ ∞ (uncurry G) (univ ×ˢ Icc 0 T)) (p : ℕ) :
    ContDiffOn ℝ ∞ (fun x : ℝ × ℝ ↦ iteratedDeriv p (G · x.2) x.1) (univ ×ˢ Icc 0 T) := by
  let S : Set (ℝ × ℝ) := univ ×ˢ Icc 0 T
  have hs : UniqueDiffOn ℝ S := UniqueDiffOn.prod uniqueDiffOn_univ (uniqueDiffOn_Icc hT)
  induction p with
  | zero => simpa only [iteratedDeriv_zero,Function.uncurry_def] using hG
  | succ p ih =>
    let f (x : ℝ × ℝ) := iteratedDeriv p (G · x.2) x.1
    let d := ContinuousLinearMap.apply ℝ E ((1,0) : ℝ × ℝ)
    have H := d.contDiff.comp_contDiffOn (ih.fderivWithin (m := ∞) hs (by simp))
    apply H.congr
    intro x hx
    let l (a : ℝ) := (a,x.2)
    have hl : HasDerivWithinAt l (1,0) univ x.1 :=
      ((hasDerivAt_id' x.1).prodMk (hasDerivAt_const x.1 x.2)).hasDerivWithinAt
    have hm : MapsTo l univ S := fun _ _ ↦ ⟨mem_univ _,hx.2⟩
    have hd := ((ih x hx).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have he := (HasFDerivWithinAt.comp_hasDerivWithinAt x.1 hd hl hm).hasDerivAt (by simp)
    change iteratedDeriv (p+1) (G · x.2) x.1 = _
    rw [iteratedDeriv_succ]
    exact he.deriv

private theorem iterated_exp_real (c : ℂ) (p : ℕ) (x : ℝ) :
    iteratedDeriv p (fun y : ℝ ↦ Complex.exp (c * y)) x = c^p * Complex.exp (c*x) := by
  induction p generalizing x with
  | zero => simp
  | succ p ih =>
    rw [iteratedDeriv_succ,funext ih]
    have H (y : ℝ) : HasDerivAt (fun z : ℝ ↦ c * (z : ℂ)) c y := by
      simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,mul_one] using
        (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul c
    rw [(((H x).cexp).const_mul (c^p)).deriv,pow_succ]
    ring

private def rowEval (l : ℤ) : OpMatrix F →L[ℂ] lp (fun _ : ℤ ↦ F →L[ℂ] F) ∞ :=
  lp.evalCLM ℂ (fun _ : ℤ ↦ lp (fun _ : ℤ ↦ F →L[ℂ] F) ∞) 1 l

private def phase (L : ℝ) (l : ℤ) : ℂ := 2 * Real.pi * Complex.I * l / L

private theorem phase_norm {L : ℝ} (hL : 0 < L) (l : ℤ) :
    ‖phase L l‖ = |2*Real.pi*(l:ℝ)| / L := by
  have h : phase L l = ((2*Real.pi*(l:ℝ) : ℝ) : ℂ) * Complex.I / (L : ℂ) := by
    unfold phase
    push_cast
    ring
  simp [h,abs_of_pos hL]

private theorem weight_pow (l : ℤ) (p : ℕ) :
    freqWeight l ^ p ≤ 2 ^ p * (1 + |2*Real.pi*(l:ℝ)| ^ p) := by
  let x := |2*Real.pi*(l:ℝ)|
  have hx : 0 ≤ x := abs_nonneg _
  have h : freqWeight l ≤ 1+x := by
    apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
    rw [← pow_two,← pow_two,freqWeight_sq,show (2*Real.pi*(l:ℝ))^2 = x^2 by exact (sq_abs _).symm]
    nlinarith only [hx]
  have h' : freqWeight l ≤ 2*max 1 x :=
    h.trans (by linarith only [le_max_left 1 x,le_max_right 1 x])
  refine (pow_le_pow_left₀ (freqWeight_pos l).le h' p).trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total x 1 with h₁ | h₁
  · rw [max_eq_left h₁,one_pow]
    exact le_add_of_nonneg_right (pow_nonneg hx _)
  · rw [max_eq_right h₁]
    exact le_add_of_nonneg_left zero_le_one

end TimeScaled

open TimeScaled

omit [FiniteDimensional ℂ F] in
/-- C17, matrices: derivatives of the conjugates with translations control the mass off the diagonal, also after derivatives in time. -/
theorem mass_le_of_translate {L T : ℝ} (hL : 0 < L) (hT : 0 < T) {R : ℝ → OpMatrix F} {G : ℝ → ℝ → OpMatrix F}
    (hG : ContDiffOn ℝ ∞ (uncurry G) (univ ×ˢ Icc 0 T)) (h : ∀ a, ∀ t ∈ Icc 0 T, OpMatrix.IsTranslate L a (R t) (G a t)) :
    IsSmoothMatrix T R ∧ ∀ (j p : ℕ), ∀ t ∈ Icc 0 T, (iteratedDerivWithin j R (Icc 0 T) t).mass p ≤
      2 ^ p * (‖iteratedDerivWithin j (fun t ↦ G 0 t) (Icc 0 T) t‖
        + L ^ p * ‖iteratedDerivWithin j (fun t ↦ iteratedDeriv p (G · t) 0) (Icc 0 T) t‖) := by
  have hS (a : ℝ) : ContDiffOn ℝ ∞ (G a) (Icc 0 T) :=
    hG.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ ht ↦ ⟨mem_univ _,ht⟩)
  have he (t : ℝ) (ht : t ∈ Icc 0 T) (a : ℝ) (l : ℤ) :
      G a t l = Complex.exp (phase L l * a) • R t l := by
    apply lp.ext
    funext k
    rw [show phase L l * (a:ℂ) = 2*Real.pi*Complex.I*l*a/L by unfold phase; ring]
    exact h a t ht l k
  have hR₀ : EqOn R (G 0) (Icc 0 T) := by
    intro t ht
    apply lp.ext
    funext l
    simpa using (he t ht 0 l).symm
  have hR := (hS 0).congr hR₀
  let Gp (p : ℕ) (t : ℝ) := iteratedDeriv p (G · t) 0
  have hGp (p : ℕ) : ContDiffOn ℝ ∞ (Gp p) (Icc 0 T) :=
    (partial_smooth hT hG p).comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun _ ht ↦ ⟨mem_univ _,ht⟩)
  have hrow (p : ℕ) (l : ℤ) : EqOn (fun t ↦ Gp p t l)
      (fun t ↦ phase L l ^ p • R t l) (Icc 0 T) := by
    intro t ht
    let A := (rowEval (F := F) l).restrictScalars ℝ
    have hf : ContDiff ℝ ∞ (G · t) :=
      contDiffOn_univ.mp (hG.comp (contDiffOn_id.prodMk contDiffOn_const)
        (fun _ ha ↦ ⟨ha,ht⟩))
    have hc : A ∘ (G · t) = fun a : ℝ ↦ Complex.exp (phase L l * a) • R t l :=
      funext fun a ↦ he t ht a l
    change A (iteratedDeriv p (G · t) 0) = _
    rw [← iteratedDerivWithin_univ, ← linear_iteratedWithin A hf.contDiffOn uniqueDiffOn_univ p (mem_univ (0 : ℝ)),
      iteratedDerivWithin_univ,hc]
    have H : ContDiff ℝ ∞ (fun a : ℝ ↦ Complex.exp (phase L l * a)) :=
      Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
    rw [iteratedDeriv_smul_const (H.contDiffAt.of_le (by simp)),iterated_exp_real]
    simp
  have htime (j p : ℕ) (l : ℤ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      (iteratedDerivWithin j (Gp p) (Icc 0 T) t) l =
        phase L l ^ p • (iteratedDerivWithin j R (Icc 0 T) t) l := by
    let A := (rowEval (F := F) l).restrictScalars ℝ
    change A (iteratedDerivWithin j (Gp p) (Icc 0 T) t) =
      _ • A (iteratedDerivWithin j R (Icc 0 T) t)
    rw [← linear_iteratedWithin A (hGp p) (uniqueDiffOn_Icc hT) j ht,
      ← linear_iteratedWithin A hR (uniqueDiffOn_Icc hT) j ht]
    change iteratedDerivWithin j (fun x ↦ Gp p x l) (Icc 0 T) t =
      phase L l ^ p • iteratedDerivWithin j (fun x ↦ R x l) (Icc 0 T) t
    rw [iteratedDerivWithin_congr (hrow p l) ht]
    have HA : ContDiffWithinAt ℝ j (fun x ↦ R x l) (Icc 0 T) t :=
      ((A.contDiff.comp_contDiffOn hR) t ht).of_le (by simp)
    exact iteratedDerivWithin_fun_const_smul ht (uniqueDiffOn_Icc hT) _ HA
  have hweight (j p : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) (l : ℤ) :
      freqWeight l ^ (p:ℝ) * ‖(iteratedDerivWithin j R (Icc 0 T) t) l‖ ≤
        2 ^ p * (‖(iteratedDerivWithin j R (Icc 0 T) t) l‖ +
          L ^ p * ‖(iteratedDerivWithin j (Gp p) (Icc 0 T) t) l‖) := by
    rw [Real.rpow_natCast,htime j p l t ht,norm_smul,norm_pow,phase_norm hL,div_pow]
    have hpos : L ^ p ≠ 0 := pow_ne_zero p hL.ne'
    calc
      _ ≤ (2 ^ p * (1+|2*Real.pi*(l:ℝ)|^p)) * ‖(iteratedDerivWithin j R (Icc 0 T) t) l‖ :=
        mul_le_mul_of_nonneg_right (weight_pow l p) (norm_nonneg _)
      _ = _ := by field_simp [hpos]
  have hs (j p : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      Summable (fun l ↦ freqWeight l ^ (p:ℝ) * ‖(iteratedDerivWithin j R (Icc 0 T) t) l‖) := by
    exact (((OpMatrix.summable_rows (iteratedDerivWithin j R (Icc 0 T) t)).add
      ((OpMatrix.summable_rows (iteratedDerivWithin j (Gp p) (Icc 0 T) t)).mul_left (L^p))).mul_left
      (2^p)).of_nonneg_of_le (fun l ↦ mul_nonneg (Real.rpow_nonneg (freqWeight_pos l).le _) (norm_nonneg _)) (hweight j p t ht)
  have hmass (j p : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      (iteratedDerivWithin j R (Icc 0 T) t).mass p ≤
        2 ^ p * (‖iteratedDerivWithin j R (Icc 0 T) t‖ + L ^ p * ‖iteratedDerivWithin j (Gp p) (Icc 0 T) t‖) := by
    have A := OpMatrix.summable_rows (iteratedDerivWithin j R (Icc 0 T) t)
    have B := OpMatrix.summable_rows (iteratedDerivWithin j (Gp p) (Icc 0 T) t)
    have hh := (hs j p t ht).tsum_le_tsum (hweight j p t ht) ((A.add (B.mul_left _)).mul_left _)
    rw [(A.add (B.mul_left (L^p))).tsum_mul_left (2^p),A.tsum_add (B.mul_left _),B.tsum_mul_left,
      ← OpMatrix.norm_eq,← OpMatrix.norm_eq] at hh
    exact hh
  refine ⟨⟨hR,?_⟩,fun j p t ht ↦ ?_⟩
  · intro j q
    let p := ⌈max q 0⌉₊
    have hqp : q ≤ (p:ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
    obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hR.continuousOn_iteratedDerivWithin (m := j) (by simp) (uniqueDiffOn_Icc hT))
    obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hGp p).continuousOn_iteratedDerivWithin (m := j) (by simp) (uniqueDiffOn_Icc hT))
    have H (t : ℝ) (ht : t ∈ Icc 0 T) (s : ℝ) {k : ℕ} (hsk : s ≤ (k:ℝ)) :
        ∀ l, freqWeight l ^ s * ‖(iteratedDerivWithin j R (Icc 0 T) t) l‖ ≤
          freqWeight l ^ (k:ℝ) * ‖(iteratedDerivWithin j R (Icc 0 T) t) l‖ :=
      fun l ↦ mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (one_le_freqWeight l) hsk) (norm_nonneg _)
    have Hs (t : ℝ) (ht : t ∈ Icc 0 T) (s : ℝ) {k : ℕ} (hsk : s ≤ (k:ℝ)) :=
      (hs j k t ht).of_nonneg_of_le (fun l ↦ show 0 ≤ freqWeight l ^ s * ‖(iteratedDerivWithin j R (Icc 0 T) t) l‖ from mul_nonneg (Real.rpow_nonneg (freqWeight_pos l).le _) (norm_nonneg _))
        (H t ht s hsk)
    refine ⟨2 ^ p * (A+L ^ p*B),fun t ht ↦ ⟨fun s ↦ Hs t ht s ((le_max_left s 0).trans (Nat.le_ceil _)),?_⟩⟩
    exact ((Hs t ht q hqp).tsum_le_tsum (H t ht q hqp) (hs j p t ht)).trans
      ((hmass j p t ht).trans (mul_le_mul_of_nonneg_left
        (add_le_add (hA t ht) (mul_le_mul_of_nonneg_left (hB t ht) (pow_nonneg hL.le _))) (by positivity)))
  · have hh := hmass j p t ht
    have hEq : iteratedDerivWithin j R (Icc 0 T) t = iteratedDerivWithin j (G 0) (Icc 0 T) t :=
      iteratedDerivWithin_congr hR₀ ht
    rw [← hEq]
    exact hh

end GPFilament

end
