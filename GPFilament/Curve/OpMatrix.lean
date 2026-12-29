/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.Sequences
public import GPFilament.Analysis.CircleMaps
public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Fourier matrices with a summable majorant along shifted diagonals -/

@[expose] public section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff ENNReal

noncomputable section

namespace GPFilament

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Matrices whose shifted diagonals are uniformly bounded, with summable diagonal norms.
The entry `R j k` maps frequency `k` to frequency `k + j`. -/
abbrev OpMatrix (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] :=
  lp (fun _ : ℤ ↦ lp (fun _ : ℤ ↦ F →L[ℂ] F) ∞) 1

namespace OpMatrix

/-- The action on a sequence of Fourier coefficients. -/
def apply (R : OpMatrix F) (w : ℤ → F) (n : ℤ) : F := ∑' j, R j (n - j) (w (n - j))

/-- The Fourier matrix of an operator acting on smooth periodic input. -/
def Represents {L : ℝ} [Fact (0 < L)] [FiniteDimensional ℂ F]
    (R : OpMatrix F) (𝒯 : C(AddCircle L, F) → C(AddCircle L, F)) : Prop :=
  ∀ {w : ℝ → F}, ContDiff ℝ ∞ w → Periodic w L → ∀ n,
    AddCircle.fourierCoeff (𝒯 (toCircle L w)) n = R.apply (AddCircle.fourierCoeff (toCircle L w)) n

/-- The conjugation with translation by `a`. -/
def IsTranslate (L a : ℝ) (R R' : OpMatrix F) : Prop :=
  ∀ j k, R' j k = Complex.exp (2 * Real.pi * Complex.I * j * a / L) • R j k

theorem norm_entry_le (R : OpMatrix F) (j k : ℤ) : ‖R j k‖ ≤ ‖R j‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero (R j) k

theorem summable_rows (R : OpMatrix F) : Summable fun j ↦ ‖R j‖ := by
  simpa using R.memℓp.summable (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal)

theorem norm_eq (R : OpMatrix F) : ‖R‖ = ∑' j, ‖R j‖ := by
  simp [lp.norm_eq_tsum_rpow (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]

/-- Package a bounded shifted diagonal. -/
def boundedRow (r : ℤ → F →L[ℂ] F) {C : ℝ} (h : ∀ k, ‖r k‖ ≤ C) :
    lp (fun _ : ℤ ↦ F →L[ℂ] F) ∞ :=
  ⟨r, memℓp_infty ⟨C, fun _ ⟨k, hk⟩ ↦ hk ▸ h k⟩⟩

@[simp] theorem boundedRow_apply (r : ℤ → F →L[ℂ] F) {C : ℝ} (h : ∀ k, ‖r k‖ ≤ C) (k : ℤ) :
    boundedRow r h k = r k := rfl

theorem norm_boundedRow_le (r : ℤ → F →L[ℂ] F) {C : ℝ} (h : ∀ k, ‖r k‖ ≤ C) :
    ‖boundedRow r h‖ ≤ C := lp.norm_le_of_forall_le' C h

/-- Package entries controlled by a nonnegative summable majorant. -/
def ofEntries (r : ℤ → ℤ → F →L[ℂ] F) {b : ℤ → ℝ} (hb : Summable b)
    (h : ∀ j k, ‖r j k‖ ≤ b j) : OpMatrix F :=
  ⟨fun j ↦ boundedRow (r j) (h j), memℓp_gen (by
    simp only [ENNReal.toReal_one, Real.rpow_one]
    exact hb.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ norm_boundedRow_le _ (h j))⟩

@[simp] theorem ofEntries_apply (r : ℤ → ℤ → F →L[ℂ] F) {b : ℤ → ℝ} (hb : Summable b)
    (h : ∀ j k, ‖r j k‖ ≤ b j) (j k : ℤ) : ofEntries r hb h j k = r j k := rfl

theorem norm_ofEntries_le (r : ℤ → ℤ → F →L[ℂ] F) {b : ℤ → ℝ} (hb : Summable b)
    (h : ∀ j k, ‖r j k‖ ≤ b j) : ‖ofEntries r hb h‖ ≤ ∑' j, b j := by
  rw [norm_eq]
  exact (summable_rows _).tsum_le_tsum (fun j ↦ norm_boundedRow_le _ (h j)) hb

/-- Bounded Fourier multipliers. -/
theorem exists_diagonal :
    ∃ d : lp (fun _ : ℤ ↦ F →L[ℂ] F) ∞ →L[ℂ] OpMatrix F,
      (∀ b k, d b 0 k = b k) ∧ (∀ b j k, j ≠ 0 → d b j k = 0) ∧ ∀ b, ‖d b‖ = ‖b‖ := by
  refine ⟨lp.singleContinuousLinearMap ℂ (fun _ : ℤ ↦ lp (fun _ : ℤ ↦ F →L[ℂ] F) ∞) 1 0, ?_, ?_, ?_⟩
  · intro b k
    change lp.single (E := fun _ : ℤ ↦ lp (fun _ : ℤ ↦ F →L[ℂ] F) ∞) 1 0 b 0 k = _
    simp
  · intro b j k hj
    change lp.single (E := fun _ : ℤ ↦ lp (fun _ : ℤ ↦ F →L[ℂ] F) ∞) 1 0 b j k = _
    simp [lp.single_apply, hj]
  · intro b
    change ‖lp.single (E := fun _ : ℤ ↦ lp (fun _ : ℤ ↦ F →L[ℂ] F) ∞) 1 0 b‖ = ‖b‖
    exact lp.norm_single (by simp) _ _

section Product

variable [CompleteSpace F]

omit [CompleteSpace F] in
private theorem row_product_summable (R S : OpMatrix F) (j : ℤ) :
    Summable fun i ↦ ‖R (j-i)‖ * ‖S i‖ :=
  ((summable_rows S).mul_left ‖R‖).of_nonneg_of_le (fun _ ↦ by positivity) fun i ↦
    mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm one_ne_zero R _) (norm_nonneg _)

omit [CompleteSpace F] in
private theorem norm_comp_entry_le (R S : OpMatrix F) (j k i : ℤ) :
    ‖R (j-i) (k+i) ∘L S i k‖ ≤ ‖R (j-i)‖ * ‖S i‖ :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (norm_entry_le R _ _) (norm_entry_le S _ _) (norm_nonneg _) (norm_nonneg _))

omit [CompleteSpace F] in
private theorem summable_comp_entry (R S : OpMatrix F) (j k : ℤ) :
    Summable fun i ↦ ‖R (j-i) (k+i) ∘L S i k‖ :=
  (row_product_summable R S j).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_comp_entry_le R S j k)

omit [CompleteSpace F] in
private theorem convolution_rows (R S : OpMatrix F) :
    (Summable fun j ↦ ∑' i, ‖R (j-i)‖ * ‖S i‖) ∧
      (∑' j, ∑' i, ‖R (j-i)‖ * ‖S i‖) = ‖R‖ * ‖S‖ := by
  let f (ji : ℤ × ℤ) := ‖R (ji.1-ji.2)‖ * ‖S ji.2‖
  let e : (ℤ × ℤ) ≃ (ℤ × ℤ) :=
    ⟨fun p ↦ (p.1+p.2,p.2), fun p ↦ (p.1-p.2,p.2),
      fun p ↦ Prod.ext (by simp) rfl, fun p ↦ Prod.ext (by simp) rfl⟩
  have he : f ∘ e = fun p ↦ ‖R p.1‖ * ‖S p.2‖ := by funext p; simp [f,e]
  have hs : Summable (f ∘ e) := he ▸ (summable_rows R).mul_of_nonneg (summable_rows S)
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hf := e.summable_iff.mp hs
  refine ⟨hf.prod, ?_⟩
  calc
    _ = ∑' p, f p := hf.tsum_prod.symm
    _ = ∑' p, (f ∘ e) p := (e.tsum_eq f).symm
    _ = ∑' p : ℤ × ℤ, ‖R p.1‖ * ‖S p.2‖ := congrArg tsum he
    _ = _ := by
      rw [← (summable_rows R).tsum_mul_tsum (summable_rows S) (he ▸ hs), ← norm_eq, ← norm_eq]

private def product (R S : OpMatrix F) : OpMatrix F :=
  ofEntries (fun j k ↦ ∑' i, R (j-i) (k+i) ∘L S i k) (convolution_rows R S).1 fun j k ↦
    (norm_tsum_le_tsum_norm (summable_comp_entry R S j k)).trans
      ((summable_comp_entry R S j k).tsum_le_tsum (norm_comp_entry_le R S j k) (row_product_summable R S j))

omit [CompleteSpace F] in
private theorem product_bound (R S : OpMatrix F) : ‖product R S‖ ≤ ‖R‖ * ‖S‖ :=
  (norm_ofEntries_le _ _ _).trans_eq (convolution_rows R S).2

omit [CompleteSpace F] in
private theorem product_apply (R S : OpMatrix F) (j k : ℤ) :
    product R S j k = ∑' i, R (j-i) (k+i) ∘L S i k := rfl

private def productLinear : OpMatrix F →ₗ[ℂ] OpMatrix F →ₗ[ℂ] OpMatrix F :=
  LinearMap.mk₂ ℂ product
    (fun R R' S ↦ by
      apply lp.ext; funext j; apply lp.ext; funext k
      simp only [product_apply, FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.add_comp]
      rw [((summable_comp_entry R S j k).of_norm).tsum_add (summable_comp_entry R' S j k).of_norm])
    (fun a R S ↦ by
      apply lp.ext; funext j; apply lp.ext; funext k
      simp only [product_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smul_comp]
      rw [(summable_comp_entry R S j k).of_norm.tsum_const_smul])
    (fun R S S' ↦ by
      apply lp.ext; funext j; apply lp.ext; funext k
      simp only [product_apply, FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_add]
      rw [((summable_comp_entry R S j k).of_norm).tsum_add (summable_comp_entry R S' j k).of_norm])
    (fun a R S ↦ by
      apply lp.ext; funext j; apply lp.ext; funext k
      simp only [product_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_smul]
      rw [(summable_comp_entry R S j k).of_norm.tsum_const_smul])

private theorem product_action (R S : OpMatrix F) {w : ℤ → F} (hw : IsRapid w) :
    (product R S).apply w = R.apply (S.apply w) := by
  let B := ∑' k, ‖w k‖
  have hw' : Summable fun k ↦ ‖w k‖ := by simpa using hw 0
  have hwB (k : ℤ) : ‖w k‖ ≤ B := hw'.le_tsum k (fun _ _ ↦ norm_nonneg _)
  funext n
  let f (ji : ℤ × ℤ) := R ji.1 (n-ji.1) (S ji.2 (n-ji.1-ji.2) (w (n-ji.1-ji.2)))
  have hb (p : ℤ × ℤ) : ‖f p‖ ≤ ‖R p.1‖ * (‖S p.2‖ * B) := by
    refine ((R p.1 (n-p.1)).le_opNorm _).trans ?_
    exact mul_le_mul (norm_entry_le R _ _)
      (((S p.2 (n-p.1-p.2)).le_opNorm _).trans
        (mul_le_mul (norm_entry_le S _ _) (hwB _) (norm_nonneg _) (norm_nonneg _)))
      (norm_nonneg _) (norm_nonneg _)
  have hB : 0 ≤ B := tsum_nonneg fun _ ↦ norm_nonneg _
  have hf : Summable fun p ↦ ‖f p‖ :=
    ((summable_rows R).mul_of_nonneg ((summable_rows S).mul_right B) (fun _ ↦ norm_nonneg _)
      (fun _ ↦ mul_nonneg (norm_nonneg _) hB)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb
  let e : (ℤ × ℤ) ≃ (ℤ × ℤ) :=
    ⟨fun p ↦ (p.1-p.2,p.2), fun p ↦ (p.1+p.2,p.2),
      fun p ↦ Prod.ext (by simp) rfl, fun p ↦ Prod.ext (by simp) rfl⟩
  have hs (j : ℤ) : Summable fun i ↦ ‖S i (n-j-i) (w (n-j-i))‖ :=
    ((summable_rows S).mul_right B).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦
      ((S i (n-j-i)).le_opNorm _).trans
        (mul_le_mul (norm_entry_le S _ _) (hwB _) (norm_nonneg _) (norm_nonneg _))
  calc
    _ = ∑' j, ∑' i, f (e (j,i)) := by
      unfold apply
      congr with j
      rw [product_apply]
      have heval := (ContinuousLinearMap.apply ℂ F (w (n-j))).map_tsum
        (summable_comp_entry R S j (n-j)).of_norm
      refine heval.trans (tsum_congr fun i ↦ ?_)
      have hh : n - (j-i) = n-j+i := by omega
      simp [e,f,hh]
    _ = ∑' p, f (e p) := ((e.summable_iff.mpr hf).of_norm.tsum_prod).symm
    _ = ∑' p, f p := e.tsum_eq f
    _ = ∑' j, ∑' i, f (j,i) := hf.of_norm.tsum_prod
    _ = _ := by
      unfold apply
      congr with j
      exact ((R j (n-j)).map_tsum (hs j).of_norm).symm

omit [CompleteSpace F] in
/-- Products of matrices and their action and translation laws. -/
theorem exists_mul [FiniteDimensional ℂ F] : ∃ m : OpMatrix F →L[ℂ] OpMatrix F →L[ℂ] OpMatrix F,
    (∀ R S j k, m R S j k = ∑' i, R (j - i) (k + i) ∘L S i k) ∧
    (∀ R S, ‖m R S‖ ≤ ‖R‖ * ‖S‖) ∧ (∀ R S {w : ℤ → F}, IsRapid w → (m R S).apply w = R.apply (S.apply w)) ∧
    ∀ (L a : ℝ) {R S R' S'}, IsTranslate L a R R' → IsTranslate L a S S' → IsTranslate L a (m R S) (m R' S') := by
  let : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  have hlin (R S : OpMatrix F) : ‖productLinear R S‖ ≤ 1 * ‖R‖ * ‖S‖ := by
    change ‖product R S‖ ≤ _
    simpa only [one_mul] using product_bound R S
  let m := (productLinear (F := F)).mkContinuous₂ 1 hlin
  have hm (R S : OpMatrix F) : m R S = product R S := rfl
  refine ⟨m, product_apply, product_bound, fun R S w hw ↦ product_action R S hw, ?_⟩
  intro L a R S R' S' hR hS j k
  rw [hm, hm, product_apply, product_apply, ← (summable_comp_entry R S j k).of_norm.tsum_const_smul]
  congr with i
  rw [hR, hS, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul, ← Complex.exp_add]
  have he : (2 * Real.pi * Complex.I * (↑(j-i) : ℂ) * a / L : ℂ) +
      (2 * Real.pi * Complex.I * i * a / L) = 2 * Real.pi * Complex.I * j * a / L := by
    push_cast
    ring
  rw [he]

private def realL2 (x : ℤ → ℝ) (hx : Summable fun k ↦ x k ^ 2) : lp (fun _ : ℤ ↦ ℝ) 2 :=
  ⟨x, memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hx)⟩

private theorem norm_realL2 (x : ℤ → ℝ) (hx : Summable fun k ↦ x k ^ 2) :
    ‖realL2 x hx‖ = √(∑' k, x k ^ 2) := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← Real.sqrt_eq_rpow]
  congr 1
  exact tsum_congr fun k ↦ sq_abs (x k)

/-- Young's inequality for kernels pointwise dominated by two convolutions. -/
private theorem young_two {A B x y : ℤ → ℝ} (hA : Summable A) (hB : Summable B)
    (hA₀ : ∀ j, 0 ≤ A j) (hB₀ : ∀ j, 0 ≤ B j)
    (hx : Summable fun k ↦ x k ^ 2) (hy : Summable fun k ↦ y k ^ 2)
    (g : ℤ → ℤ → F) (hg : ∀ j n, ‖g j n‖ ≤ A j * x (n-j) + B j * y (n-j)) :
    ∃ Z : lp (fun _ : ℤ ↦ F) 2, (∀ n, Z n = ∑' j, g j n) ∧
      ‖Z‖ ≤ (∑' j, A j) * √(∑' k, x k ^ 2) + (∑' j, B j) * √(∑' k, y k ^ 2) := by
  let X (j : ℤ) := realL2 (fun n ↦ x (n-j)) (show Summable _ from (Equiv.subRight j).summable_iff.mpr hx)
  let Y (j : ℤ) := realL2 (fun n ↦ y (n-j)) (show Summable _ from (Equiv.subRight j).summable_iff.mpr hy)
  let M (j : ℤ) := A j • X j + B j • Y j
  have hM (j n : ℤ) : ‖g j n‖ ≤ M j n := hg j n
  let G (j : ℤ) : lp (fun _ : ℤ ↦ F) 2 := ⟨g j, (M j).memℓp.mono (hM j)⟩
  have hnX (j : ℤ) : ‖X j‖ = √(∑' k, x k ^ 2) :=
    (norm_realL2 _ _).trans (congrArg Real.sqrt ((Equiv.subRight j).tsum_eq (fun k ↦ x k ^ 2)))
  have hnY (j : ℤ) : ‖Y j‖ = √(∑' k, y k ^ 2) :=
    (norm_realL2 _ _).trans (congrArg Real.sqrt ((Equiv.subRight j).tsum_eq (fun k ↦ y k ^ 2)))
  have hG (j : ℤ) : ‖G j‖ ≤ A j * √(∑' k, x k ^ 2) + B j * √(∑' k, y k ^ 2) := by
    refine (lp.norm_mono (x := G j) (y := M j) (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (fun n ↦ (hM j n).trans (le_abs_self _))).trans ?_
    dsimp [M]
    simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hA₀ j), abs_of_nonneg (hB₀ j), hnX, hnY] using
      norm_add_le (A j • X j) (B j • Y j)
  have hs := (hA.mul_right (√(∑' k, x k ^ 2))).add (hB.mul_right (√(∑' k, y k ^ 2)))
  have hsG := hs.of_nonneg_of_le (fun j ↦ norm_nonneg (G j)) hG
  refine ⟨∑' j, G j, fun n ↦ ?_, (norm_tsum_le_tsum_norm hsG).trans ?_⟩
  · exact (lp.evalCLM ℂ (fun _ : ℤ ↦ F) 2 n).map_tsum hsG.of_norm
  · exact (hsG.tsum_le_tsum hG hs).trans_eq (by
      rw [Summable.tsum_add (hA.mul_right _) (hB.mul_right _), hA.tsum_mul_right, hB.tsum_mul_right])

private theorem rpow_add_bound (s : ℝ) (hs : 0 ≤ s) (j k : ℤ) :
    freqWeight (j+k) ^ s ≤ (2 : ℝ)^s * (freqWeight j ^ s + freqWeight k ^ s) := by
  let a := freqWeight j
  let b := freqWeight k
  have ha := freqWeight_pos j
  have hb := freqWeight_pos k
  have hm : a+b ≤ 2*max a b := by linarith [le_max_left a b, le_max_right a b]
  refine (Real.rpow_le_rpow (freqWeight_pos _).le ((freqWeight_add_le j k).trans hm) hs).trans ?_
  rw [Real.mul_rpow (by norm_num) (le_trans ha.le (le_max_left _ _))]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _)
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact le_add_of_nonneg_left (Real.rpow_nonneg ha.le _)
  · rw [max_eq_left h]; exact le_add_of_nonneg_right (Real.rpow_nonneg hb.le _)

private theorem square_action_bound {s : ℝ} (hs : 0 ≤ s) {R : OpMatrix F} {w : ℤ → F}
    (hR : IsRapid (fun j ↦ R j)) (hw : IsRapid w) :
    SeqSquare s (R.apply w) ∧
    seqNorm s (R.apply w) ≤ (2 : ℝ)^s * (‖R‖ * seqNorm s w + (∑' j, freqWeight j ^ s * ‖R j‖) * seqNorm 0 w) := by
  let C := (2 : ℝ)^s
  let A (j : ℤ) := C * ‖R j‖
  let B (j : ℤ) := C * (freqWeight j ^ s * ‖R j‖)
  let x (k : ℤ) := freqWeight k ^ s * ‖w k‖
  let y (k : ℤ) := ‖w k‖
  have hB : Summable fun j ↦ freqWeight j ^ s * ‖R j‖ := hR s
  have hC : 0 ≤ C := Real.rpow_nonneg (by norm_num) _
  let g (j n : ℤ) := freqWeight n ^ s • R j (n-j) (w (n-j))
  have hg (j n : ℤ) : ‖g j n‖ ≤ A j * x (n-j) + B j * y (n-j) := by
    have hh := (R j (n-j)).le_opNorm (w (n-j))
    rw [show g j n = _ from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (freqWeight_pos n).le _)]
    have hp := rpow_add_bound s hs j (n-j)
    rw [add_sub_cancel] at hp
    calc
      _ ≤ (C * (freqWeight j ^ s + freqWeight (n-j) ^ s)) * (‖R j‖ * ‖w (n-j)‖) :=
        mul_le_mul hp (hh.trans (mul_le_mul_of_nonneg_right (norm_entry_le R j (n-j)) (norm_nonneg _)))
          (norm_nonneg _)
          (mul_nonneg hC (add_nonneg (Real.rpow_nonneg (freqWeight_pos j).le _)
            (Real.rpow_nonneg (freqWeight_pos (n-j)).le _)))
      _ = _ := by dsimp [A,B,x,y]; ring
  obtain ⟨z,hz,hbound⟩ := young_two ((summable_rows R).mul_left C) (hB.mul_left C)
    (fun j ↦ mul_nonneg hC (norm_nonneg _))
    (fun j ↦ mul_nonneg hC (mul_nonneg (Real.rpow_nonneg (freqWeight_pos j).le _) (norm_nonneg _)))
    (hw.square s) (by simpa [SeqSquare] using hw.square 0)
    g hg
  have hz' (n : ℤ) : z n = freqWeight n ^ s • R.apply w n := by
    rw [hz, apply]
    exact tsum_const_smul'' (freqWeight n ^ s)
  have hnorm (n : ℤ) : ‖z n‖ = freqWeight n ^ s * ‖R.apply w n‖ := by
    rw [hz', norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (freqWeight_pos n).le _)]
  have hs₂ : SeqSquare s (R.apply w) := by
    have he := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).1 z.memℓp
    simpa only [SeqSquare, ENNReal.toReal_ofNat, Real.rpow_two, hnorm] using he
  refine ⟨hs₂, ?_⟩
  have hNz : ‖z‖ = seqNorm s (R.apply w) := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal), seqNorm]
    simp only [ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, Real.rpow_two, hnorm]
  rw [← hNz]
  rw [(summable_rows R).tsum_mul_left C, hB.tsum_mul_left C, ← norm_eq] at hbound
  exact hbound.trans_eq (by simp [y,seqNorm,C]; ring)

omit [CompleteSpace F] in
/-- The weighted operator norm, with the high matrix norm multiplying only the low input norm. -/
theorem seqNorm_apply_le [FiniteDimensional ℂ F] (s : ℝ) (hs : 0 ≤ s) :
    ∃ C : ℝ, ∀ (R : OpMatrix F) {w : ℤ → F}, IsRapid (fun j ↦ R j) → IsRapid w → IsRapid (R.apply w) ∧
      seqNorm s (R.apply w) ≤ C * (‖R‖ * seqNorm s w + (∑' j, freqWeight j ^ s * ‖R j‖) * seqNorm 0 w) := by
  let : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  refine ⟨2 ^ s, fun R w hR hw ↦ ⟨isRapid_of_square (fun p ↦ ?_), (square_action_bound hs hR hw).2⟩⟩
  exact (square_action_bound (le_max_right p 0) hR hw).1.mono (le_max_left p 0)

end Product

end OpMatrix

end GPFilament

end
