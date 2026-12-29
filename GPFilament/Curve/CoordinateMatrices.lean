/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.OpMatrix
import all GPFilament.Curve.OpMatrix
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Ring.Units

/-! # Inverting Fourier matrices close to the identity -/

@[expose] public noncomputable section

open Filter Function
open scoped ContDiff

namespace GPFilament.OpMatrix

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- A Fourier multiplier with uniformly bounded entries. -/
def diagonal (b : ℤ → F →L[ℂ] F) {C : ℝ} (hb : ∀ k, ‖b k‖ ≤ C) : OpMatrix F :=
  lp.single 1 0 (boundedRow b hb)

theorem diagonal_entry (b : ℤ → F →L[ℂ] F) {C : ℝ} (hb : ∀ k, ‖b k‖ ≤ C) (j k : ℤ) :
    diagonal b hb j k = if j = 0 then b k else 0 := by
  by_cases hj : j = 0 <;> simp [diagonal, lp.single_apply, hj]

theorem diagonal_action (b : ℤ → F →L[ℂ] F) {C : ℝ} (hb : ∀ k, ‖b k‖ ≤ C) (w : ℤ → F) (n : ℤ) :
    (diagonal b hb).apply w n = b n (w n) := by
  rw [apply, tsum_eq_single 0]
  · simp [diagonal_entry]
  · intro j hj
    simp [diagonal_entry, hj]

theorem diagonal_translate (b : ℤ → F →L[ℂ] F) {C : ℝ} (hb : ∀ k, ‖b k‖ ≤ C) (L a : ℝ) :
    IsTranslate L a (diagonal b hb) (diagonal b hb) := by
  intro j k
  by_cases hj : j = 0 <;> simp [diagonal_entry, hj]

/-- The identity Fourier matrix. -/
def identity : OpMatrix F :=
  diagonal (fun _ ↦ ContinuousLinearMap.id ℂ F) (C := 1) (fun _ ↦ ContinuousLinearMap.norm_id_le)

@[simp] theorem identity_action (w : ℤ → F) : (identity : OpMatrix F).apply w = w :=
  funext fun n ↦ diagonal_action _ _ w n

variable [FiniteDimensional ℂ F]

/-- Matrix multiplication in the shifted-diagonal representation. -/
def composition : OpMatrix F →L[ℂ] OpMatrix F →L[ℂ] OpMatrix F :=
  (exists_mul (F := F)).choose

theorem norm_composition_le (R S : OpMatrix F) : ‖composition R S‖ ≤ ‖R‖ * ‖S‖ :=
  (exists_mul (F := F)).choose_spec.2.1 R S

theorem composition_entry (R S : OpMatrix F) (j k : ℤ) :
    composition R S j k = ∑' i, R (j - i) (k + i) ∘L S i k :=
  (exists_mul (F := F)).choose_spec.1 R S j k

omit [FiniteDimensional ℂ F] in
/-- On bounded sequences, matrix action is bounded in the sup norm. -/
theorem apply_bound (R : OpMatrix F) {w : ℤ → F} {B : ℝ}
    (hw : ∀ k, ‖w k‖ ≤ B) (n : ℤ) : ‖R.apply w n‖ ≤ ‖R‖ * B := by
  have hb (j : ℤ) : ‖R j (n - j) (w (n - j))‖ ≤ ‖R j‖ * B :=
    ((R j (n-j)).le_opNorm _).trans
      (mul_le_mul (norm_entry_le R _ _) (hw _) (norm_nonneg _) (norm_nonneg _))
  have ht := (summable_rows R).mul_right B
  have hs := ht.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb
  exact ((norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hb ht)).trans_eq (by
    rw [norm_eq, (summable_rows R).tsum_mul_right])

omit [FiniteDimensional ℂ F] in
theorem summable_action (R : OpMatrix F) {w : ℤ → F} {B : ℝ} (hw : ∀ k, ‖w k‖ ≤ B) (n : ℤ) :
    Summable fun j ↦ ‖R j (n - j) (w (n - j))‖ :=
  ((summable_rows R).mul_right B).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦
    ((R j (n-j)).le_opNorm _).trans
      (mul_le_mul (norm_entry_le R _ _) (hw _) (norm_nonneg _) (norm_nonneg _))

variable [CompleteSpace F]

omit [FiniteDimensional ℂ F] in
theorem add_action (R S : OpMatrix F) {w : ℤ → F} {B : ℝ} (hw : ∀ k, ‖w k‖ ≤ B) :
    (R + S).apply w = R.apply w + S.apply w := by
  funext n
  change (∑' j, (R j (n-j) (w (n-j)) + S j (n-j) (w (n-j)))) =
    (∑' j, R j (n-j) (w (n-j))) + ∑' j, S j (n-j) (w (n-j))
  exact (summable_action R hw n).of_norm.tsum_add (summable_action S hw n).of_norm

omit [FiniteDimensional ℂ F] in
theorem sub_action (R S : OpMatrix F) {w : ℤ → F} {B : ℝ} (hw : ∀ k, ‖w k‖ ≤ B) :
    (R - S).apply w = R.apply w - S.apply w := by
  funext n
  change (∑' j, (R j (n-j) (w (n-j)) - S j (n-j) (w (n-j)))) =
    (∑' j, R j (n-j) (w (n-j))) - ∑' j, S j (n-j) (w (n-j))
  exact (summable_action R hw n).of_norm.tsum_sub (summable_action S hw n).of_norm

/-- A product acts by composition on all bounded sequences. -/
theorem composition_action (R S : OpMatrix F) {w : ℤ → F} {B : ℝ} (hwB : ∀ k, ‖w k‖ ≤ B) :
    (composition R S).apply w = R.apply (S.apply w) := by
  funext n
  let f (ji : ℤ × ℤ) := R ji.1 (n-ji.1) (S ji.2 (n-ji.1-ji.2) (w (n-ji.1-ji.2)))
  have hb (p : ℤ × ℤ) : ‖f p‖ ≤ ‖R p.1‖ * (‖S p.2‖ * B) := by
    refine ((R p.1 (n-p.1)).le_opNorm _).trans ?_
    exact mul_le_mul (norm_entry_le R _ _)
      (((S p.2 (n-p.1-p.2)).le_opNorm _).trans
        (mul_le_mul (norm_entry_le S _ _) (hwB _) (norm_nonneg _) (norm_nonneg _)))
      (norm_nonneg _) (norm_nonneg _)
  have hB : 0 ≤ B := (norm_nonneg (w 0)).trans (hwB 0)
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
      rw [composition_entry]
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

omit [CompleteSpace F] [FiniteDimensional ℂ F] in
theorem action_single (R : OpMatrix F) (k n : ℤ) (x : F) :
    R.apply (Pi.single k x) n = R (n - k) k x := by
  rw [apply, tsum_eq_single (n - k)]
  · simp
  · intro j hj
    have h : n - j ≠ k := by omega
    simp [Pi.single_eq_of_ne h]

omit [CompleteSpace F] [FiniteDimensional ℂ F] in
theorem eq_of_bounded_actions {R S : OpMatrix F}
    (h : ∀ w : ℤ → F, (∃ B : ℝ, ∀ k, ‖w k‖ ≤ B) → R.apply w = S.apply w) : R = S := by
  classical
  apply lp.ext
  funext j
  apply lp.ext
  funext k
  ext x
  have hex : ∃ B : ℝ, ∀ k', ‖(Pi.single k x : ℤ → F) k'‖ ≤ B := by
    refine ⟨‖x‖, fun k' ↦ ?_⟩
    by_cases hk' : k' = k <;> simp [hk']
  have he := congrFun (h (Pi.single k x) hex) (k + j)
  simpa only [action_single, add_sub_cancel_left] using he

theorem composition_assoc (R S P : OpMatrix F) :
    composition (composition R S) P = composition R (composition S P) := by
  apply eq_of_bounded_actions
  intro w ⟨B,hB⟩
  rw [composition_action _ _ hB, composition_action _ _ hB, composition_action _ _ hB,
    composition_action _ _ (apply_bound P hB)]

@[simp] theorem composition_identity (R : OpMatrix F) : composition R identity = R := by
  apply eq_of_bounded_actions
  rintro w ⟨B,hB⟩
  rw [composition_action _ _ hB, identity_action]

@[simp] theorem identity_composition (R : OpMatrix F) : composition identity R = R := by
  apply eq_of_bounded_actions
  rintro w ⟨B,hB⟩
  rw [composition_action _ _ hB, identity_action]

omit [CompleteSpace F] in
theorem composition_translate {L a : ℝ} {R S R' S' : OpMatrix F}
    (hR : IsTranslate L a R R') (hS : IsTranslate L a S S') :
    IsTranslate L a (composition R S) (composition R' S') :=
  (exists_mul (F := F)).choose_spec.2.2.2 L a hR hS

private theorem phase_norm (L a : ℝ) (j : ℤ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * j * a / L)‖ = 1 := by
  have he : (2 * Real.pi * Complex.I * j * a / L : ℂ) =
      ((2 * Real.pi * j * a / L : ℝ) : ℂ) * Complex.I := by push_cast; ring
  simp [he, Complex.norm_exp]

section Translate

omit [CompleteSpace F] [FiniteDimensional ℂ F]

/-- Shift the origin in the base circle by multiplying each shifted diagonal by a phase. -/
def translate (L a : ℝ) (R : OpMatrix F) : OpMatrix F :=
  ofEntries (fun j k ↦ Complex.exp (2 * Real.pi * Complex.I * j * a / L) • R j k)
    (summable_rows R) fun j k ↦ by
      rw [norm_smul, phase_norm, one_mul]
      exact norm_entry_le R _ _

theorem isTranslate_translate (L a : ℝ) (R : OpMatrix F) : IsTranslate L a R (translate L a R) :=
  fun _ _ ↦ rfl

theorem eq_translate {L a : ℝ} {R R' : OpMatrix F} (h : IsTranslate L a R R') : R' = translate L a R := by
  apply lp.ext
  funext j
  apply lp.ext
  funext k
  exact h j k

theorem norm_translate (L a : ℝ) (R : OpMatrix F) : ‖translate L a R‖ = ‖R‖ := by
  rw [norm_eq, norm_eq]
  congr with j
  have he : translate L a R j = Complex.exp (2 * Real.pi * Complex.I * j * a / L) • R j :=
    lp.ext (funext fun _ ↦ rfl)
  rw [he, norm_smul, phase_norm, one_mul]

/-- Translation of a Fourier matrix is a real-linear isometry. -/
def translateCLM (L a : ℝ) : OpMatrix F →L[ℝ] OpMatrix F :=
  LinearMap.mkContinuous
    { toFun := translate L a
      map_add' := fun R S ↦ by
        apply lp.ext
        funext j
        apply lp.ext
        funext k
        let c := Complex.exp (2 * Real.pi * Complex.I * j * a / L)
        change c • (R j k + S j k) = c • R j k + c • S j k
        exact smul_add _ _ _
      map_smul' := fun c R ↦ by
        apply lp.ext
        funext j
        apply lp.ext
        funext k
        change (Complex.exp (2 * Real.pi * Complex.I * j * a / L)) • (c • R j k) =
          c • (Complex.exp (2 * Real.pi * Complex.I * j * a / L)) • R j k
        exact smul_comm _ _ _ }
    1 (fun R ↦ by change ‖translate L a R‖ ≤ _; rw [norm_translate,one_mul])

end Translate

open ContinuousLinearMap in
private theorem invertible_composition {R : OpMatrix F} (h : ‖R - identity‖ < 1) :
    (composition R).IsInvertible := by
  have he : composition (identity : OpMatrix F) = .id ℂ _ := by
    apply ContinuousLinearMap.ext
    intro S
    exact identity_composition S
  have hn : ‖composition R - 1‖ < 1 := by
    rw [show (1 : OpMatrix F →L[ℂ] OpMatrix F) = composition identity from he.symm, ← map_sub]
    exact ((opNorm_le_bound _ (norm_nonneg _) (norm_composition_le _)).trans_lt h)
  have hn' : ‖1 - composition R‖ < 1 := by
    exact (norm_sub_rev (1 : OpMatrix F →L[ℂ] OpMatrix F) (composition R)).trans_lt hn
  let u := Units.oneSub (1 - composition R) hn'
  refine ⟨ContinuousLinearEquiv.unitsEquiv ℂ (OpMatrix F) u, ?_⟩
  apply ContinuousLinearMap.ext
  intro S
  simp [u]

/-- The inverse on the ball of radius one about the identity matrix. -/
def inverseNearIdentity (R : OpMatrix F) : OpMatrix F :=
  (composition R).inverse identity

theorem composition_inverseNearIdentity {R : OpMatrix F} (h : ‖R - identity‖ < 1) :
    composition R (inverseNearIdentity R) = identity := by
  exact DFunLike.congr_fun (invertible_composition h).self_comp_inverse identity

theorem inverseNearIdentity_composition {R : OpMatrix F} (h : ‖R - identity‖ < 1) :
    composition (inverseNearIdentity R) R = identity := by
  have hi := invertible_composition h
  apply hi.injective
  rw [← composition_assoc, composition_inverseNearIdentity h, identity_composition, composition_identity]

theorem inverseNearIdentity_smooth :
    ContDiffOn ℝ ∞ (inverseNearIdentity (F := F)) {R | ‖R - identity‖ < 1} := by
  intro R hR
  have hC : ContDiff ℂ ∞ (composition (F := F)) := ContinuousLinearMap.contDiff _
  have hI := (invertible_composition hR).contDiffAt_map_inverse (𝕜 := ℂ) (n := ∞)
  let ev := ContinuousLinearMap.apply ℂ (OpMatrix F) (identity : OpMatrix F)
  exact ((ev.contDiff.contDiffAt.comp R (hI.comp R hC.contDiffAt)).restrict_scalars ℝ).contDiffWithinAt

theorem inverseNearIdentity_translate {L a : ℝ} {R R' : OpMatrix F}
    (h : ‖R - identity‖ < 1) (h' : ‖R' - identity‖ < 1) (ht : IsTranslate L a R R') :
    IsTranslate L a (inverseNearIdentity R) (inverseNearIdentity R') := by
  have he := composition_translate ht (isTranslate_translate L a (inverseNearIdentity R))
  rw [composition_inverseNearIdentity h] at he
  have hI : IsTranslate L a (identity : OpMatrix F) identity := diagonal_translate _ _ L a
  have hEq : composition R' (translate L a (inverseNearIdentity R)) = identity :=
    (eq_translate he).trans (eq_translate hI).symm
  have hh : inverseNearIdentity R' = translate L a (inverseNearIdentity R) :=
    (invertible_composition h').injective ((composition_inverseNearIdentity h').trans hEq.symm)
  rw [hh]
  exact isTranslate_translate _ _ _

end GPFilament.OpMatrix
