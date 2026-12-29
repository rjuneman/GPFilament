/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.OpMatrix
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import all GPFilament.Curve.OpMatrix

/-! # Sequence and matrix norms for the time reconstruction -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function BigOperators
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace GPFilament

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- A path of sequences that is smooth in time, with all time derivatives rapidly decreasing, uniformly in time. -/
def IsSmoothSeq {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (T : ℝ) (V : ℝ → ℤ → G) : Prop :=
  (∀ n, ContDiffOn ℝ ∞ (V · n) (Icc 0 T)) ∧ ∀ (j : ℕ) (s : ℝ), ∃ R, ∀ t ∈ Icc 0 T,
    IsRapid (fun n ↦ iteratedDerivWithin j (V · n) (Icc 0 T) t) ∧ seqNorm s (fun n ↦ iteratedDerivWithin j (V · n) (Icc 0 T) t) ≤ R

/-- The mass `Σ_l ⟨l⟩^q ‖R_l‖` of a matrix. -/
def OpMatrix.mass (q : ℝ) (R : OpMatrix F) : ℝ := ∑' l, freqWeight l ^ q * ‖R l‖

/-- A path of matrices that is smooth in time, with all time derivatives rapidly decreasing off the diagonal, uniformly in time. -/
def IsSmoothMatrix (T : ℝ) (B : ℝ → OpMatrix F) : Prop :=
  ContDiffOn ℝ ∞ B (Icc 0 T) ∧ ∀ (j : ℕ) (q : ℝ), ∃ R, ∀ t ∈ Icc 0 T,
    IsRapid (fun l ↦ iteratedDerivWithin j B (Icc 0 T) t l) ∧ (iteratedDerivWithin j B (Icc 0 T) t).mass q ≤ R

namespace TimeScaled

omit [FiniteDimensional ℂ F] in
theorem mass_zero (R : OpMatrix F) : R.mass 0 = ‖R‖ := by
  simp [OpMatrix.mass,OpMatrix.norm_eq]

omit [FiniteDimensional ℂ F] in
theorem mass_nonneg (q : ℝ) (R : OpMatrix F) : 0 ≤ R.mass q := by
  exact tsum_nonneg fun l ↦ mul_nonneg (Real.rpow_nonneg (freqWeight_pos l).le _) (norm_nonneg _)

theorem action_bound (q : ℝ) (hq : 0 ≤ q) (R : OpMatrix F) (v : ℤ → F)
    (hR : IsRapid (fun l ↦ R l)) (hv : IsRapid v) :
    IsRapid (R.apply v) ∧ seqNorm q (R.apply v) ≤
      (2 : ℝ)^q * (R.mass 0 * seqNorm q v + R.mass q * seqNorm 0 v) := by
  let : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  refine ⟨?_,?_⟩
  · obtain ⟨_,H⟩ := OpMatrix.seqNorm_apply_le (F := F) q hq
    exact (H R hR hv).1
  · rw [mass_zero]
    exact (OpMatrix.square_action_bound hq hR hv).2

section Seq

variable {G : Type*} [NormedAddCommGroup G]

theorem rapid_add {v w : ℤ → G} (hv : IsRapid v) (hw : IsRapid w) : IsRapid (v+w) := by
  intro q
  exact ((hv q).add (hw q)).of_nonneg_of_le
    (fun n ↦ mul_nonneg (Real.rpow_nonneg (freqWeight_pos n).le _) (norm_nonneg _))
    (fun n ↦ by
      change freqWeight n ^ q * ‖v n+w n‖ ≤ freqWeight n ^ q * ‖v n‖ + freqWeight n ^ q * ‖w n‖
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.rpow_nonneg (freqWeight_pos n).le _))

theorem rapid_zero : IsRapid (0 : ℤ → G) := fun q ↦ by simp

/-- Realise the weighted sequence as an `ℓ²` element. -/
def weighted (q : ℝ) [NormedSpace ℝ G] (v : ℤ → G) (hv : SeqSquare q v) : lp (fun _ : ℤ ↦ G) 2 :=
  ⟨fun n ↦ freqWeight n ^ q • v n, memℓp_gen (by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg (freqWeight_pos _).le _)]
    exact hv)⟩

theorem norm_weighted (q : ℝ) [NormedSpace ℝ G] (v : ℤ → G) (hv : SeqSquare q v) :
    ‖weighted q v hv‖ = seqNorm q v := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  have H (n : ℤ) : ‖weighted q v hv n‖ = freqWeight n ^ q * ‖v n‖ := by
    change ‖freqWeight n ^ q • v n‖ = _
    rw [norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg (freqWeight_pos n).le _)]
  simp only [H,ENNReal.toReal_ofNat,Real.rpow_two,← Real.sqrt_eq_rpow,seqNorm]

theorem seqNorm_add [NormedSpace ℝ G] (q : ℝ) {v w : ℤ → G} (hv : IsRapid v) (hw : IsRapid w) :
    seqNorm q (v+w) ≤ seqNorm q v + seqNorm q w := by
  have he : weighted q (v+w) ((rapid_add hv hw).square q) =
      weighted q v (hv.square q) + weighted q w (hw.square q) := by
    apply lp.ext
    funext n
    exact smul_add _ _ _
  rw [← norm_weighted q _ ((rapid_add hv hw).square q),he]
  simpa only [norm_weighted] using
    (norm_add_le (weighted q v (hv.square q)) (weighted q w (hw.square q)))

theorem seqNorm_zero (q : ℝ) : seqNorm q (0 : ℤ → G) = 0 := by simp [seqNorm]

theorem rapid_listSum {ι : Type*} (l : List ι) (v : ι → ℤ → G)
    (hv : ∀ i ∈ l, IsRapid (v i)) : IsRapid (l.map v).sum := by
  induction l with
  | nil => exact rapid_zero
  | cons i l ih =>
    exact rapid_add (hv i (by simp)) (ih fun j hj ↦ hv j (by simp [hj]))

theorem seqNorm_listSum [NormedSpace ℝ G] {ι : Type*} (q : ℝ) (l : List ι)
    (v : ι → ℤ → G) (hv : ∀ i ∈ l, IsRapid (v i)) :
    seqNorm q (l.map v).sum ≤ (l.map fun i ↦ seqNorm q (v i)).sum := by
  induction l with
  | nil => simp [seqNorm_zero]
  | cons i l ih =>
    have H (j : ι) (hj : j ∈ l) : IsRapid (v j) := hv j (by simp [hj])
    simp only [List.map_cons,List.sum_cons]
    exact (seqNorm_add q (hv i (by simp)) (rapid_listSum l v H)).trans
      (add_le_add le_rfl (ih H))

end Seq

omit [FiniteDimensional ℂ F] in
theorem diagonal_bound (D : ℤ → ℂ) {K α q : ℝ} (hK : 0 ≤ K)
    (hD : ∀ n, ‖D n‖ ≤ K * freqWeight n ^ α) {v : ℤ → F} (hv : IsRapid v) :
    IsRapid (fun n ↦ D n • v n) ∧ seqNorm q (fun n ↦ D n • v n) ≤ K * seqNorm (q+α) v := by
  have h (s : ℝ) (n : ℤ) : freqWeight n ^ s * ‖D n • v n‖ ≤
      K * (freqWeight n ^ (s+α) * ‖v n‖) := by
    rw [norm_smul,Real.rpow_add (freqWeight_pos n)]
    calc
      _ ≤ freqWeight n ^ s * ((K * freqWeight n ^ α) * ‖v n‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hD n) (norm_nonneg _))
          (Real.rpow_nonneg (freqWeight_pos n).le _)
      _ = _ := by ring
  have hr : IsRapid (fun n ↦ D n • v n) := fun s ↦ ((hv (s+α)).mul_left K).of_nonneg_of_le
    (fun n ↦ mul_nonneg (Real.rpow_nonneg (freqWeight_pos n).le _) (norm_nonneg _)) (h s)
  refine ⟨hr,?_⟩
  let z := weighted (q+α) v (hv.square _)
  let y := weighted q (fun n ↦ D n • v n) (hr.square _)
  have he (n : ℤ) : ‖y n‖ ≤ ‖(K • z : lp (fun _ : ℤ ↦ F) 2) n‖ := by
    change ‖freqWeight n ^ q • (D n • v n)‖ ≤ ‖K • (freqWeight n ^ (q+α) • v n)‖
    simp only [norm_smul,Real.norm_of_nonneg hK,
      Real.norm_of_nonneg (Real.rpow_nonneg (freqWeight_pos n).le _)]
    simpa only [norm_smul] using h q n
  have H := lp.norm_mono (x := y) (y := K • z) (by norm_num : (2 : ℝ≥0∞) ≠ 0) he
  simpa only [y,z,norm_weighted,norm_smul,Real.norm_of_nonneg hK] using H

end TimeScaled

end GPFilament

end
