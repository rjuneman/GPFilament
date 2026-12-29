/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.Circle
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Data.Nat.Choose.Sum

/-!
# Tame products and compositions on the circle

Part of node S2 of `BLUEPRINT.md`: the one-dimensional product estimate of §4 of the paper, with the low norm in `H¹`, and the
estimate for the composition with a smooth map. The constants are chosen before the functions.
-/

@[expose] public section

open scoped BigOperators ContDiff Interval
open Function MeasureTheory

noncomputable section

namespace GPFilament

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {L : ℝ} {f : ℝ → E} {g : ℝ → F}

namespace IsSmoothPeriodic

omit [CompleteSpace E] [CompleteSpace F] [CompleteSpace G] in
theorem bilin (B : E →L[ℝ] F →L[ℝ] G) (hf : IsSmoothPeriodic L f) (hg : IsSmoothPeriodic L g) :
    IsSmoothPeriodic L (fun s => B (f s) (g s)) := by
  refine ⟨(B.contDiff.comp hf.smooth).clm_apply hg.smooth, fun s => ?_⟩
  exact congrArg₂ (fun x y => B x y) (hf.periodic s) (hg.periodic s)

omit [CompleteSpace E] [CompleteSpace F] in
theorem comp {U : Set E} {Θ : E → F} (hΘ : ContDiffOn ℝ ∞ Θ U)
    (hf : IsSmoothPeriodic L f) (hfU : ∀ s, f s ∈ U) : IsSmoothPeriodic L (Θ ∘ f) :=
  ⟨hΘ.comp_contDiff hf.smooth hfU, fun s => congrArg Θ (hf.periodic s)⟩

end IsSmoothPeriodic

private def fraction (m i : ℕ) : ℝ := ((i - 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)

/-- A common interpolation bound for the finitely many grades used in a product. -/
private theorem exists_grade_bound (hL : 0 < L) {m : ℕ} (hm : 1 ≤ m) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] {u : ℝ → H}, IsSmoothPeriodic L u → ∀ {i : ℕ}, 1 ≤ i → i ≤ m →
      ∀ {X : ℝ}, 1 ≤ X → circleNorm L m u ≤ circleNorm L 1 u * X →
        circleNorm L i u ≤ D * circleNorm L 1 u * X ^ fraction m i := by
  by_cases hm1 : m = 1
  · subst m
    refine ⟨1, le_rfl, ?_⟩
    intro H _ _ _ u hu i hi him X hX hhigh
    have : i = 1 := by omega
    subst i
    simp [fraction]
  have hd : 0 < m - 1 := by omega
  let D := Real.exp (((m - 1 : ℕ) : ℝ) * Real.log 2 * (m : ℝ)^2)
  have hD : 1 ≤ D := Real.one_le_exp (by positivity)
  refine ⟨D, hD, ?_⟩
  intro H _ _ _ u hu i hi him X hX hhigh
  have hDpow : D ≤ D ^ (m - 1) := by
    simpa using pow_le_pow_right₀ hD (show 1 ≤ m - 1 by omega)
  have hXpow : (X ^ fraction m i) ^ (m - 1) = X ^ (i - 1) := by
    rw [← Real.rpow_mul_natCast (zero_le_one.trans hX), fraction,
      div_mul_cancel₀ _ (by exact_mod_cast hd.ne'), Real.rpow_natCast]
  have hu0 := circleNorm_nonneg L 1 u
  have hum := circleNorm_nonneg L m u
  have hD0 := zero_le_one.trans hD
  have hX0 := zero_le_one.trans hX
  apply (pow_le_pow_iff_left₀ (circleNorm_nonneg _ _ _) (by positivity) hd.ne').mp
  calc
    _ ≤ D * (circleNorm L 1 u ^ (m - i) * circleNorm L m u ^ (i - 1)) :=
      circleNorm_interpolate_le hL hi him hu
    _ ≤ D ^ (m - 1) * (circleNorm L 1 u ^ (m - i) * (circleNorm L 1 u * X) ^ (i - 1)) := by
      gcongr
    _ = D ^ (m - 1) * ((circleNorm L 1 u ^ (m - i) * circleNorm L 1 u ^ (i - 1)) *
        X ^ (i - 1)) := by rw [mul_pow]; ring
    _ = _ := by
      rw [← pow_add, show m - i + (i - 1) = m - 1 by omega, mul_pow, mul_pow, hXpow]
      ring

private theorem circleL2_scale (L a : ℝ) (v : ℝ → ℝ) :
    circleL2 L (fun s => a * v s) = |a| * circleL2 L v := by
  unfold circleL2
  simp_rw [Real.norm_eq_abs, abs_mul, mul_pow, intervalIntegral.integral_const_mul,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _)]

private theorem circleL2_sum_le {ι : Type*} (hL : 0 ≤ L) (s : Finset ι) (v : ι → ℝ → ℝ)
    (hv : ∀ i, Continuous (v i)) :
    circleL2 L (fun x => ∑ i ∈ s, v i x) ≤ ∑ i ∈ s, circleL2 L (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [circleL2]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (circleL2_add_le hL (hv i) (continuous_finsetSum _ fun j _ => hv j)).trans
      (add_le_add le_rfl ih)

omit [InnerProductSpace ℝ G] [CompleteSpace G] in
private theorem circleL2_le_sum_of_bound {ι : Type*} {v : ι → ℝ → ℝ} {u : ℝ → G}
    (hL : 0 ≤ L) (hu : Continuous u) (s : Finset ι) (hv : ∀ i, Continuous (v i))
    (hb : ∀ x, ‖u x‖ ≤ ∑ i ∈ s, v i x) : circleL2 L u ≤ ∑ i ∈ s, circleL2 L (v i) := by
  have h := circleL2_le_of_bound hL hu (continuous_finsetSum s fun j _ => hv j) zero_le_one
    (fun x => by simpa only [one_mul, Real.norm_eq_abs] using (hb x).trans (le_abs_self _))
  rw [one_mul] at h
  exact h.trans (circleL2_sum_le hL s v hv)

omit [CompleteSpace E] [CompleteSpace F] in
private theorem mixed_deriv_bound {m i j : ℕ} (hm : 1 ≤ m) (hi : i < m) (hij : i + j ≤ m)
    (hL : 0 ≤ L) (hf : IsSmoothPeriodic L f) (hg : IsSmoothPeriodic L g)
    {X C Df Dg : ℝ} (hX : 1 ≤ X) (hC : 0 ≤ C) (hDf : 0 ≤ Df) (hDg : 0 ≤ Dg)
    (hsup' : ∀ s, ‖iteratedDeriv i f s‖ ≤ C * circleNorm L (i + 1) f)
    (hif : circleNorm L (i + 1) f ≤ Df * circleNorm L 1 f * X ^ fraction m (i + 1))
    (hjg : circleNorm L (max 1 j) g ≤ Dg * circleNorm L 1 g * X ^ fraction m (max 1 j)) :
    circleL2 L (fun s => ‖iteratedDeriv i f s‖ * ‖iteratedDeriv j g s‖) ≤
      C * Df * Dg * (circleNorm L 1 f * circleNorm L 1 g) * X := by
  have hfcont := (hf.iteratedDeriv i).smooth.continuous
  have hgcont := (hg.iteratedDeriv j).smooth.continuous
  have hfn := circleNorm_nonneg L 1 f
  have hgn := circleNorm_nonneg L 1 g
  have hsup s := (hsup' s).trans (mul_le_mul_of_nonneg_left hif hC)
  have hL2 := circleL2_le_of_bound (v := iteratedDeriv j g) hL (hfcont.norm.mul hgcont.norm) hgcont
    (show 0 ≤ C * (Df * circleNorm L 1 f * X ^ fraction m (i + 1)) by positivity) (fun s => by
      simp only [Pi.mul_apply]
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hsup s) (norm_nonneg _))
  have hL2g := (circleL2_iteratedDeriv_le (f := g) hL (le_max_right 1 j)).trans hjg
  have hex : fraction m (i + 1) + fraction m (max 1 j) ≤ 1 := by
    by_cases h : m = 1
    · simp [fraction, h]
    have hd : 0 < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
    have hs : (i + 1 - 1 : ℕ) + (max 1 j - 1) ≤ m - 1 := by omega
    unfold fraction
    rw [← add_div, div_le_iff₀ hd, one_mul, ← Nat.cast_add]
    exact_mod_cast hs
  calc
    _ ≤ (C * (Df * circleNorm L 1 f * X ^ fraction m (i + 1))) *
        (Dg * circleNorm L 1 g * X ^ fraction m (max 1 j)) :=
      hL2.trans (mul_le_mul_of_nonneg_left hL2g (by positivity))
    _ = C * Df * Dg * (circleNorm L 1 f * circleNorm L 1 g) *
        X ^ (fraction m (i + 1) + fraction m (max 1 j)) := by
      rw [Real.rpow_add (zero_lt_one.trans_le hX)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_exponent_le hX hex).trans_eq (Real.rpow_one X)) (by positivity)

omit [CompleteSpace G] in
/-- Tame Sobolev estimate for a continuous bilinear map applied pointwise. -/
theorem circleNorm_bilin [CompleteSpace G] {L : ℝ} (hL : 0 < L) {m : ℕ} (hm : 1 ≤ m) :
    ∃ C : ℝ, ∀ (B : E →L[ℝ] F →L[ℝ] G) {f : ℝ → E} {g : ℝ → F},
      IsSmoothPeriodic L f → IsSmoothPeriodic L g →
      circleNorm L m (fun s => B (f s) (g s)) ≤
        C * ‖B‖ * (circleNorm L m f * circleNorm L 1 g + circleNorm L 1 f * circleNorm L m g) := by
  obtain ⟨Cf, hCf⟩ := norm_le_circleNorm hL
  obtain ⟨Cg, hCg⟩ := norm_le_circleNorm hL
  obtain ⟨Df, hDf, hIf⟩ := exists_grade_bound hL hm
  obtain ⟨Dg, hDg, hIg⟩ := exists_grade_bound hL hm
  let C := max 1 (max Cf Cg)
  have hC : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
  refine ⟨√(m + 1 : ℝ) * (2 : ℝ)^m * (C * Df * Dg), ?_⟩
  intro B f g hf hg
  by_cases hf0 : f = 0
  · subst f
    simp
    exact (circleNorm_zero (E := G) L m).le
  by_cases hg0 : g = 0
  · subst g
    simp
    exact (circleNorm_zero (E := G) L m).le
  let A := circleNorm L 1 f
  let D := circleNorm L 1 g
  let U := circleNorm L m f
  let V := circleNorm L m g
  have hA : 0 < A := lt_of_le_of_ne (circleNorm_nonneg _ _ _)
    (Ne.symm (mt (circleNorm_eq_zero_iff hL hf 1).mp hf0))
  have hD : 0 < D := lt_of_le_of_ne (circleNorm_nonneg _ _ _)
    (Ne.symm (mt (circleNorm_eq_zero_iff hL hg 1).mp hg0))
  have hU : 0 ≤ U := circleNorm_nonneg _ _ _
  have hV : 0 ≤ V := circleNorm_nonneg _ _ _
  let X := max (U / A) (V / D)
  have hX : 1 ≤ X := ((le_div_iff₀ hA).mpr (by simpa only [one_mul] using
    (circleNorm_mono (f := f) hL.le hm))).trans (le_max_left _ _)
  have hUX : U ≤ A * X := by rw [mul_comm]; exact (div_le_iff₀ hA).mp (le_max_left _ _)
  have hVX : V ≤ D * X := by rw [mul_comm]; exact (div_le_iff₀ hD).mp (le_max_right _ _)
  have hXY : (A * D) * X ≤ U * D + A * V := by
    rcases le_total (U / A) (V / D) with h | h
    · dsimp [X]; rw [max_eq_right h]; field_simp; nlinarith
    · dsimp [X]; rw [max_eq_left h]; field_simp; nlinarith
  have hterm (i j : ℕ) (hij : i + j ≤ m) :
      circleL2 L (fun s => ‖iteratedDeriv i f s‖ * ‖iteratedDeriv j g s‖) ≤
        C * Df * Dg * (A * D) * X := by
    by_cases hi : i < m
    · exact mixed_deriv_bound hm hi hij hL.le hf hg hX hC (zero_le_one.trans hDf)
        (zero_le_one.trans hDg) (fun s => (hCf (hf.iteratedDeriv i) s).trans
          (mul_le_mul ((le_max_left Cf Cg).trans (le_max_right 1 _))
            (circleNorm_one_iteratedDeriv_le hL.le i) (circleNorm_nonneg _ _ _) hC))
        (hIf hf (by omega) (by omega) hX hUX) (hIg hg (by omega) (by omega) hX hVX)
    · have h' := mixed_deriv_bound hm (show j < m by omega) (show j + i ≤ m by omega) hL.le hg hf
        hX hC (zero_le_one.trans hDg) (zero_le_one.trans hDf) (fun s =>
          (hCg (hg.iteratedDeriv j) s).trans
            (mul_le_mul ((le_max_right Cf Cg).trans (le_max_right 1 _))
              (circleNorm_one_iteratedDeriv_le hL.le j) (circleNorm_nonneg _ _ _) hC))
        (hIg hg (by omega) (by omega) hX hVX) (hIf hf (by omega) (by omega) hX hUX)
      simpa only [mul_comm, mul_left_comm, mul_assoc] using h'
  have hfg := IsSmoothPeriodic.bilin B hf hg
  let K := C * Df * Dg * (U * D + A * V)
  have hK : 0 ≤ K := by positivity
  have hbound (q : ℕ) (hq : q ≤ m) :
      circleL2 L (iteratedDeriv q (fun s => B (f s) (g s))) ≤ (2 : ℝ)^m * ‖B‖ * K := by
    let v := fun i s => (‖B‖ * (q.choose i : ℝ)) *
      (‖iteratedDeriv i f s‖ * ‖iteratedDeriv (q - i) g s‖)
    have hv i : Continuous (v i) := ((hf.iteratedDeriv i).smooth.continuous.norm.mul
      (hg.iteratedDeriv (q - i)).smooth.continuous.norm).const_mul _
    have hp s : ‖iteratedDeriv q (fun x => B (f x) (g x)) s‖ ≤ ∑ i ∈ Finset.range (q + 1), v i s := by
      have h := B.norm_iteratedFDeriv_le_of_bilinear hf.smooth hg.smooth s (show q ≤ (∞ : ℕ∞ω) by simp)
      simp_rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Finset.mul_sum, mul_assoc] at h
      simpa only [v, mul_assoc] using h
    calc
      _ ≤ ∑ i ∈ Finset.range (q + 1), circleL2 L (v i) :=
        circleL2_le_sum_of_bound hL.le (hfg.iteratedDeriv q).smooth.continuous _ hv hp
      _ ≤ ∑ i ∈ Finset.range (q + 1), (‖B‖ * (q.choose i : ℝ)) * K := by
        apply Finset.sum_le_sum
        intro i hi
        have hiq := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        rw [show v i = _ by rfl, circleL2_scale, abs_of_nonneg (by positivity)]
        have ht := hterm i (q - i) (by omega)
        refine mul_le_mul_of_nonneg_left (ht.trans ?_) (by positivity)
        dsimp [K]
        rw [mul_assoc (C * Df * Dg)]
        exact mul_le_mul_of_nonneg_left hXY (by positivity)
      _ = (2 : ℝ)^q * ‖B‖ * K := by
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, ← Nat.cast_sum,
          Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
        ring
      _ ≤ _ := by gcongr; norm_num
  have h := circleNorm_le_of_L2_bound (f := fun s => B (f s) (g s)) hL.le
    (show 0 ≤ (2 : ℝ)^m * ‖B‖ * K by positivity) hbound
  convert h using 1
  dsimp [K, U, V, A, D]
  ring

omit [CompleteSpace E] in
private theorem partition_bound {m q : ℕ} (hm : 1 ≤ m) (hq : q ≤ m) (hq0 : 0 < q)
    (p : OrderedFinpartition q) (hL : 0 ≤ L) (hf : IsSmoothPeriodic L f)
    {X D R : ℝ} (hX : 1 ≤ X) (hD : 1 ≤ D) (hR : 1 ≤ R)
    (hhigh : circleNorm L 1 f * X = circleNorm L m f)
    (hsup : ∀ i < m, ∀ s, ‖iteratedDeriv i f s‖ ≤ D * R * X ^ fraction m (i + 1))
    (h2 : ∀ i, 1 ≤ i → i ≤ m → circleL2 L (iteratedDeriv i f) ≤
      D * circleNorm L 1 f * X ^ fraction m i) :
    circleL2 L (fun s => ∏ i : Fin p.length, ‖iteratedDeriv (p.partSize i) f s‖) ≤
      (D * R)^m * D * circleNorm L m f := by
  classical
  let j : Fin p.length := ⟨0, p.length_pos hq0⟩
  let S := (Finset.univ : Finset (Fin p.length)).erase j
  let w := fun i : Fin p.length => fraction m (p.partSize i + 1)
  let v := fun i : Fin p.length => fun s => ‖iteratedDeriv (p.partSize i) f s‖
  have hj : j ∈ (Finset.univ : Finset (Fin p.length)) := Finset.mem_univ _
  have hpSum : ∑ i : Fin p.length, p.partSize i = q := by
    simpa using p.sum_sigma_eq_sum (fun _ => (1 : ℕ))
  have hpErase : (∑ i ∈ S, p.partSize i) + p.partSize j = q := by
    rw [Finset.sum_erase_add _ _ hj, hpSum]
  have hpSmall : ∀ i ∈ S, p.partSize i < m := by
    intro i hi
    have h := Finset.single_le_sum (f := p.partSize) (fun _ _ => Nat.zero_le _) hi
    have hjp := p.partSize_pos j
    omega
  have hex : (∑ i ∈ S, w i) + fraction m (p.partSize j) ≤ 1 := by
    by_cases h : m = 1
    · simp [w, fraction, h]
    have hd : 0 < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
    have hs : (∑ i ∈ S, p.partSize i) + (p.partSize j - 1) ≤ m - 1 := by
      have := p.partSize_pos j
      omega
    simp only [w, fraction, Nat.add_sub_cancel]
    rw [← Finset.sum_div, ← add_div, div_le_iff₀ hd, one_mul, ← Nat.cast_sum, ← Nat.cast_add]
    exact_mod_cast hs
  have hvc i : Continuous (v i) := (hf.iteratedDeriv (p.partSize i)).smooth.continuous.norm
  have hpoint s : ∏ i : Fin p.length, v i s ≤ ((D * R) ^ S.card * X ^ (∑ i ∈ S, w i)) * v j s := by
    rw [← Finset.prod_erase_mul _ _ hj]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    calc
      _ ≤ ∏ i ∈ S, (D * R) * X ^ w i := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        (fun i hi => hsup _ (hpSmall i hi) s)
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Real.rpow_sum_of_pos (zero_lt_one.trans_le hX)]
  have hL2 := circleL2_le_of_bound (v := iteratedDeriv (p.partSize j) f) hL
    (continuous_finsetProd _ fun i _ => hvc i) (hf.iteratedDeriv (p.partSize j)).smooth.continuous
    (show 0 ≤ (D * R) ^ S.card * X ^ (∑ i ∈ S, w i) by positivity)
    (fun s => by
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _)]
      exact hpoint s)
  have hcard : S.card ≤ m := (Finset.card_le_card (Finset.subset_univ S)).trans (by
    simpa using p.length_le.trans hq)
  calc
    _ ≤ ((D * R) ^ S.card * X ^ (∑ i ∈ S, w i)) *
        (D * circleNorm L 1 f * X ^ fraction m (p.partSize j)) :=
      hL2.trans (mul_le_mul_of_nonneg_left (h2 _ (p.partSize_pos j) ((p.partSize_le j).trans hq))
        (by positivity))
    _ = (D * R)^S.card * D * circleNorm L 1 f *
        X ^ ((∑ i ∈ S, w i) + fraction m (p.partSize j)) := by
      rw [Real.rpow_add (zero_lt_one.trans_le hX)]
      ring
    _ ≤ (D * R)^m * D * circleNorm L 1 f * X := by
      have hN := circleNorm_nonneg L 1 f
      have hD0 := zero_le_one.trans hD
      have hDR := one_le_mul_of_one_le_of_one_le hD hR
      have hpow := pow_le_pow_right₀ hDR hcard
      have hxpow := (Real.rpow_le_rpow_of_exponent_le hX hex).trans_eq (Real.rpow_one X)
      exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hD0) hN)
        hxpow (by positivity) (by positivity)
    _ = _ := by rw [mul_assoc ((D * R)^m * D), hhigh]

omit [CompleteSpace F] in
/-- Tame Sobolev estimate for composition on a bounded low-grade ball. -/
theorem circleNorm_comp [CompleteSpace F] {L : ℝ} (hL : 0 < L) {m : ℕ} (hm : 1 ≤ m) (R : ℝ) :
    ∃ C : ℝ, ∀ {U K : Set E} {Θ : E → F} {A : ℝ} {f : ℝ → E}, IsOpen U → K ⊆ U →
      ContDiffOn ℝ ∞ Θ U → (∀ j ≤ m, ∀ y ∈ K, ‖iteratedFDeriv ℝ j Θ y‖ ≤ A) →
      IsSmoothPeriodic L f → (∀ s, f s ∈ K) → circleNorm L 1 f ≤ R →
      circleNorm L m (fun s => Θ (f s)) ≤ C * A * (1 + circleNorm L m f) := by
  obtain ⟨C₀, hC₀⟩ := norm_le_circleNorm hL
  obtain ⟨D₀, hD₀, hI⟩ := exists_grade_bound hL hm
  let D := max 1 C₀ * D₀
  let R₀ := max 1 R
  let P := ∑ q ∈ Finset.range (m + 1), (Fintype.card (OrderedFinpartition q) : ℝ)
  let C := max (√L) (P * (D * R₀)^m * D)
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le (le_max_left _ _) hD₀
  have hR : 1 ≤ R₀ := le_max_left _ _
  have hC : 0 ≤ C := (Real.sqrt_nonneg _).trans (le_max_left _ _)
  refine ⟨√(m + 1 : ℝ) * C, ?_⟩
  intro U K Θ A f hU hKU hΘ hbd hf hfK hfR
  have hfU s := hKU (hfK s)
  have hcomp := hf.comp hΘ hfU
  have hA : 0 ≤ A := (norm_nonneg _).trans (hbd 0 (Nat.zero_le m) (f 0) (hfK 0))
  have hN1 := circleNorm_nonneg L 1 f
  have hNm := circleNorm_nonneg L m f
  let X := if circleNorm L 1 f = 0 then 1 else circleNorm L m f / circleNorm L 1 f
  have hhigh : circleNorm L 1 f * X = circleNorm L m f := by
    dsimp [X]
    split_ifs with h
    · have hzero := (circleNorm_eq_zero_iff hL hf 1).mp h
      simp [hzero]
    · field_simp
  have hX : 1 ≤ X := by
    dsimp [X]
    split_ifs with h
    · rfl
    · rw [le_div_iff₀ (lt_of_le_of_ne (circleNorm_nonneg _ _ _) (Ne.symm h)), one_mul]
      exact circleNorm_mono hL.le hm
  have hsup i (hi : i < m) s : ‖iteratedDeriv i f s‖ ≤ D * R₀ * X ^ fraction m (i + 1) := by
    have hs := hC₀ (hf.iteratedDeriv i) s
    have hi' := hI hf (show 1 ≤ i + 1 by omega) (show i + 1 ≤ m by omega) hX hhigh.ge
    calc
      _ ≤ max 1 C₀ * circleNorm L (i + 1) f := hs.trans (mul_le_mul (le_max_right _ _)
        (circleNorm_one_iteratedDeriv_le hL.le i)
        (circleNorm_nonneg _ _ _) (zero_le_one.trans (le_max_left _ _)))
      _ ≤ max 1 C₀ * (D₀ * circleNorm L 1 f * X ^ fraction m (i + 1)) :=
        mul_le_mul_of_nonneg_left hi' (zero_le_one.trans (le_max_left _ _))
      _ = D * circleNorm L 1 f * X ^ fraction m (i + 1) := by dsimp [D]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hfR.trans (le_max_right _ _)) (zero_le_one.trans hD)) (by positivity)
  have h2 i (hi : 1 ≤ i) (him : i ≤ m) : circleL2 L (iteratedDeriv i f) ≤
      D * circleNorm L 1 f * X ^ fraction m i := by
    refine (circleL2_iteratedDeriv_le hL.le le_rfl).trans ((hI hf hi him hX hhigh.ge).trans ?_)
    dsimp [D]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (zero_le_one.trans hD₀) (le_max_left _ _)) hN1) (by positivity)
  have hbound q (hq : q ≤ m) : circleL2 L (iteratedDeriv q (Θ ∘ f)) ≤
      C * A * (1 + circleNorm L m f) := by
    have hc := (hcomp.iteratedDeriv q).smooth.continuous
    by_cases hq0 : q = 0
    · subst q
      have hz := circleL2_le_of_bound (f := Θ ∘ f) (v := fun _ => (1 : ℝ)) hL.le
        hcomp.smooth.continuous continuous_const hA (fun x => by
          simpa only [Function.comp_apply, norm_one, mul_one, norm_iteratedFDeriv_zero] using
            hbd 0 (Nat.zero_le _) (f x) (hfK x))
      rw [iteratedDeriv_zero]
      have hz' : circleL2 L (Θ ∘ f) ≤ A * √L := by
        simpa [circleL2, intervalIntegral.integral_const] using hz
      refine hz'.trans ?_
      rw [mul_comm A]
      exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hA).trans
        (le_mul_of_one_le_right (mul_nonneg hC hA) (by linarith [circleNorm_nonneg L m f]))
    let v := fun p : OrderedFinpartition q => fun s =>
      A * ∏ i : Fin p.length, ‖iteratedDeriv (p.partSize i) f s‖
    have hv p : Continuous (v p) :=
      (continuous_finsetProd _ fun i _ => (hf.iteratedDeriv (p.partSize i)).smooth.continuous.norm).const_mul _
    have hp s : ‖iteratedDeriv q (Θ ∘ f) s‖ ≤ ∑ p : OrderedFinpartition q, v p s := by
      rw [iteratedDeriv_vcomp_eq_sum_orderedFinpartition ((hΘ (f s) (hfU s)).contDiffAt
        (hU.mem_nhds (hfU s))) hf.smooth.contDiffAt (show q ≤ (∞ : ℕ∞ω) by simp)]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      exact ((iteratedFDeriv ℝ p.length Θ (f s)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hbd _ (p.length_le.trans hq) (f s) (hfK s)) (by positivity))
    calc
      _ ≤ ∑ p : OrderedFinpartition q, circleL2 L (v p) :=
        circleL2_le_sum_of_bound hL.le hc _ hv hp
      _ ≤ ∑ _p : OrderedFinpartition q, A * ((D * R₀)^m * D * circleNorm L m f) := by
        apply Finset.sum_le_sum
        intro p _
        dsimp only [v]
        rw [circleL2_scale, abs_of_nonneg hA]
        exact mul_le_mul_of_nonneg_left (partition_bound hm hq (Nat.pos_of_ne_zero hq0) p hL.le hf
          hX hD hR hhigh hsup h2) hA
      _ = (Fintype.card (OrderedFinpartition q) : ℝ) *
          (A * ((D * R₀)^m * D * circleNorm L m f)) := by simp
      _ ≤ C * A * (1 + circleNorm L m f) := by
        have hcard : (Fintype.card (OrderedFinpartition q) : ℝ) ≤ P :=
          Finset.single_le_sum (fun j _ => Nat.cast_nonneg (Fintype.card (OrderedFinpartition j)))
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hq))
        calc
          _ ≤ (P * (D * R₀)^m * D) * A * circleNorm L m f := by
            calc
              _ ≤ P * (A * ((D * R₀)^m * D * circleNorm L m f)) := by gcongr
              _ = _ := by ring
          _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) hA)
            (le_add_of_nonneg_left zero_le_one) hNm (mul_nonneg hC hA)
  have hz := circleNorm_le_of_L2_bound (f := Θ ∘ f) hL.le
    (show 0 ≤ C * A * (1 + circleNorm L m f) by positivity) hbound
  exact hz.trans_eq (by ring)

end GPFilament
