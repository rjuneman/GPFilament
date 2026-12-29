/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.LinearInverseChart
public import GPFilament.Curve.LinearInverseInterpolation

/-! # Tame bounds for the matrix paths -/

@[expose] public noncomputable section

open Set
open scoped ContDiff

namespace GPFilament.LinearInverse

open TimeScaled

local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)
local notation "Mat" => OpMatrix ℂ³

variable {L T : ℝ} [Fact (0 < L)] {hT : 0 < T}

theorem matrixMass_int {C : ℕ → ℝ} {z : graphSpace L T} {Q : ℝ → Mat}
    (hQ : MatrixPathBound hT z C Q) {j p : ℕ} {t : ℝ} (ht : t ∈ Icc 0 T) :
    (iteratedDerivWithin j Q (Icc 0 T) t).mass p ≤ C (evenCeil (2*j+p)) *
      (1+pathSeminorm Fact.out hT (evenCeil (2*j+p)+10) z.1) :=
  hQ.2 _ (evenCeil_even _) j p (le_evenCeil _) t ht

theorem matrixMass_low {C : ℕ → ℝ} (hC : ∀ m, 0 ≤ C m) {z : graphSpace L T} {Q : ℝ → Mat}
    (hQ : MatrixPathBound hT z C Q) {r : ℝ} (hz : graphSeminorm Fact.out hT 0 z ≤ r)
    {p : ℕ} (hp : evenCeil p+10 ≤ 40) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (Q t).mass p ≤ C (evenCeil p) * (1+r) := by
  have H := matrixMass_int hQ (j := 0) (p := p) ht
  simp only [iteratedDerivWithin_zero, mul_zero,zero_add] at H
  exact H.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (((isGraded_path Fact.out hT).mono hp z.1).trans hz)) (hC _))

theorem matrixMass_scaled (hT : 0 < T) {c : ℕ} (hc : Even c) (hc₀ : 0 < c)
    (r : ℝ) (C : ℕ → ℝ) (hC : ∀ m, 0 ≤ C m) :
    ∃ K ≥ 1, ∀ {z : graphSpace L T} {Q : ℝ → Mat}, MatrixPathBound hT z C Q →
      graphSeminorm Fact.out hT 0 z ≤ r → ∀ {μ : ℝ}, 1 ≤ μ →
      pathSeminorm Fact.out hT (12+c) z.1 ≤ μ^c →
      ∀ (j : ℕ) (q : ℝ), 0 ≤ q → 2*j+q ≤ c → ∀ t ∈ Icc 0 T,
        (iteratedDerivWithin j Q (Icc 0 T) t).mass q ≤ K * μ^(2*j+q) := by
  obtain ⟨D,hD,H⟩ := even_grade_scaled (L := L) (E := StateValue) hT (a := 12) (by decide) hc hc₀ r
  let C₀ := 1 + ∑ p ∈ Finset.range (c+1), C p
  let K := C₀ * (1+D+|r|)
  have hC₀ : 1 ≤ C₀ := le_add_of_nonneg_right (Finset.sum_nonneg fun p _ ↦ hC p)
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le hC₀ (by linarith [abs_nonneg r])
  refine ⟨K,hK,?_⟩
  intro z Q hQ hz μ hμ hhigh j q hq hweight t ht
  have hl : pathSeminorm Fact.out hT 12 z.1 ≤ r :=
    ((isGraded_path Fact.out hT).mono (by decide : 12 ≤ 40) z.1).trans hz
  have hj : 2*j ≤ c := by exact_mod_cast (show 2*(j:ℝ) ≤ c by linarith)
  refine interpolate_weight (N := c-2*j) (b := 2*j) (zero_lt_one.trans_le hK) hμ
    (fun p ↦ mass_nonneg p _)
    (fun a b θ hθ ↦ mass_interpolate ((hQ.1.2 j 0).choose_spec t ht).1 hθ) ?_ hq ?_
  · intro p hp
    let m := evenCeil (2*j+p)
    have hm : m ≤ c := evenCeil_le hc (by omega)
    have hCsum : C m ≤ C₀ := (Finset.single_le_sum (fun p _ ↦ hC p)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))).trans (by dsimp only [C₀]; linarith)
    have hμ₀ : 0 ≤ μ := zero_le_one.trans hμ
    have HZ : pathSeminorm Fact.out hT (m+10) z.1 ≤ (D+|r|)*μ^(2*j+p) := by
      by_cases hg : m ≤ 2
      · have hb := (((isGraded_path Fact.out hT).mono (by omega : m+10 ≤ 12) z.1).trans hl).trans (le_abs_self r)
        exact hb.trans ((by linarith : |r| ≤ D+|r|).trans
          (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hμ)))
      · have hb := H z.1 hμ hl hhigh (m-2) (by omega)
        rw [show 12+(m-2) = m+10 by omega] at hb
        have hmp := evenCeil_le_add_one (2*j+p)
        exact hb.trans (mul_le_mul (le_add_of_nonneg_right (abs_nonneg r))
          (pow_le_pow_right₀ hμ (by dsimp only [m]; omega)) (by positivity) (by positivity))
    have HB : 1+pathSeminorm Fact.out hT (m+10) z.1 ≤ (1+D+|r|)*μ^(2*j+p) := by
      rw [add_assoc,add_mul,one_mul]
      exact add_le_add (one_le_pow₀ hμ) HZ
    rw [show 2*(j:ℝ)+(p:ℝ) = ((2*j+p:ℕ):ℝ) by push_cast; ring,Real.rpow_natCast]
    exact (matrixMass_int hQ ht).trans ((mul_le_mul hCsum HB (by positivity) (by positivity)).trans_eq
      (by dsimp only [K]; ring))
  · rw [Nat.cast_sub hj,Nat.cast_mul,Nat.cast_ofNat]
    linarith

end GPFilament.LinearInverse

end
