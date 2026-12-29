/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.LinearInverseEstimate
public import GPFilament.Curve.LinearInverseSystem

/-! # Tame bounds for all mixed derivatives of a chart solution -/

@[expose] public noncomputable section

open Set
open scoped ContDiff

namespace GPFilament.LinearInverse

open TimeScaled

local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)
local notation "Mat" => OpMatrix ℂ³

variable {L T : ℝ} [Fact (0 < L)]

/-- The order just above two used for a fixed output grade. -/
def gradeOrder (n : ℕ) : ℝ := 2+2/(40+20*(n:ℝ))

theorem gradeOrder_gt (n : ℕ) : 2 < gradeOrder n := by
  dsimp [gradeOrder]
  have h : 0 < (2:ℝ)/(40+20*(n:ℝ)) := by positivity
  linarith

theorem gradeOrder_reserve {n j p : ℕ} (h : 2*j+p ≤ 40+20*n) :
    gradeOrder n * j + p ≤ ((40+20*n+2 : ℕ) : ℝ) := by
  have H : 2*(j:ℝ)+p ≤ 40+20*(n:ℝ) := by exact_mod_cast h
  have hden : 0 < (40+20*(n:ℝ)) := by positivity
  have hj : (2*(j:ℝ))/(40+20*(n:ℝ)) ≤ 1 := (div_le_iff₀ hden).mpr
    (by linarith [Nat.cast_nonneg (α := ℝ) p])
  dsimp only [gradeOrder]
  push_cast
  rw [add_mul,div_mul_eq_mul_div]
  linarith

/-- Apply the scaled time estimate at one grade. The two spatial endpoint
bounds come from C9. -/
theorem time_bounds_at_grade (hT : 0 < T) (n : ℕ) (r E : ℝ) (C CP : ℕ → ℝ)
    (hC : ∀ m, 0 ≤ C m) (hCP : ∀ m, 0 ≤ CP m) :
    let m : ℕ := 40+20*n
    let c : ℕ := m+2
    let α := gradeOrder n
    ∃ B ≥ 0, ∀ {a μ δ : ℝ} {z : graphSpace L T} {d : graphSpace L T × initialSpace L}
      {S S' A M Q P : ℝ → Mat} {V : ℝ → ℤ → ℂ³},
      0 < a → 1 ≤ μ → |δ| ≤ 1 → graphSeminorm Fact.out hT 0 z ≤ r →
      pathSeminorm Fact.out hT (12+c) z.1 ≤ μ^c →
      dataNorm hT 60 d ≤ a → dataNorm hT (12+c) d ≤ a * μ^c →
      MatrixPathBound hT z C S → MatrixPathBound hT z C S' → MatrixPathBound hT z C A →
      MatrixPathBound hT z C M → MatrixPathBound hT z C Q → MatrixPathBound hT z CP P →
      (∀ s : ℝ, ∃ R, ∀ t ∈ Icc 0 T, IsRapid (V t) ∧ seqNorm s (V t) ≤ R) →
      (∀ t ∈ Icc 0 T, ∀ k, HasDerivWithinAt (V · k)
        (∑ i, (chartBlocks P A M Q i t).apply (fun j ↦ chartOrders α δ i j • V t j) k +
          (S t).apply (graphCoeff d.1 t) k) (Icc 0 T) t) →
      (∀ t ∈ Icc 0 T, seqNorm 0 (V t) ≤ E*a ∧ seqNorm c (V t) ≤ E*a*μ^c) →
      ∀ j p : ℕ, 2*j+p ≤ m → ∀ t ∈ Icc 0 T,
        seqNorm p (seqJet T (fun t ↦ (S' t).apply (V t)) j t) ≤ B*a*μ^c := by
  let m := 40+20*n
  let c := m+2
  let α := gradeOrder n
  have hc : Even c := ⟨21+10*n,by dsimp [c,m]; omega⟩
  have hc₀ : 0 < c := by dsimp [c,m]; omega
  have hα := gradeOrder_gt n
  obtain ⟨K,hK,hmat⟩ := matrixMass_scaled (L := L) hT hc hc₀ r C hC
  obtain ⟨KP,hKP,hpmat⟩ := matrixMass_scaled (L := L) hT hc hc₀ r CP hCP
  obtain ⟨D,hD,hdata⟩ := forcing_scaled (L := L) hT hc hc₀
  obtain ⟨B₀,hB₀,hforce⟩ := apply_scaled (F := ℂ³) K c 2 le_rfl
  obtain ⟨B₁,hB₁,hback⟩ := apply_scaled (F := ℂ³) K c α hα.le
  let KO := K+KP+max 1 (α⁻¹)
  obtain ⟨B₂,hB₂,hsol⟩ := time_scaled (F := ℂ³) 4 KO c α hα.le
  obtain ⟨_,_,hdS⟩ := graphCoeff_tame (L := L) hT
  let A := 1+|E|+B₀*D
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨B₁*(B₂*A),by positivity,?_⟩
  intro a μ δ z d S S' M₁ M₂ Q P V ha hμ hδ hz hhigh hlow hdhi hS hS' hM₁ hM₂ hQ hP hV hEq hSp
  let H := fun t ↦ (S t).apply (graphCoeff d.1 t)
  have hmatS := hmat hS hz hμ hhigh
  have hmatS' := hmat hS' hz hμ hhigh
  have hKn : K ≤ KO := by dsimp [KO]; linarith [le_max_left (1:ℝ) (α⁻¹)]
  have hKPn : KP ≤ KO := by dsimp [KO]; linarith [le_max_left (1:ℝ) (α⁻¹)]
  have hmatB (i : Fin 4) : IsSmoothMatrix T (chartBlocks P M₁ M₂ Q i) := by
    fin_cases i
    · exact hP.1
    · exact hM₁.1
    · exact hM₂.1
    · exact hQ.1
  have hmatB' (i : Fin 4) (j : ℕ) (q : ℝ) (hq : 0 ≤ q) (hjq : 2*j+q ≤ c)
      (t : ℝ) (ht : t ∈ Icc 0 T) :
      (iteratedDerivWithin j (chartBlocks P M₁ M₂ Q i) (Icc 0 T) t).mass q ≤ KO*μ^(2*j+q) := by
    fin_cases i
    · exact (hpmat hP hz hμ hhigh j q hq hjq t ht).trans (mul_le_mul_of_nonneg_right hKPn (by positivity))
    · exact (hmat hM₁ hz hμ hhigh j q hq hjq t ht).trans (mul_le_mul_of_nonneg_right hKn (by positivity))
    · exact (hmat hM₂ hz hμ hhigh j q hq hjq t ht).trans (mul_le_mul_of_nonneg_right hKn (by positivity))
    · exact (hmat hQ hz hμ hhigh j q hq hjq t ht).trans (mul_le_mul_of_nonneg_right hKn (by positivity))
  have hord (i : Fin 4) (k : ℤ) : ‖chartOrders α δ i k‖ ≤ KO * freqWeight k^α := by
    have h := chartOrders_le_max hα hδ i k
    exact h.trans (mul_le_mul_of_nonneg_right (by dsimp [KO]; linarith) (Real.rpow_nonneg (freqWeight_pos k).le _))
  have hH := hforce (A := D*a) hT (mul_nonneg (zero_le_one.trans hD) ha.le) hμ hS.1 (hdS d.1).1
    hmatS (fun j q hq hjq t ht ↦ hdata ha hμ hlow hdhi j q hq hjq t ht)
  have hy (q : ℝ) (hq : 0 ≤ q) (hqc : q ≤ c) (t : ℝ) (ht : t ∈ Icc 0 T) :
      seqNorm q (V t) ≤ (A*a)*μ^q := by
    have hr := ((hV q).choose_spec t ht).1
    have hEa : E*a ≤ A*a :=
      mul_le_mul_of_nonneg_right (by dsimp [A]; nlinarith [le_abs_self E]) ha.le
    let θ := q/c
    have hcR : (0:ℝ) < c := by exact_mod_cast hc₀
    have hθ : θ ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hq hcR.le,(div_le_iff₀ hcR).mpr (by simpa using hqc)⟩
    have hcc : θ*(c:ℝ) = q := div_mul_cancel₀ _ hcR.ne'
    have hA' : 0 < A*a := mul_pos (by dsimp [A]; positivity) ha
    calc
      _ = seqNorm ((1-θ)*0+θ*(c:ℝ)) (V t) := by rw [mul_zero,zero_add,hcc]
      _ ≤ seqNorm 0 (V t)^(1-θ) * seqNorm c (V t)^θ := seqNorm_interpolate hr hθ
      _ ≤ (A*a)^(1-θ) * ((A*a)*μ^(c:ℝ))^θ :=
        mul_le_mul (Real.rpow_le_rpow (seqNorm_nonneg _ _) ((hSp t ht).1.trans hEa) (sub_nonneg.mpr hθ.2))
          (Real.rpow_le_rpow (seqNorm_nonneg _ _) ((hSp t ht).2.trans (by
            rw [Real.rpow_natCast]
            exact mul_le_mul_of_nonneg_right hEa (by positivity))) hθ.1)
          (Real.rpow_nonneg (seqNorm_nonneg _ _) _) (by positivity)
      _ = _ := by
        rw [Real.mul_rpow hA'.le (by positivity),← mul_assoc,← Real.rpow_add hA',
          show 1-θ+θ = 1 by ring,Real.rpow_one,← Real.rpow_mul (by positivity : 0 ≤ μ),
          mul_comm (c:ℝ),hcc]
  have hH' (j : ℕ) (q : ℝ) (hq : 0 ≤ q) (hjq : 2*j+q ≤ c) (t : ℝ) (ht : t ∈ Icc 0 T) :
      seqNorm q (seqJet T H j t) ≤ (A*a)*μ^(2*j+q) :=
    (hH.2 j q hq hjq t ht).trans (by
      rw [← mul_assoc B₀ D a]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp [A]; linarith [abs_nonneg E]) ha.le)
        (by positivity))
  have hsol' := hsol hT (mul_nonneg hA ha.le) hμ hmatB hord hH.1 hV hEq hmatB' hy hH'
  have hb' := hback (A := (B₂*A)*a) hT (by positivity) hμ hS'.1 hsol'.1 hmatS'
    (fun j q hq hjq t ht ↦ (hsol'.2 j q hq hjq t ht).trans_eq (by ring))
  intro j p hj t ht
  have hpc : α*j+p ≤ (c:ℝ) := gradeOrder_reserve (n := n) hj
  refine (hb'.2 j p (Nat.cast_nonneg _) hpc t ht).trans ?_
  rw [← Real.rpow_natCast μ c,show B₁*((B₂*A)*a) = (B₁*(B₂*A))*a by ring]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hμ hpc) (by positivity)

end GPFilament.LinearInverse

end
