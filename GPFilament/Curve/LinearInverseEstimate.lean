/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.LinearInverseMatrixBounds
public import GPFilament.Curve.LinearInverseData

/-! # Tame spatial estimates for the transformed data -/

@[expose] public noncomputable section

open Set
open scoped ContDiff

namespace GPFilament.LinearInverse

open CurveMap TimeScaled

local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)
local notation "Mat" => OpMatrix ℂ³

variable {L T : ℝ} [Fact (0 < L)]

def dataNorm (hT : 0 < T) (p : ℕ) (d : graphSpace L T × initialSpace L) : ℝ :=
  pathSeminorm Fact.out hT p d.1.1 + circleNorm L p d.2.1

theorem dataNorm_nonneg (hT : 0 < T) (p : ℕ) (d : graphSpace L T × initialSpace L) :
    0 ≤ dataNorm hT p d := add_nonneg (apply_nonneg _ _) (circleNorm_nonneg _ _ _)

theorem dataNorm_mono (hT : 0 < T) {p q : ℕ} (h : p ≤ q) (d : graphSpace L T × initialSpace L) :
    dataNorm hT p d ≤ dataNorm hT q d :=
  add_le_add ((isGraded_path Fact.out hT).mono h d.1.1) (circleNorm_mono (Fact.out : 0 < L).le h)

theorem dataNorm_grade (hT : 0 < T) {M : ℕ → Seminorm ℝ (graphSpace L T × initialSpace L)}
    (hM : IsDataSeminorm Fact.out hT M) (n : ℕ) (d : graphSpace L T × initialSpace L) :
    dataNorm hT (40+20*n) d = M n d := (hM n d).symm

/-- The order-zero change of variables preserves spatial tame data bounds. -/
theorem transformed_data_bounds (hT : 0 < T) (r : ℝ) (C : ℕ → ℝ) (hC : ∀ m, 0 ≤ C m) :
    ∃ B : ℕ → ℝ, (∀ p, 0 ≤ B p) ∧
      ∀ {z : graphSpace L T} {S : ℝ → Mat}, MatrixPathBound hT z C S →
        graphSeminorm Fact.out hT 0 z ≤ r → ∀ d : graphSpace L T × initialSpace L,
        let D (p : ℕ) := B p * (dataNorm hT p d +
          (1+pathSeminorm Fact.out hT (evenCeil p+10) z.1) * dataNorm hT 0 d)
        let H (t : ℝ) := (S t).apply (graphCoeff d.1 t)
        let V₀ := (S 0).apply (stateFourier L d.2.1)
        IsSmoothSeq T H ∧ IsRapid V₀ ∧
          ∀ p : ℕ, seqNorm p V₀ ≤ D p ∧ ∀ t ∈ Icc 0 T, seqNorm p (H t) ≤ D p := by
  have hL : 0 < L := Fact.out
  obtain ⟨Cdata,hCdata,hdata⟩ := graphCoeff_tame (L := L) hT
  let Ddata (p : ℕ) := Cdata 0 p + (2:ℝ)^p * (Real.sqrt L)⁻¹ * (1+L^p)
  have hD (p : ℕ) : 0 ≤ Ddata p := add_nonneg (hCdata 0 p) (by positivity)
  let B (p : ℕ) := (2:ℝ)^p * (C 0 * (1+|r|) * Ddata p + C (evenCeil p) * Ddata 0)
  have hB (p : ℕ) : 0 ≤ B p := mul_nonneg (by positivity)
    (add_nonneg (mul_nonneg (mul_nonneg (hC 0) (by positivity)) (hD p))
      (mul_nonneg (hC _) (hD 0)))
  refine ⟨B,hB,?_⟩
  intro z S hS hz d
  let D (p : ℕ) := B p * (dataNorm hT p d +
    (1+pathSeminorm Fact.out hT (evenCeil p+10) z.1) * dataNorm hT 0 d)
  let H (t : ℝ) := (S t).apply (graphCoeff d.1 t)
  let V₀ := (S 0).apply (stateFourier L d.2.1)
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have hSr (t : ℝ) (ht : t ∈ Icc 0 T) : IsRapid (fun j ↦ S t j) := by
    simpa only [iteratedDerivWithin_zero] using ((hS.1.2 0 0).choose_spec t ht).1
  have hD' (v : ℤ → ℂ³) (hv : IsRapid v)
      (hb : ∀ p : ℕ, seqNorm p v ≤ Ddata p * dataNorm hT p d)
      (p : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) : seqNorm p ((S t).apply v) ≤ D p := by
    have H := (action_bound (p:ℝ) (Nat.cast_nonneg _) (S t) v (hSr t ht) hv).2
    have hS₀ := matrixMass_low hC hS hz (p := 0) (by decide) ht
    have hS₀' : (S t).mass 0 ≤ C 0 * (1+|r|) :=
      (show (S t).mass 0 ≤ C 0 * (1+r) by simpa [evenCeil] using hS₀).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (le_abs_self r)) (hC 0))
    have hSp := matrixMass_int hS (j := 0) (p := p) ht
    simp only [iteratedDerivWithin_zero,mul_zero,zero_add] at hSp
    let Z := 1+pathSeminorm Fact.out hT (evenCeil p+10) z.1
    have hZ : 0 ≤ Z := by dsimp [Z]; positivity
    have hsum : 0 ≤ dataNorm hT p d + Z * dataNorm hT 0 d :=
      add_nonneg (dataNorm_nonneg _ _ _) (mul_nonneg hZ (dataNorm_nonneg _ _ _))
    rw [Real.rpow_natCast] at H
    calc
      _ ≤ (2:ℝ)^p * ((S t).mass 0 * seqNorm p v + (S t).mass p * seqNorm 0 v) := H
      _ ≤ (2:ℝ)^p * ((C 0 * (1+|r|)) * (Ddata p * dataNorm hT p d) +
          (C (evenCeil p) * Z) * (Ddata 0 * dataNorm hT 0 d)) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul hS₀' (hb p) (seqNorm_nonneg _ _) (mul_nonneg (hC 0) (by positivity)))
          (mul_le_mul hSp (by simpa only [Nat.cast_zero] using hb 0) (seqNorm_nonneg _ _) (mul_nonneg (hC _) hZ))) (by positivity)
      _ ≤ D p := by
        dsimp only [D,B]
        rw [mul_assoc ((2:ℝ)^p)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith only [
          mul_nonneg (show 0 ≤ C 0 * (1+|r|) * Ddata p from mul_nonneg (mul_nonneg (hC 0) (by positivity)) (hD p)) (mul_nonneg hZ (dataNorm_nonneg hT 0 d)),
          mul_nonneg (show 0 ≤ C (evenCeil p) * Ddata 0 from mul_nonneg (hC _) (hD 0)) (dataNorm_nonneg hT p d)]
  have h₀ : IsRapid (stateFourier L d.2.1) := stateFourier_rapid d.2.2.1
  refine ⟨smooth_action hT hS.1 (hdata d.1).1,
    (action_bound 0 le_rfl _ _ (hSr 0 h0) h₀).1,fun p ↦ ⟨?_,fun t ht ↦ ?_⟩⟩
  · refine hD' _ h₀ (fun q ↦ (initialCoeff_bound d.2 q).trans ?_) p 0 h0
    exact mul_le_mul
      (le_add_of_nonneg_left (hCdata 0 q))
      (le_add_of_nonneg_left (apply_nonneg _ _)) (circleNorm_nonneg _ _ _) (hD q)
  · refine hD' _ (graphCoeff_rapid d.1 t) (fun q ↦ ?_) p t ht
    have H := (hdata d.1).2 0 q t ht
    simp only [mul_zero,zero_add] at H
    exact H.trans (mul_le_mul (le_add_of_nonneg_right (by positivity : 0 ≤ (2:ℝ)^q * (Real.sqrt L)⁻¹ * (1+L^q)))
      (le_add_of_nonneg_right (circleNorm_nonneg _ _ _)) (apply_nonneg _ _) (hD q))

/-- The untransformed forcing meets the mixed-weight bounds after normalization
by any positive upper bound for the low data norm. -/
theorem forcing_scaled (hT : 0 < T) {c : ℕ} (hc : Even c) (hc₀ : 0 < c) :
    ∃ K ≥ 1, ∀ {d : graphSpace L T × initialSpace L} {a μ : ℝ},
      0 < a → 1 ≤ μ → dataNorm hT 60 d ≤ a → dataNorm hT (12+c) d ≤ a * μ^c →
      ∀ (j : ℕ) (q : ℝ), 0 ≤ q → 2*j+q ≤ c → ∀ t ∈ Icc 0 T,
        seqNorm q (seqJet T (graphCoeff d.1) j t) ≤ K * a * μ^(2*j+q) := by
  have hL : 0 < L := Fact.out
  obtain ⟨B,hB,hb⟩ := graphCoeff_tame (L := L) hT
  obtain ⟨D,hD,hd⟩ := low_grade_scaled (L := L) (E := StateValue) hT hc hc₀ 1
  let E := 1+∑ j ∈ Finset.range (c+1), ∑ p ∈ Finset.range (c+1), B j p
  have hE : 1 ≤ E := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun p _ ↦ hB j p)
  let K := E*D
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le hE hD
  refine ⟨K,hK,?_⟩
  intro d a μ ha hμ hlow hhigh j q hq hweight t ht
  let v : pathSpace L T StateValue := a⁻¹ • d.1.1
  have hs (p : ℕ) : pathSeminorm Fact.out hT p d.1.1 = a * pathSeminorm Fact.out hT p v := by
    dsimp only [v]
    rw [map_smul_eq_mul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le),← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul]
  have hvlow : pathSeminorm Fact.out hT 12 v ≤ 1 := by
    apply (le_of_mul_le_mul_left ?_ ha)
    rw [← hs 12,mul_one]
    have h : pathSeminorm hL hT 12 d.1.1 ≤ dataNorm hT 12 d :=
      le_add_of_nonneg_right (circleNorm_nonneg L 12 d.2.1)
    exact h.trans ((dataNorm_mono hT (by decide : 12 ≤ 60) d).trans hlow)
  have hvhi : pathSeminorm Fact.out hT (12+c) v ≤ μ^c :=
    le_of_mul_le_mul_left (by
      rw [← hs (12+c)]
      have h : pathSeminorm hL hT (12+c) d.1.1 ≤ dataNorm hT (12+c) d :=
        le_add_of_nonneg_right (circleNorm_nonneg L (12+c) d.2.1)
      exact h.trans hhigh) ha
  have hj : 2*j ≤ c := by exact_mod_cast (show 2*(j:ℝ) ≤ c by linarith)
  have hr : IsRapid (seqJet T (graphCoeff d.1) j t) := (((hb d.1).1.2 j 0).choose_spec t ht).1
  refine interpolate_weight (F := fun q ↦ seqNorm q (seqJet T (graphCoeff d.1) j t))
    (N := c-2*j) (b := 2*j) (a := K*a)
    (mul_pos (zero_lt_one.trans_le hK) ha) hμ (fun q ↦ seqNorm_nonneg _ _)
    (fun p q θ hθ ↦ seqNorm_interpolate hr (a := p) (b := q) hθ) ?_ hq ?_
  · intro p hp
    have hpc : 2*j+p ≤ c := by omega
    have hBE : B j p ≤ E := by
      have Hp := Finset.single_le_sum (f := B j) (fun p _ ↦ hB j p) (Finset.mem_range.mpr (by omega : p < c+1))
      have Hj := Finset.single_le_sum (f := fun j ↦ ∑ p ∈ Finset.range (c+1), B j p)
        (fun j _ ↦ Finset.sum_nonneg fun p _ ↦ hB j p)
        (Finset.mem_range.mpr (by omega : j < c+1))
      exact Hp.trans (Hj.trans (by dsimp only [E]; linarith))
    rw [show 2*(j:ℝ)+(p:ℝ) = ((2*j+p:ℕ):ℝ) by push_cast; ring,Real.rpow_natCast]
    calc
      _ ≤ B j p * pathSeminorm Fact.out hT (2*j+p) d.1.1 := (hb d.1).2 j p t ht
      _ ≤ K*a*μ^(2*j+p) := by
        rw [hs (2*j+p)]
        exact (mul_le_mul hBE (mul_le_mul_of_nonneg_left (hd v hμ hvlow hvhi _ hpc) ha.le)
          (by positivity) (by positivity)).trans_eq (by dsimp only [K]; ring)
  · rw [Nat.cast_sub hj,Nat.cast_mul,Nat.cast_ofNat]
    linarith

end GPFilament.LinearInverse

end
