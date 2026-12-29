/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.TimeScaled
public import GPFilament.Analysis.Smoothing

/-! # Mixed weights and the even-grade reserve -/

@[expose] public noncomputable section

open Set
open scoped ContDiff

namespace GPFilament.LinearInverse

open TimeScaled

theorem interpolate_weight {F : ℝ → ℝ} {a b μ : ℝ} {N : ℕ}
    (ha : 0 < a) (hμ : 1 ≤ μ) (hF₀ : ∀ q, 0 ≤ F q)
    (hF : ∀ p q θ : ℝ, θ ∈ Icc 0 1 →
      F ((1-θ)*p+θ*q) ≤ F p ^ (1-θ) * F q ^ θ)
    (hn : ∀ n : ℕ, n ≤ N → F n ≤ a * μ ^ (b+(n:ℝ)))
    {q : ℝ} (hq : 0 ≤ q) (hqN : q ≤ N) : F q ≤ a * μ^(b+q) := by
  let p := ⌊q⌋₊
  let θ := q-p
  have hpq : (p : ℝ) ≤ q := Nat.floor_le hq
  have hq' : q < (p:ℝ)+1 := Nat.lt_floor_add_one q
  by_cases h : q = p
  · rw [h]
    exact hn p (by exact_mod_cast hpq.trans hqN)
  have hpN : p+1 ≤ N := by
    have H : (p:ℝ) < N := (lt_of_le_of_ne hpq (Ne.symm h)).trans_le hqN
    exact Nat.succ_le_of_lt (by exact_mod_cast H)
  have hθ : θ ∈ Icc (0:ℝ) 1 := ⟨by dsimp only [θ]; linarith, by dsimp only [θ]; linarith⟩
  have hθ₁ : 0 ≤ 1-θ := sub_nonneg.mpr hθ.2
  have hp : F p ≤ a * μ^(b+(p:ℝ)) := hn p (by omega)
  have hp' : F (p+1) ≤ a * μ^(b+(p:ℝ)+1) := by
    simpa only [Nat.cast_add,Nat.cast_one,← add_assoc] using hn (p+1) hpN
  have hFp := hF₀ p
  have hFq := hF₀ ((p:ℝ)+1)
  calc
    F q = F ((1-θ)*(p:ℝ)+θ*((p:ℝ)+1)) := by congr 1; dsimp [θ]; ring
    _ ≤ F p^(1-θ) * F (p+1)^θ := hF p (p+1) θ hθ
    _ ≤ (a*μ^(b+p))^(1-θ) * (a*μ^(b+p+1))^θ :=
      mul_le_mul (Real.rpow_le_rpow hFp hp hθ₁) (Real.rpow_le_rpow hFq hp' hθ.1)
        (Real.rpow_nonneg hFq _) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow ha.le (by positivity),Real.mul_rpow ha.le (by positivity)]
      rw [show (a^(1-θ) * (μ^(b+p))^(1-θ)) * (a^θ * (μ^(b+p+1))^θ) =
          (a^(1-θ)*a^θ) * ((μ^(b+p))^(1-θ)*(μ^(b+p+1))^θ) by ring,
        ← Real.rpow_add ha,show 1-θ+θ = 1 by ring,Real.rpow_one,
        ← Real.rpow_mul (by positivity : 0 ≤ μ),← Real.rpow_mul (by positivity : 0 ≤ μ),
        ← Real.rpow_add (zero_lt_one.trans_le hμ)]
      congr 2
      dsimp [θ]
      ring

/-- Interpolation between a fixed low bound and a high grade controlled by
`μ^c`. Rounding a derivative weight up to an even grade costs at most one. -/
theorem even_grade_scaled {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L T : ℝ} [Fact (0 < L)] (hT : 0 < T)
    {a c : ℕ} (ha : Even a) (hc : Even c) (hc₀ : 0 < c) (A : ℝ) :
    ∃ K ≥ 1, ∀ (v : pathSpace L T E) {μ : ℝ}, 1 ≤ μ →
      pathSeminorm Fact.out hT a v ≤ A → pathSeminorm Fact.out hT (a+c) v ≤ μ^c →
      ∀ p : ℕ, p ≤ c → pathSeminorm Fact.out hT (a+p) v ≤ K * μ ^ (p+1) := by
  let hL : 0 < L := Fact.out
  have H (b : ℕ) : ∃ K ≥ 1, Even b → a ≤ b → b ≤ a+c →
      ∀ (v : pathSpace L T E) {μ : ℝ}, 1 ≤ μ →
        pathSeminorm hL hT a v ≤ A → pathSeminorm hL hT (a+c) v ≤ μ^c →
        pathSeminorm hL hT b v ≤ K * μ ^ (b-a) := by
    by_cases h : Even b ∧ a ≤ b ∧ b ≤ a+c
    · obtain ⟨C,hC⟩ := pathSeminorm_interpolate (E := E) hL hT ha h.1 (ha.add hc) h.2.1 h.2.2
      let K := (1+|C|) * (1+|A|)^c
      have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le (by linarith [abs_nonneg C])
        (one_le_pow₀ (by linarith [abs_nonneg A]))
      refine ⟨K,hK,fun _ _ _ v μ hμ hlow hhigh ↦ ?_⟩
      have hc' : a+c-a = c := by omega
      have H := hC v
      rw [hc'] at H
      apply le_of_pow_le_pow_left₀ hc₀.ne' (by positivity)
      have hr : 0 ≤ pathSeminorm hL hT a v ^ (a+c-b) *
          pathSeminorm hL hT (a+c) v ^ (b-a) := by positivity
      calc
        _ ≤ |C| * (pathSeminorm hL hT a v ^ (a+c-b) * pathSeminorm hL hT (a+c) v ^ (b-a)) :=
          H.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hr)
        _ ≤ |C| * ((1+|A|)^c * (μ^c)^(b-a)) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          apply mul_le_mul
          · exact (pow_le_pow_left₀ (apply_nonneg _ _) (hlow.trans
              (by linarith [le_abs_self A])) _).trans
              (pow_le_pow_right₀ (by linarith [abs_nonneg A]) (by omega))
          · exact pow_le_pow_left₀ (apply_nonneg _ _) hhigh _
          · positivity
          · positivity
        _ ≤ K^c * (μ^(b-a))^c := by
          rw [← mul_assoc,← pow_mul,← pow_mul,mul_comm c (b-a)]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact (mul_le_mul_of_nonneg_right (by linarith : |C| ≤ 1+|C|) (by positivity)).trans
            (le_self_pow₀ hK hc₀.ne')
        _ = _ := (mul_pow _ _ _).symm
    · exact ⟨1,le_rfl,fun hb hab hbc ↦ (h ⟨hb,hab,hbc⟩).elim⟩
  choose D hD hscaled using H
  let K := 1 + ∑ b ∈ Finset.range (a+c+1), D b
  have hK : 1 ≤ K := by
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun b _ ↦ zero_le_one.trans (hD b))
  refine ⟨K,hK,fun v μ hμ hlow hhigh p hp ↦ ?_⟩
  let b := if Even p then a+p else a+p+1
  have hb : Even b := by
    by_cases hp : Even p
    · simpa [b,hp] using ha.add hp
    · have hodd : Odd p := Nat.not_even_iff_odd.mp hp
      have hh : Even (p+1) := hodd.add_odd odd_one
      simpa [b,hp,add_assoc] using ha.add hh
  have hb₀ : a+p ≤ b := by dsimp [b]; split <;> omega
  have hb₁ : b ≤ a+c := by
    dsimp [b]
    split
    · omega
    · next hodd =>
        have hpne : p ≠ c := fun he ↦ hodd (he.symm ▸ hc)
        omega
  have hbp : b-a ≤ p+1 := by dsimp [b]; split <;> omega
  have hDK : D b ≤ K := (Finset.single_le_sum (fun k _ ↦ zero_le_one.trans (hD k))
    (Finset.mem_range.mpr (by omega : b < a+c+1))).trans (by dsimp [K]; linarith)
  exact ((isGraded_path hL hT).mono hb₀ v).trans
    ((hscaled b hb (by omega) hb₁ v hμ hlow hhigh).trans
      (mul_le_mul hDK (pow_le_pow_right₀ hμ hbp) (by positivity) (zero_le_one.trans hK)))

/-- The ceiling of an integer derivative weight in the even grading. -/
def evenCeil (n : ℕ) : ℕ := if Even n then n else n+1

theorem evenCeil_even (n : ℕ) : Even (evenCeil n) := by
  by_cases hn : Even n
  · simp [evenCeil,hn]
  · simpa [evenCeil,hn] using (Nat.not_even_iff_odd.mp hn).add_odd odd_one

theorem le_evenCeil (n : ℕ) : n ≤ evenCeil n := by unfold evenCeil; split <;> omega

theorem evenCeil_le_add_one (n : ℕ) : evenCeil n ≤ n+1 := by unfold evenCeil; split <;> omega

theorem evenCeil_le {n b : ℕ} (hb : Even b) (h : n ≤ b) : evenCeil n ≤ b := by
  unfold evenCeil
  split
  · exact h
  · next hn =>
      have H : n ≠ b := fun he ↦ hn (he.symm ▸ hb)
      omega

/-- Normalized data controlled between a bounded low grade and (c+12)
obey every mixed weight up to (c). -/
theorem low_grade_scaled {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L T : ℝ} [Fact (0 < L)] (hT : 0 < T)
    {c : ℕ} (hc : Even c) (hc₀ : 0 < c) (A : ℝ) :
    ∃ K ≥ 1, ∀ (v : pathSpace L T E) {μ : ℝ}, 1 ≤ μ →
      pathSeminorm Fact.out hT 12 v ≤ A → pathSeminorm Fact.out hT (12+c) v ≤ μ^c →
      ∀ p : ℕ, p ≤ c → pathSeminorm Fact.out hT p v ≤ K * μ ^ p := by
  obtain ⟨K,hK,H⟩ := even_grade_scaled (L := L) (E := E) hT (a := 12) (by decide) hc hc₀ A
  refine ⟨K+|A|,by linarith [abs_nonneg A],fun v μ hμ hlow hhigh p hp ↦ ?_⟩
  have hL : 0 < L := Fact.out
  by_cases h : p ≤ 12
  · have HA : pathSeminorm hL hT p v ≤ |A| :=
      (((isGraded_path hL hT).mono h v).trans hlow).trans (le_abs_self A)
    exact HA.trans ((le_add_of_nonneg_left (a := |A|) (zero_le_one.trans hK)).trans
      (le_mul_of_one_le_right (by positivity : 0 ≤ K+|A|) (one_le_pow₀ hμ)))
  · have HB := H v hμ hlow hhigh (p-12) (by omega)
    rw [show 12+(p-12) = p by omega] at HB
    exact HB.trans (mul_le_mul (by linarith [abs_nonneg A]) (pow_le_pow_right₀ hμ (by omega)) (by positivity) (by positivity))

end GPFilament.LinearInverse

end
