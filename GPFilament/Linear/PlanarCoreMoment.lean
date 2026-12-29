/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.PlanarWeighted

/-! # The translation measurement on a fixed radial interval -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace GPFilament.PlanarCoercivity

def weightedSquare (P : ℝ) (f : ℝ → ℝ) : ℝ := ∫ r in (0 : ℝ)..P, f r ^ 2 * r

theorem weightedSquare_nonneg {P : ℝ} (hP : 0 ≤ P) (f : ℝ → ℝ) : 0 ≤ weightedSquare P f :=
  intervalIntegral.integral_nonneg hP fun _ hr ↦ mul_nonneg (sq_nonneg _) hr.1

theorem weightedSquare_add {P : ℝ} (hP : 0 ≤ P) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 P)) (hg : ContinuousOn g (Icc 0 P)) :
    weightedSquare P (f + g) ≤ 2 * weightedSquare P f + 2 * weightedSquare P g := by
  have hI {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 P)) :
      IntervalIntegrable (fun r ↦ u r ^ 2 * r) volume 0 P :=
    ((hu.pow 2).mul continuousOn_id).intervalIntegrable_of_Icc hP
  unfold weightedSquare
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul (r := (2 : ℝ)),
    ← intervalIntegral.integral_add ((hI hf).const_mul _) ((hI hg).const_mul _)]
  refine intervalIntegral.integral_mono_on hP (hI (hf.add hg))
    (((hI hf).const_mul _).add ((hI hg).const_mul _)) fun r hr ↦ ?_
  simp only [Pi.add_apply]
  nlinarith [mul_nonneg hr.1 (sq_nonneg (f r - g r))]

theorem weightedSquare_const {P : ℝ} (c : ℝ) :
    weightedSquare P (fun _ ↦ c) = (P ^ 2 / 2) * c ^ 2 := by
  unfold weightedSquare
  rw [intervalIntegral.integral_const_mul,integral_id]
  ring

theorem weightedSquare_compare {P c : ℝ} (hP : 0 ≤ P) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 P)) (hg : ContinuousOn g (Icc 0 P))
    (h : ∀ r ∈ Icc 0 P, f r ^ 2 ≤ c * g r ^ 2) : weightedSquare P f ≤ c * weightedSquare P g := by
  unfold weightedSquare
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hP (((hf.pow 2).mul continuousOn_id).intervalIntegrable_of_Icc hP)
    ((((hg.pow 2).mul continuousOn_id).intervalIntegrable_of_Icc hP).const_mul _) fun r hr ↦ by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h r hr) hr.1

/-- The measured component and the derivative and difference estimates control both
normalized components, including their values at the edge of the core. -/
theorem normalized_core {P : ℝ} (hP : 0 < P) {p q : ℝ → ℝ}
    (hp : ContinuousOn p (Icc 0 P)) (hq : ContinuousOn q (Icc 0 P))
    (hp₀ : ∀ r ∈ Icc 0 P, 0 ≤ p r) (hq₀ : ∀ r ∈ Icc 0 P, 0 ≤ q r)
    (h₀ : 0 < ∫ r in (0 : ℝ)..P, (p r + q r) * r) :
    ∃ C > 0, ∀ {A B : ℝ → ℝ}, ContinuousOn A (Icc 0 P) → ContinuousOn B (Icc 0 P) →
      ∀ {G : ℝ}, 0 ≤ G →
        weightedSquare P (fun r ↦ A r - A P) ≤ G →
        weightedSquare P (fun r ↦ B r - B P) ≤ G →
        weightedSquare P (fun r ↦ B r - A r) ≤ G →
        weightedSquare P A + weightedSquare P B + A P ^ 2 + B P ^ 2 ≤
          C * (G + (∫ r in (0 : ℝ)..P, (p r * A r + q r * B r) * r) ^ 2) := by
  obtain ⟨pmax,hpmax,hpM⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hP.le) hp
  obtain ⟨qmax,hqmax,hqM⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hP.le) hq
  let d := P ^ 2 / 2
  let b := ∫ r in (0 : ℝ)..P, (p r + q r) * r
  let K := 2 * (p pmax) ^ 2 + 8 * (q qmax) ^ 2
  let C₀ := (2 + 2 * d * K) / b ^ 2
  let C := (4 * d + 3) * C₀ + 10 + 20 / d
  have hd : 0 < d := by dsimp [d]; positivity
  have hb : 0 < b := h₀
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro A B hA hB G hG hA₁ hB₁ hBA
  let F (r : ℝ) := A r - A P
  let H (r : ℝ) := B r - A P
  have hF : ContinuousOn F (Icc 0 P) := hA.sub (continuousOn_const (c := A P))
  have hH : ContinuousOn H (Icc 0 P) := hB.sub (continuousOn_const (c := A P))
  change weightedSquare P F ≤ G at hA₁
  have hH₁ : weightedSquare P H ≤ 4 * G := by
    have he : H = (fun r ↦ B r - A r) + F := by ext r; dsimp [H,F]; ring
    rw [he]
    have he' := weightedSquare_add hP.le (f := fun r ↦ B r - A r) (hB.sub hA) hF
    linarith
  have htr : (B P - A P) ^ 2 ≤ 10 / d * G := by
    have he : (fun _ : ℝ ↦ B P - A P) = H + (fun r ↦ B P - B r) := by
      ext r
      dsimp [H]
      ring
    have ho : weightedSquare P (fun r ↦ B P - B r) = weightedSquare P (fun r ↦ B r - B P) := by
      unfold weightedSquare
      apply intervalIntegral.integral_congr
      intro r _
      ring
    have ht := weightedSquare_add hP.le (g := fun r ↦ B P - B r) hH (continuousOn_const.sub hB)
    rw [← he,weightedSquare_const,ho] at ht
    rw [show 10 / d * G = (10 * G) / d by ring]
    apply (le_div_iff₀ hd).2
    dsimp [d] at ht ⊢
    nlinarith
  let M := ∫ r in (0 : ℝ)..P, (p r * A r + q r * B r) * r
  let e (r : ℝ) := p r * F r + q r * H r
  have hec : ContinuousOn e (Icc 0 P) := (hp.mul hF).add (hq.mul hH)
  have he₁ : weightedSquare P e ≤ K * G := by
    have hpP : weightedSquare P (fun r ↦ p r * F r) ≤ (p pmax) ^ 2 * weightedSquare P F := by
      refine weightedSquare_compare hP.le (hp.mul hF) hF fun r hr ↦ ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hp₀ r hr) (hpM hr) 2) (sq_nonneg _)
    have hqP : weightedSquare P (fun r ↦ q r * H r) ≤ (q qmax) ^ 2 * weightedSquare P H := by
      refine weightedSquare_compare hP.le (hq.mul hH) hH fun r hr ↦ ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hq₀ r hr) (hqM hr) 2) (sq_nonneg _)
    have heA := weightedSquare_add hP.le (f := fun r ↦ p r * F r) (g := fun r ↦ q r * H r)
      (hp.mul hF) (hq.mul hH)
    change weightedSquare P e ≤ _ at heA
    dsimp [K]
    nlinarith [mul_le_mul_of_nonneg_left hA₁ (sq_nonneg (p pmax)),
      mul_le_mul_of_nonneg_left hH₁ (sq_nonneg (q qmax))]
  have heM : (∫ r in (0 : ℝ)..P, e r * r) = M - b * A P := by
    have hMc : ContinuousOn (fun r ↦ (p r * A r + q r * B r) * r) (Icc 0 P) :=
      ((hp.mul hA).add (hq.mul hB)).mul continuousOn_id
    have hbc : ContinuousOn (fun r ↦ (p r + q r) * r) (Icc 0 P) := (hp.add hq).mul continuousOn_id
    calc
      _ = ∫ r in (0 : ℝ)..P, ((p r * A r + q r * B r) * r - A P * ((p r + q r) * r)) := by
        apply intervalIntegral.integral_congr
        intro r _
        dsimp [e,F,H]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_sub (hMc.intervalIntegrable_of_Icc hP.le)
          ((hbc.intervalIntegrable_of_Icc hP.le).const_mul _),intervalIntegral.integral_const_mul]
        change M - A P * b = M - b * A P
        ring
  have hbA : A P ^ 2 ≤ C₀ * (G + M ^ 2) := by
    have hs := weighted_integral_sq hP hec
    rw [heM] at hs
    change (M - b * A P) ^ 2 ≤ d * weightedSquare P e at hs
    have hh := hs.trans (mul_le_mul_of_nonneg_left he₁ hd.le)
    have hc : b ^ 2 * A P ^ 2 ≤ (2 + 2 * d * K) * (G + M ^ 2) := by
      nlinarith [sq_nonneg (2 * M - b * A P), mul_nonneg (mul_nonneg hd.le hK) (sq_nonneg M)]
    unfold C₀
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (sq_pos_of_pos hb)).2 (by simpa only [mul_comm (A P ^ 2)] using hc)
  have hfA : weightedSquare P A ≤ 2 * G + 2 * d * A P ^ 2 := by
    have h := weightedSquare_add hP.le (g := fun _ ↦ A P) hF continuousOn_const
    rw [show F + (fun _ ↦ A P) = A by ext r; simp [F],weightedSquare_const] at h
    change weightedSquare P A ≤ 2 * weightedSquare P F + 2 * (d * A P ^ 2) at h
    linarith
  have hfB : weightedSquare P B ≤ 8 * G + 2 * d * A P ^ 2 := by
    have h := weightedSquare_add hP.le (g := fun _ ↦ A P) hH continuousOn_const
    rw [show H + (fun _ ↦ A P) = B by ext r; simp [H],weightedSquare_const] at h
    change weightedSquare P B ≤ 2 * weightedSquare P H + 2 * (d * A P ^ 2) at h
    linarith
  have hbt : B P ^ 2 ≤ 2 * A P ^ 2 + (20 / d) * G := by
    rw [show (20 : ℝ) / d * G = 2 * (10 / d * G) by ring]
    nlinarith [sq_nonneg (B P - 2 * A P)]
  change weightedSquare P A + weightedSquare P B + A P ^ 2 + B P ^ 2 ≤ C * (G + M ^ 2)
  dsimp only [C]
  have hmul := mul_le_mul_of_nonneg_left hbA (show 0 ≤ 4 * d + 3 by positivity)
  have hpos := mul_nonneg (show 0 ≤ 10 + 20 / d by positivity) (sq_nonneg M)
  linarith

end GPFilament.PlanarCoercivity
