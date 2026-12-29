/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.WaveResidualEnvelope

@[expose] public noncomputable section

open scoped ContDiff

namespace GPFilament.WaveResidual

/-- Absorb powers of the normal weight using the physical tube radius. -/
theorem wave_rate {ε G r A A' : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hG : 1 ≤ G) (hr : 1 ≤ r)
    (hεr : ε*r ≤ G) (hA : 0 ≤ A) (hA₁ : A ≤ 1) (hA' : 0 ≤ A') (hA'₁ : A' ≤ 1)
    (hprev : ε^2*A' ≤ A) {i j l p s t : ℕ}
    (hi : 2+t+(if j = 0 then 2 else 0) ≤ i) (hs : s ≤ t) (ha : 1 ≤ j+l) :
    ε^i*A^j*A'^l*G^p*r^s ≤ ε^2*A*G^(p+t) := by
  have hr' : r^s ≤ r^t := pow_le_pow_right₀ hr hs
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  have hεrt : ε^t*r^t ≤ G^t := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hεr _
  have H (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≤ ε^2) (h' : b ≤ A) :
      a*b*G^p*(ε^t*r^t) ≤ ε^2*A*G^(p+t) := by
    rw [pow_add]
    calc
      _ = a*b*(G^p*(ε^t*r^t)) := by ring
      _ ≤ ε^2*A*(G^p*G^t) := by gcongr
      _ = _ := by ring
  by_cases hj : j = 0
  · subst j
    simp only [ite_true,zero_add] at hi ha
    have Hε : ε^i ≤ ε^(2+t+2) := pow_le_pow_of_le_one hε hε' hi
    have HA : A'^l ≤ A' := by
      simpa only [pow_one] using (pow_le_pow_of_le_one hA' hA'₁ ha : A'^l ≤ A'^1)
    simp only [pow_zero,mul_one]
    calc
      _ ≤ ε^(2+t+2)*A'*G^p*r^t := by gcongr
      _ = ε^2*(ε^2*A')*G^p*(ε^t*r^t) := by rw [pow_add,pow_add]; ring
      _ ≤ _ := H _ _ (by positivity) (by positivity) le_rfl hprev
  · simp only [ite_eq_right hj,add_zero] at hi
    have Hε : ε^i ≤ ε^(2+t) := pow_le_pow_of_le_one hε hε' hi
    have HA : A^j*A'^l ≤ A := by
      refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hA' hA'₁)).trans ?_
      simpa only [pow_one] using (pow_le_pow_of_le_one hA hA₁ (by omega : 1 ≤ j) : A^j ≤ A^1)
    calc
      _ = ε^i*(A^j*A'^l)*G^p*r^s := by ring
      _ ≤ ε^(2+t)*A*G^p*r^t := by gcongr
      _ = ε^2*A*G^p*(ε^t*r^t) := by rw [pow_add]; ring
      _ ≤ _ := H _ _ (by positivity) hA le_rfl le_rfl

end GPFilament.WaveResidual
