/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.RegionalGeometry

/-! # A polarized form bound for a nonnegative quadratic energy -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology Real

namespace GPFilament.Regional

/-- A symmetric polarization identity and a quadratic energy diagonal bound imply a mixed bound. -/
theorem polarization_bound {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Q : E → ℝ} {b : E → E → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hQ : ∀ u, 0 ≤ Q u)
    (hpair : ∀ u v, Q (u+v)+Q (u-v) ≤ 4*Q u+4*Q v)
    (hhom : ∀ (a : ℝ) u, Q (a • u) = a^2*Q u)
    (hpol : ∀ u v, 4*b u v = b (u+v) (u+v)-b (u-v) (u-v))
    (hbil : ∀ (a d : ℝ) u v, b (a • u) (d • v) = a*d*b u v)
    (hdiag : ∀ u, |b u u| ≤ C*Q u) (u v : E) :
    |b u v| ≤ (2*C)*√(Q u)*√(Q v) := by
  have hb (x y : E) : 4 * |b x y| ≤ C*(4*Q x+4*Q y) := by
    have H := (abs_sub (b (x+y) (x+y)) (b (x-y) (x-y))).trans (add_le_add (hdiag _) (hdiag _))
    rw [← hpol,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)] at H
    exact H.trans (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hpair x y) hC)
  have hg (δ : ℝ) (hδ : 0 < δ) :
      |b u v| ≤ (2*C)*√(Q u+δ)*√(Q v+δ) := by
    let a := √(Q v+δ)
    let d := √(Q u+δ)
    have ha : 0 < a := Real.sqrt_pos.2 (by linarith [hQ v])
    have hd : 0 < d := Real.sqrt_pos.2 (by linarith [hQ u])
    have ha₁ : a^2 = Q v+δ := Real.sq_sqrt (by linarith [hQ v])
    have hd₁ : d^2 = Q u+δ := Real.sq_sqrt (by linarith [hQ u])
    have H := hb (a • u) (d • v)
    rw [hbil,hhom,hhom,abs_mul (a*d),abs_of_pos (mul_pos ha hd)] at H
    have H' : C*(4*(a^2*Q u)+4*(d^2*Q v)) ≤ 4*(a*d)*((2*C)*√(Q u+δ)*√(Q v+δ)) := by
      change _ ≤ 4*(a*d)*((2*C)*d*a)
      calc
        _ ≤ C*(4*(a^2*d^2)+4*(d^2*a^2)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC
          · gcongr; linarith
          · gcongr; linarith
        _ = _ := by ring
    have he : (4*(a*d)) * |b u v| ≤ (4*(a*d)) * ((2*C)*√(Q u+δ)*√(Q v+δ)) := by
      rw [mul_assoc (4:ℝ)]
      exact H.trans H'
    exact le_of_mul_le_mul_left he (by positivity)
  have hg' : ∀ᶠ δ : ℝ in 𝓝[>] 0, |b u v| ≤ (2*C)*√(Q u+δ)*√(Q v+δ) := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ using hg δ hδ
  have ht : Tendsto (fun δ : ℝ ↦ (2*C)*√(Q u+δ)*√(Q v+δ)) (𝓝[>] 0)
      (𝓝 ((2*C)*√(Q u)*√(Q v))) := by
    have hc : Continuous (fun δ : ℝ ↦ (2*C)*√(Q u+δ)*√(Q v+δ)) := by fun_prop
    have h₀ := hc.continuousAt (x := (0:ℝ))
    have h₁ := h₀.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    simpa only [add_zero] using h₁
  exact ge_of_tendsto ht hg'

end GPFilament.Regional

end
