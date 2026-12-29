/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftData
import GPFilament.Linear.MovingCalculus

/-! # The unadjusted connection in phase and amplitude components -/

@[expose] public noncomputable section

open Set
open scoped InnerProductSpace

namespace GPFilament.LiftRate

/-- The connection after factoring out the common complex factor of the two lifts. -/
def connectionBracket (z z' : ℂ) (m : ℝ) : ℝ :=
  z.im * z'.re - z.re * z'.im - m * (z.re ^ 2 + z.im ^ 2)

/-- A real common rate, including the divergence term, drops out of the connection. -/
theorem connection_inner (e z z' m : ℂ) (b : ℝ) :
    ⟪Complex.I * (e * (z' + (m + (b : ℂ)) * z)), e * z⟫_ℝ =
      (e.re ^ 2 + e.im ^ 2) * connectionBracket z z' m.im := by
  simp only [Moving.real_inner_complex,connectionBracket,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

/-- The product of the two first derivatives cancels after differentiating the connection. -/
theorem connectionBracket_deriv {S : Set ℝ} {t : ℝ} {z z' : ℝ → ℂ} {m : ℝ → ℝ}
    {v : ℂ} {q : ℝ} (hz : HasDerivWithinAt z (z' t) S t)
    (hz' : HasDerivWithinAt z' v S t) (hm : HasDerivWithinAt m q S t) :
    HasDerivWithinAt (fun τ ↦ connectionBracket (z τ) (z' τ) (m τ))
      (connectionBracket (z t) v q -
        2 * m t * ((z t).re * (z' t).re + (z t).im * (z' t).im)) S t := by
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t hz
  have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t hz
  have hr' := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t hz'
  have hi' := Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t hz'
  have hd := ((hi.mul hr').sub (hr.mul hi')).sub (hm.mul ((hr.pow 2).add (hi.pow 2)))
  refine hd.congr_deriv ?_
  simp only [connectionBracket,Function.comp_apply,Pi.add_apply,Pi.pow_apply,
    Complex.reCLM_apply,Complex.imCLM_apply]
  ring

theorem abs_connectionBracket_le (z z' : ℂ) (m : ℝ) :
    |connectionBracket z z' m| ≤
      |z.im| * |z'.re| + |z.re| * |z'.im| + |m| * (z.re ^ 2 + z.im ^ 2) := by
  unfold connectionBracket
  exact ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans_eq (by
    simp only [abs_mul, abs_of_nonneg (add_nonneg (sq_nonneg z.re) (sq_nonneg z.im))])

/-- The weighted density has one derivative of the area and one differentiated bracket. -/
theorem weighted_connection_deriv {S : Set ℝ} {t : ℝ} {z z' : ℝ → ℂ} {m J : ℝ → ℝ}
    {v : ℂ} {q j : ℝ} (hz : HasDerivWithinAt z (z' t) S t)
    (hz' : HasDerivWithinAt z' v S t) (hm : HasDerivWithinAt m q S t)
    (hJ : HasDerivWithinAt J j S t) :
    HasDerivWithinAt (fun τ ↦ J τ * connectionBracket (z τ) (z' τ) (m τ))
      (j * connectionBracket (z t) (z' t) (m t) +
        J t * (connectionBracket (z t) v q -
          2 * m t * ((z t).re * (z' t).re + (z t).im * (z' t).im))) S t := by
  exact (hJ.mul (connectionBracket_deriv hz hz' hm)).congr_deriv (by ring)

end GPFilament.LiftRate

end
