/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftGramCoordinates

/-! # Product estimates for the determinant in the translation Gram matrix -/

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace GPFilament.LiftSize

/-- The area-weighted Gram integrand in the physical translation fields. -/
def gramDensity (B : FilamentData) (i j : Fin 2) (s t : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  B.area t s y * ⟪Complex.I * B.translation t i s y, B.translation t j s y⟫_ℝ

/-- Real determinant form of the symplectic product. -/
theorem lift_pairing_eq_det (z u : ℂ) :
    ⟪Complex.I * z, u⟫_ℝ = z.re * u.im - z.im * u.re := by
  simp only [Moving.real_inner_complex, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

/-- A common bounded scalar weight multiplying a two-by-two determinant. -/
theorem gram_det_bound {a b : Fin 2 → ℝ} {g A D G : ℝ}
    (hg : |g| ≤ G) (ha : ∀ i, |a i| ≤ A) (hb : ∀ i, |b i| ≤ D) :
    |g * (a 0 * b 1 - b 0 * a 1)| ≤ 2 * G * A * D := by
  have hA := (abs_nonneg _).trans (ha 0)
  have hD := (abs_nonneg _).trans (hb 0)
  have hG := (abs_nonneg _).trans hg
  rw [abs_mul]
  calc
    _ ≤ G * (A * D + D * A) := by
      apply mul_le_mul hg _ (abs_nonneg _) hG
      refine (abs_sub _ _).trans ?_
      simp only [abs_mul]
      exact add_le_add (mul_le_mul (ha 0) (hb 1) (abs_nonneg _) hA)
        (mul_le_mul (hb 0) (ha 1) (abs_nonneg _) hD)
    _ = _ := by ring

/-- Differentiating a weighted determinant costs one derivative of its weight or of one entry. -/
theorem gram_det_hasDerivWithin_le {S : Set ℝ} {x : ℝ}
    {a b : Fin 2 → ℝ → ℝ} {g : ℝ → ℝ} {a' b' : Fin 2 → ℝ} {g' A D G : ℝ}
    (hdg : HasDerivWithinAt g g' S x)
    (hda : ∀ i, HasDerivWithinAt (a i) (a' i) S x)
    (hdb : ∀ i, HasDerivWithinAt (b i) (b' i) S x)
    (hg : |g x| ≤ G) (hg' : |g'| ≤ G)
    (ha : ∀ i, |a i x| ≤ A) (ha' : ∀ i, |a' i| ≤ A)
    (hb : ∀ i, |b i x| ≤ D) (hb' : ∀ i, |b' i| ≤ D) :
    ∃ c, HasDerivWithinAt (fun u ↦ g u * (a 0 u * b 1 u - b 0 u * a 1 u)) c S x ∧
      |c| ≤ 6 * G * A * D := by
  have h := hdg.mul (((hda 0).mul (hdb 1)).sub ((hdb 0).mul (hda 1)))
  refine ⟨_, h, ?_⟩
  have h₀ := gram_det_bound hg' ha hb
  have h₁ := gram_det_bound (g := g x) hg ha' hb
  have h₂ := gram_det_bound (g := g x) hg ha hb'
  have he :
      g' * (a 0 x * b 1 x - b 0 x * a 1 x) +
        g x * ((a' 0 * b 1 x + a 0 x * b' 1) - (b' 0 * a 1 x + b 0 x * a' 1)) =
      g' * (a 0 x * b 1 x - b 0 x * a 1 x) +
        (g x * (a' 0 * b 1 x - b 0 x * a' 1) + g x * (a 0 x * b' 1 - b' 0 * a 1 x)) := by ring
  simp only [Pi.mul_apply, Pi.sub_apply]
  rw [he]
  exact ((abs_add_le _ _).trans (add_le_add h₀ ((abs_add_le _ _).trans (add_le_add h₁ h₂)))).trans_eq (by ring)

/-- Expand the determinant change into one term for each changed component of each column. -/
theorem gram_det_sub_bound {a b c d : Fin 2 → ℝ} {A D X Y : ℝ}
    (hb : ∀ j, |b j| ≤ D) (hc : ∀ j, |c j| ≤ A)
    (hac : ∀ j, |a j - c j| ≤ X) (hbd : ∀ j, |b j - d j| ≤ Y) :
    |(a 0 * b 1 - b 0 * a 1) - (c 0 * d 1 - d 0 * c 1)| ≤ 2 * X * D + 2 * A * Y := by
  have h₁ := gram_det_bound (a := a - c) (g := 1) (G := 1) (by norm_num) hac hb
  have h₂ := gram_det_bound (b := b - d) (g := 1) (G := 1) (by norm_num) hc hbd
  simp only [one_mul, mul_one, Pi.sub_apply] at h₁ h₂
  have he : (a 0 * b 1 - b 0 * a 1) - (c 0 * d 1 - d 0 * c 1) =
      ((a 0 - c 0) * b 1 - b 0 * (a 1 - c 1)) + (c 0 * (b 1 - d 1) - (b 0 - d 0) * c 1) := by ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)


end GPFilament.LiftSize

end
