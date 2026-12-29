/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.WaveResidualMetric
public import GPFilament.Approximation.WaveResidualRates

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.WaveResidual

open SymbolCalculus ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem laplacian_envelope {K : Set P} {V : Set ℝ²} {T : TubeCoefficients P} {m : ℕ}
    (hK : UniqueDiffOn ℝ K) (hV : IsOpen V)
    {ε G A A' C : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hG : 1 ≤ G)
    (hA : 0 ≤ A) (hA₁ : A ≤ 1) (hA' : 0 ≤ A') (hA'₁ : A' ≤ 1)
    (hC : 0 ≤ C) (hprev : ε^2*A' ≤ A) (hscale : ∀ y ∈ V, ε*scale y ≤ G)
    {b : Family P}
    (hσ : ∀ v ∈ uSet K, ∀ y ∈ V, (D K T.τ .time b v y).im = 0)
    (h₀ : ∀ i : Fin 2, Envelope m (uSet K) V (D K T.τ (if i = 0 then .along else .time) b)
      (fun y ↦ C*(ε*A+ε^4*A'*G*scale y^2)))
    (h₁ : ∀ j, Envelope m (uSet K) V (D K T.τ (.normal j) b)
      (fun y ↦ C*(ε^2*A+ε^4*A'*G*scale y)))
    (h₂ : Envelope m (uSet K) V (D K T.τ .along (D K T.τ .along b))
      (fun y ↦ C*(ε*A+ε^4*A'*G*scale y^2)))
    (h₃ : ∀ j, Envelope m (uSet K) V (D K T.τ .along (D K T.τ (.normal j) b))
      (fun y ↦ C*(ε^2*A+ε^4*A'*G*scale y)))
    (h₄ : ∀ j k, Envelope m (uSet K) V (D K T.τ (.normal j) (D K T.τ (.normal k) b))
      (fun y ↦ C*(ε^2*A*(scale y)⁻¹+ε^4*A'*G)))
    (hta : Envelope m (uSet K) V T.a (fun _ ↦ ε^2*G))
    (htb : ∀ j, Envelope m (uSet K) V (T.a₁ j) (fun y ↦ ε^2*G*scale y))
    (htc : ∀ j k, Envelope m (uSet K) V (T.a₂ j k) (fun y ↦ ε^2*G*scale y^2))
    (htp : ∀ i, Envelope m (uSet K) V (T.b i) (fun _ ↦ ε^2*G))
    (htn : ∀ j, Envelope m (uSet K) V (T.b₁ j) (fun _ ↦ ε*G)) :
    Envelope m (uSet K) V (fun v y ↦ (op T K b v y).re) (fun _ ↦ 26*2^m*C*G^4*ε^2*A) := by
  have H := (nonTimeOp_envelope hK hV (by simpa using h₀ 0) (by simpa using h₀ 1)
    h₁ h₂ h₃ h₄ hta htb htc htp htn).re (uniqueDiffOn_univ.prod hK) hV
  refine (H.congr (fun z hz ↦ ?_)).mono (fun y hy ↦ ?_)
  · have H' := opError_formula T K b z.1 z.2
    have Hb : op T K b z.1 z.2 = op flat K b z.1 z.2 + nonTimeOp T K b z.1 z.2 +
        Complex.I*T.σ*D K T.τ .time b z.1 z.2 := by
      change op T K b z.1 z.2 - op flat K b z.1 z.2 = _ at H'
      linear_combination H'
    change _ = (op T K b z.1 z.2).re
    rw [Hb]
    simp [uncurry,Complex.add_re,Complex.mul_re,Complex.mul_im,hσ z.1 hz.1 z.2 hz.2]
  · let r := scale y
    have hr : 1 ≤ r := one_le_scale y
    have r₀ : 0 ≤ r := zero_le_one.trans hr
    have hi : r⁻¹ ≤ 1 := (inv_le_one₀ (zero_lt_one.trans_le hr)).mpr hr
    have hi' : r^2*r⁻¹ = r := by field_simp [(zero_lt_one.trans_le hr).ne']
    let W := G^4*ε^2*A
    have hW : 0 ≤ W := by dsimp [W]; positivity
    have hRate {i j l p s t : ℕ} (hi : 2+t+(if j = 0 then 2 else 0) ≤ i)
        (hs : s ≤ t) (ha : 1 ≤ j+l) (hp : p+t ≤ 4) :
        ε^i*A^j*A'^l*G^p*r^s ≤ W := by
      refine (wave_rate hε.le hε₁ hG hr (hscale y hy) hA hA₁ hA' hA'₁ hprev hi hs ha).trans ?_
      dsimp [W]
      calc
        _ ≤ ε^2*A*G^4 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hG hp) (by positivity)
        _ = _ := by ring
    have h1 : ε^2*A ≤ W := by
      have H := hRate (i := 2) (j := 1) (l := 0) (p := 0) (s := 0) (t := 0)
        (by decide) (by decide) (by decide) (by decide)
      simpa only [pow_zero,pow_one,mul_one] using H
    have h2 : ε^4*A'*G ≤ W := by
      have H := hRate (i := 4) (j := 0) (l := 1) (p := 1) (s := 0) (t := 0)
        (by decide) (by decide) (by decide) (by decide)
      simpa only [pow_zero,pow_one,one_mul,mul_one] using H
    have h3 : ε^3*A*G ≤ W := by
      have H := hRate (i := 3) (j := 1) (l := 0) (p := 1) (s := 0) (t := 0)
        (by decide) (by decide) (by decide) (by decide)
      simpa only [pow_zero,pow_one,mul_one] using H
    have h4 : ε^6*A'*G^2*r^2 ≤ W := by
      have H := hRate (i := 6) (j := 0) (l := 1) (p := 2) (s := 2) (t := 2)
        (by decide) (by decide) (by decide) (by decide)
      simpa only [pow_zero,pow_one,mul_one,one_mul] using H
    have h5 : ε^4*A*G*r ≤ W := by
      have H := hRate (i := 4) (j := 1) (l := 0) (p := 1) (s := 1) (t := 1)
        (by decide) (by decide) (by decide) (by decide)
      simpa only [pow_zero,pow_one,mul_one] using H
    have h6 : ε^5*A'*G^2*r ≤ W := by
      have H := hRate (i := 5) (j := 0) (l := 1) (p := 2) (s := 1) (t := 1)
        (by decide) (by decide) (by decide) (by decide)
      simpa only [pow_zero,pow_one,mul_one,one_mul] using H
    have hs₀ : ε^2*A*r⁻¹ ≤ W := (mul_le_of_le_one_right (by positivity) hi).trans h1
    have hs₁ : ε^2*G*(ε*A+ε^4*A'*G*r^2) ≤ 2*W := by nlinarith only [h3,h4]
    have hs₂ : ε^2*G*r*(ε^2*A+ε^4*A'*G*r) ≤ 2*W := by nlinarith only [h5,h4]
    have hs₃ : ε^2*G*r^2*(ε^2*A*r⁻¹+ε^4*A'*G) ≤ 2*W := by
      rw [mul_add,show ε^2*G*r^2*(ε^2*A*r⁻¹) = ε^4*A*G*(r^2*r⁻¹) by ring,hi']
      nlinarith only [h5,h4]
    have hs₄ : ε*G*(ε^2*A+ε^4*A'*G*r) ≤ 2*W := by nlinarith only [h3,h6]
    have H₀ : C*(ε^2*A*r⁻¹+ε^4*A'*G) ≤ C*(2*W) := by
      gcongr
      linarith only [hs₀,h2]
    have hp : (1:ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
    have hE : C*W ≤ 2^m*C*W := by
      exact (le_mul_of_one_le_left (mul_nonneg hC hW) hp).trans_eq (by ring)
    dsimp [W, r] at *
    nlinarith only [H₀,hE,
      mul_le_mul_of_nonneg_left hs₁ (show 0 ≤ (2:ℝ)^m*C by positivity),
      mul_le_mul_of_nonneg_left hs₂ (show 0 ≤ (2:ℝ)^m*C by positivity),
      mul_le_mul_of_nonneg_left hs₃ (show 0 ≤ (2:ℝ)^m*C by positivity),
      mul_le_mul_of_nonneg_left hs₄ (show 0 ≤ (2:ℝ)^m*C by positivity)]

end GPFilament.WaveResidual
