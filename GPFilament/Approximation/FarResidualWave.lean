/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FarResidualPhase

/-! # The exterior residual after the wave correction -/

@[expose] public noncomputable section

open Set Filter Function InnerProductSpace
open scoped ContDiff Topology InnerProductSpace Laplacian

namespace GPFilament.FarResidual

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

abbrev amplitude (ε T : ℝ) (H a : ℝ³ → ℝ → ℝ) (x : ℝ³) (τ : ℝ) :=
  (H x τ + √2 * ε * slabRate T a x τ)/2

theorem amplitude_smooth {ε T : ℝ} (hT : 0 < T) {H a : ℝ³ → ℝ → ℝ}
    (hH : ContDiffOn ℝ ∞ (uncurry H) (slab T)) (ha : ContDiffOn ℝ ∞ (uncurry a) (slab T)) :
    ContDiffOn ℝ ∞ (uncurry (amplitude ε T H a)) (slab T) :=
  (hH.add (contDiffOn_const.mul (FarSource.smooth_rate hT ha))).div_const 2

theorem correction_smooth {T : ℝ} {U : ℝ³ → ℝ → ℂ} {a b : ℝ³ → ℝ → ℝ}
    (hU : Smooth T U) (ha : ContDiffOn ℝ ∞ (uncurry a) (slab T))
    (hb : ContDiffOn ℝ ∞ (uncurry b) (slab T)) :
    Smooth T (outerCorrection U a b) := by
  have A := Complex.ofRealCLM.contDiff.comp_contDiffOn ha
  have B := Complex.ofRealCLM.contDiff.comp_contDiffOn hb
  exact hU.mul ((A.const_smul Complex.I).sub B).cexp

theorem wave_residual {ε T τ : ℝ} (hε : 0 < ε) (hc : 0 < scale ε) (hT : 0 < T)
    (hτ : τ ∈ Icc 0 T) {x : ℝ³} {U : ℝ³ → ℝ → ℂ}
    (hU : Smooth T U) {V : ℝ³ → ℝ → ℝ³} {α β a H₁ H₂ : ℝ³ → ℝ → ℝ}
    (ha : ContDiffOn ℝ ∞ (uncurry a) (slab T))
    (hH : ContDiffOn ℝ ∞ (uncurry H₂) (slab T))
    (hA : amplitudeGradient (U · τ) x = -gradient (β · τ) x)
    (hV : phaseGradient (U · τ) x = V x τ + gradient (α · τ) x)
    (hq : ‖U x τ‖ ^ 2 = Real.exp (-2*β x τ))
    (hR : gpResidual ε (scale ε*T) (rescale (scale ε) U) x (scale ε*τ) =
      Complex.I * U x τ * (H₁ x τ + Complex.I * H₂ x τ))
    (hwave : -slabRate T (slabRate T a) x τ + (Δ (a · τ)) x =
      slabRate T H₂ x τ / (√2 * ε) + ⟪V x τ + gradient (α · τ) x, gradient (H₂ · τ) x⟫_ℝ - H₁ x τ / ε ^ 2) :
    let b := amplitude ε T H₂ a
    let W := outerCorrection U a b
    gpResidual ε (scale ε*T) (rescale (scale ε) W) x (scale ε*τ) =
      Complex.I * W x τ * ((farReal ε T V α β a b 0 x τ : ℂ) +
        Complex.I * (farImag ε T V α β a b 0 x τ : ℂ)) := by
  dsimp only
  let c := scale ε
  let t := c*τ
  let A := rescale c a
  let B := outerAmplitude ε (c*T) (rescale c H₂) A
  let Uₚ := rescale c U
  have ht : t ∈ Icc 0 (c*T) := mul_mem hc hτ
  have hval : t/c = τ := by dsimp [t]; exact mul_div_cancel_left₀ τ (show c ≠ 0 from hc.ne')
  have hB (y : ℝ³) (v : ℝ) (hv : v ∈ Icc 0 (c*T)) :
      B y v = rescale c (amplitude ε T H₂ a) y v := by
    change (H₂ y (v/c) + √2 * ε * fastDeriv ε (c*T) A y v)/2 = _
    rw [fast_eq hc hT hv ha]
  have hvalScale : t/scale ε = τ := hval
  have hBs : (B · t) = (amplitude ε T H₂ a · τ) := by
    funext y
    simpa only [rescale,hval] using hB y t ht
  have hD : (fastDeriv ε (c*T) A · t) = (slabRate T a · τ) := by
    funext y
    simpa only [hvalScale] using fast_eq hc hT ht ha y
  have hAs : (A · t) = (a · τ) := by simp only [A,rescale,hval]
  have hHs : (rescale c H₂ · t) = (H₂ · τ) := by simp only [rescale,hval]
  have hUs : (Uₚ · t) = (U · τ) := by simp only [Uₚ,rescale,hval]
  have hW : ∀ y v, v ∈ Icc 0 (c*T) →
      outerCorrection Uₚ A B y v = rescale c (outerCorrection U a (amplitude ε T H₂ a)) y v := by
    intro y v hv
    simp only [outerCorrection,hB y v hv]
    rfl
  have hWg : uncurry (outerCorrection Uₚ A B) =ᶠ[𝓝[slab (c*T)] (x,t)]
      uncurry (rescale c (outerCorrection U a (amplitude ε T H₂ a))) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hW z.1 z.2 hz.2
  have nU : Uₚ x t ≠ 0 := by
    apply norm_ne_zero_iff.mp
    intro hz
    have he : Uₚ x t = U x τ := by simp only [Uₚ,rescale,hval]
    rw [he] at hz
    rw [hz,zero_pow (by decide : (2:ℕ) ≠ 0)] at hq
    exact (Real.exp_ne_zero _) hq.symm
  have hwp : -fastDeriv ε (c*T) (fastDeriv ε (c*T) A) x t + (Δ (A · t)) x =
      fastDeriv ε (c*T) (rescale c H₂) x t / (√2 * ε) +
        ⟪phaseGradient (Uₚ · t) x,gradient (rescale c H₂ · t) x⟫_ℝ - rescale c H₁ x t / ε^2 := by
    rw [fast_fast_eq hc hT ht ha,fast_eq hc hT ht hH,hAs,hHs,hUs,hV]
    simpa only [rescale,hval,hvalScale] using hwave
  have H : gpResidual ε (c*T) (outerCorrection Uₚ A B) x t =
      Complex.exp (Complex.I * (A x t : ℂ) - (B x t : ℂ)) *
        (gpResidual ε (c*T) Uₚ x t -
          Complex.I * Uₚ x t * (((rescale c H₁ x t : ℝ) : ℂ) + Complex.I * ((rescale c H₂ x t : ℝ) : ℂ))) +
      Complex.I * outerCorrection Uₚ A B x t *
        ((2 * ε ^ 2 * ⟪amplitudeGradient (Uₚ · t) x, gradient (A · t) x⟫_ℝ -
          √2 * ε ^ 3 * ⟪phaseGradient (Uₚ · t) x, gradient (fastDeriv ε (c*T) A · t) x⟫_ℝ -
          2 * ε ^ 2 * ⟪gradient (A · t) x, gradient (B · t) x⟫_ℝ : ℝ) +
          Complex.I * (-2 * (‖Uₚ x t‖ ^ 2 - 1) * B x t + ε ^ 2 * (Δ (B · t)) x +
            2 * ε ^ 2 * ⟪amplitudeGradient (Uₚ · t) x, gradient (B · t) x⟫_ℝ +
            2 * ε ^ 2 * ⟪phaseGradient (Uₚ · t) x, gradient (A · t) x⟫_ℝ +
            ε ^ 2 * (‖gradient (A · t) x‖ ^ 2 - ‖gradient (B · t) x‖ ^ 2) -
            ‖Uₚ x t‖ ^ 2 * (1 - Real.exp (-2 * B x t) - 2 * B x t) : ℝ)) :=
    outer_identity_of_ne_zero hε (mul_pos hc hT) (rescale_smooth hc hU)
      (rescale_smooth hc hH) (rescale_smooth hc ha) ht nU hwp
  rw [residual_congr ht hWg] at H
  rw [H]
  have hR' : gpResidual ε (c*T) Uₚ x t =
      Complex.I * Uₚ x t * ((rescale c H₁ x t : ℝ) + Complex.I * (rescale c H₂ x t : ℝ)) := by
    simpa only [Uₚ,t,rescale,hval] using hR
  have hq' : ‖Uₚ x t‖ ^ 2 = Real.exp (-2*β x τ) := by simpa only [Uₚ,rescale,hval] using hq
  have hb' : B x t = amplitude ε T H₂ a x τ := congrFun hBs x
  have hW' : outerCorrection Uₚ A B x t = outerCorrection U a (amplitude ε T H₂ a) x τ := by
    rw [hW x t ht]
    simp only [rescale,hval]
  rw [hR',sub_self,mul_zero,zero_add,hW',hUs,hA,hV,hAs,hBs,hD,hq',hb']
  simp [farReal,farImag,slabRate]
  left
  ring

end GPFilament.FarResidual
