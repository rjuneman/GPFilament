/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CutSourceCalculus

/-! # The cut residual and the smooth source of the wave -/

@[expose] public noncomputable section

open Set Filter Function InnerProductSpace
open scoped ContDiff Topology InnerProductSpace Laplacian ComplexConjugate

namespace GPFilament

open FarResidual (slab germs)
open CutSource

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ³ × ℝ
local notation "e" => fun j : Fin 3 ↦ (EuclideanSpace.single j 1 : ℝ³)

/-- The residual divided by `i U`, with a cutoff `χ` that removes the zeros of `U`. Its real part is `H₁`, its imaginary part `H₂`. -/
def cutResidual (ε T : ℝ) (χ : ℝ³ → ℝ → ℝ) (U : ℝ³ → ℝ → ℂ) (x : ℝ³) (t : ℝ) : ℂ :=
  ((1 - χ x t : ℝ) : ℂ) * (gpResidual ε T U x t / (Complex.I * U x t))

/-- The source of the wave for the field `U` (paper, `higherouterwavesource`). -/
def cutSource (ε T : ℝ) (χ : ℝ³ → ℝ → ℝ) (U : ℝ³ → ℝ → ℂ) (x : ℝ³) (t : ℝ) : ℝ :=
  let H₂ : ℝ³ → ℝ → ℝ := fun x t ↦ (cutResidual ε T χ U x t).im
  fastDeriv ε T H₂ x t / (√2 * ε) + ⟪phaseGradient (U · t) x, gradient (H₂ · t) x⟫_ℝ - (cutResidual ε T χ U x t).re / ε ^ 2

/-- A7: the source of the wave is one smooth function on the whole space if the cutoff is 1 near the zeros of the field. Without the cut part the residual is zero. -/
theorem cut_source_smooth {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T) {χ : ℝ³ → ℝ → ℝ} {U : ℝ³ → ℝ → ℂ}
    (hU : ContDiffOn ℝ ∞ (uncurry U) (univ ×ˢ Icc 0 T)) (hχ : ContDiffOn ℝ ∞ (uncurry χ) (univ ×ˢ Icc 0 T))
    (hz : ∀ x, ∀ t ∈ Icc 0 T, U x t = 0 → ∀ᶠ p in 𝓝[univ ×ˢ Icc 0 T] (x, t), uncurry χ p = 1) :
    ContDiffOn ℝ ∞ (uncurry (cutResidual ε T χ U)) (univ ×ˢ Icc 0 T) ∧ ContDiffOn ℝ ∞ (uncurry (cutSource ε T χ U)) (univ ×ˢ Icc 0 T) ∧
      ∀ x, ∀ t ∈ Icc 0 T, gpResidual ε T U x t - Complex.I * U x t * (((cutResidual ε T χ U x t).re : ℂ) + Complex.I * ((cutResidual ε T χ U x t).im : ℂ)) =
        (χ x t : ℂ) * gpResidual ε T U x t := by
  let H₂ (x : ℝ³) (t : ℝ) := (cutResidual ε T χ U x t).im
  have hR := residual_smooth (ε := ε) hT hU
  have hzero {p : Q} (h : ∀ᶠ q in 𝓝[slab T] p, uncurry χ q = 1) :
      uncurry (cutResidual ε T χ U) =ᶠ[𝓝[slab T] p] fun _ ↦ 0 := by
    filter_upwards [h] with q hq
    change χ q.1 q.2 = 1 at hq
    simp [uncurry,cutResidual,hq]
  have hcut : Smooth T (cutResidual ε T χ U) := by
    intro p hp
    by_cases h : U p.1 p.2 = 0
    · have he := hzero (hz _ _ hp.2 h)
      exact contDiffWithinAt_const.congr_of_eventuallyEq he (he.self_of_nhdsWithin hp)
    · have hχ₁ := Complex.ofRealCLM.contDiff.contDiffAt.comp_contDiffWithinAt p
        (contDiffWithinAt_const (c := (1:ℝ)).sub (hχ p hp))
      have hU₁ : ContDiffWithinAt ℝ ∞ (fun q : Q ↦ Complex.I * U q.1 q.2) (slab T) p :=
        (hU p hp).const_smul Complex.I
      change ContDiffWithinAt ℝ ∞ (fun q : Q ↦ ((1 - χ q.1 q.2 : ℝ) : ℂ) *
        (gpResidual ε T U q.1 q.2 / (Complex.I * U q.1 q.2))) (slab T) p
      rw [show (fun q : Q ↦ ((1 - χ q.1 q.2 : ℝ) : ℂ) *
          (gpResidual ε T U q.1 q.2 / (Complex.I * U q.1 q.2))) =
        (fun q : Q ↦ ((1 - χ q.1 q.2 : ℝ) : ℂ) *
          (gpResidual ε T U q.1 q.2 * (Complex.I * U q.1 q.2)⁻¹)) by simp only [div_eq_mul_inv]]
      exact hχ₁.mul ((hR p hp).mul (hU₁.fun_inv (mul_ne_zero Complex.I_ne_zero h)))
  have hH₂ : Smooth T H₂ := Complex.imCLM.contDiff.comp_contDiffOn hcut
  have hfast : Smooth T (fastDeriv ε T H₂) :=
    contDiffOn_const.mul (show ContDiffOn ℝ ∞
      (fun p : Q ↦ derivWithin (H₂ p.1) (Icc 0 T) p.2) (slab T) from rate_smooth hT hH₂)
  have htime : Smooth T (fun x t ↦ fastDeriv ε T H₂ x t / (√2 * ε)) :=
    hfast.div contDiffOn_const (fun _ _ ↦ mul_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)) hε.ne')
  have hre := (Complex.reCLM.contDiff.comp_contDiffOn hcut).div_const (ε^2)
  refine ⟨hcut,?_ ,?_⟩
  · intro p hp
    by_cases h : U p.1 p.2 = 0
    · have he : uncurry H₂ =ᶠ[𝓝[slab T] p] fun _ ↦ 0 := by
        filter_upwards [hzero (hz _ _ hp.2 h)] with q hq
        exact (congrArg Complex.im hq).trans Complex.zero_im
      have hh := eventually_eventually_nhdsWithin.mpr he
      have hvan : uncurry (cutSource ε T χ U) =ᶠ[𝓝[slab T] p] fun _ ↦ 0 := by
        filter_upwards [hh,self_mem_nhdsWithin,hzero (hz _ _ hp.2 h)] with q hq hqS hqZ
        obtain ⟨hsp,htp⟩ := germs (x := q.1) (f := H₂) (g := fun _ _ ↦ 0) hqS.2 hq
        have hdt : derivWithin (H₂ q.1) (Icc 0 T) q.2 = 0 :=
          (htp.derivWithin_eq_of_mem hqS.2).trans (congrFun (derivWithin_const (Icc 0 T) (0 : ℝ)) q.2)
        have hdg : gradient (H₂ · q.2) q.1 = 0 :=
          (congrArg (fun L : ℝ³ →L[ℝ] ℝ ↦ (InnerProductSpace.toDual ℝ ℝ³).symm L)
            (hsp.fderiv_eq (𝕜 := ℝ))).trans (gradient_const _ _)
        change cutResidual ε T χ U q.1 q.2 = 0 at hqZ
        change fastDeriv ε T H₂ q.1 q.2 / (√2 * ε) +
          ⟪phaseGradient (U · q.2) q.1, gradient (H₂ · q.2) q.1⟫_ℝ -
          (cutResidual ε T χ U q.1 q.2).re / ε^2 = 0
        simp [fastDeriv,hdt,hdg,hqZ]
      exact contDiffWithinAt_const.congr_of_eventuallyEq hvan (hvan.self_of_nhdsWithin hp)
    · have hnorm := (contDiff_norm_sq (𝕜 := ℝ) (E := ℂ)).comp_contDiffOn hU
      have hcomp (j : Fin 3) : ContDiffWithinAt ℝ ∞
          (fun q : Q ↦ phaseGradient (U · q.2) q.1 j * gradient (H₂ · q.2) q.1 j) (slab T) p := by
        have ha : ContDiffOn ℝ ∞ (fun q : Q ↦ conj (U q.1 q.2)) (slab T) :=
          Complex.conjCLE.contDiff.comp_contDiffOn hU
        have hd : Smooth T (fun x t ↦ fderiv ℝ (U · t) x (e j)) := space_smooth hT hU (e j)
        have hi := Complex.imCLM.contDiff.comp_contDiffOn (ha.mul (show ContDiffOn ℝ ∞
          (fun q : Q ↦ fderiv ℝ (U · q.2) q.1 (e j)) (slab T) from hd))
        have hn : ‖U p.1 p.2‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr h)
        have hg := space_smooth hT hH₂ (e j)
        simp only [FarResidual.gradient_coord]
        change ContDiffWithinAt ℝ ∞ (fun q : Q ↦
          (conj (U q.1 q.2) * fderiv ℝ (U · q.2) q.1 (e j)).im / ‖U q.1 q.2‖^2 *
          fderiv ℝ (H₂ · q.2) q.1 (e j)) (slab T) p
        exact ((hi p hp).div (hnorm p hp) hn).mul (hg p hp)
      have hi : ContDiffWithinAt ℝ ∞
          (fun q : Q ↦ ⟪phaseGradient (U · q.2) q.1, gradient (H₂ · q.2) q.1⟫_ℝ) (slab T) p := by
        simp only [FarResidual.inner_coords]
        exact ContDiffWithinAt.sum (fun j _ ↦ hcomp j)
      exact ((htime p hp).add hi).sub (hre p hp)
  · intro x t ht
    have he : ((cutResidual ε T χ U x t).re : ℂ) + Complex.I * ((cutResidual ε T χ U x t).im : ℂ) =
        cutResidual ε T χ U x t := by simpa only [mul_comm Complex.I _] using Complex.re_add_im (cutResidual ε T χ U x t)
    rw [he]
    by_cases h : U x t = 0
    · have hχ' : χ x t = 1 := (hz x t ht h).self_of_nhdsWithin ⟨mem_univ _,ht⟩
      simp [hχ',h]
    · have hn := mul_ne_zero Complex.I_ne_zero h
      rw [cutResidual,mul_left_comm (Complex.I * U x t),← mul_div_assoc,mul_div_cancel_left₀ _ hn]
      push_cast
      ring

end GPFilament

end
