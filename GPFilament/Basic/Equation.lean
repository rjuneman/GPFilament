/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import Mathlib

/-!
# The Gross–Pitaevskii equation (node D2)

`IsFiniteEnergySolution` and `phaseGradient` are word for word those of `GPChallenge.lean`. `gpResidual` is the
residual `S_ε(u) = i ε² |log ε| u_t + ε² Δu + (1 - |u|²) u` of the paper, equation (3.2).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ContDiff ComplexConjugate InnerProductSpace Laplacian Matrix

set_option autoImplicit false

noncomputable section

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- A finite-energy solution of the Gross–Pitaevskii equation: `u` is smooth on `ℝ³ × I`, satisfies
`i |log ε| u_t + Δu + ε⁻² (1 - |u|²) u = 0` there, and `∇u(·, t)` and `1 - |u(·, t)|²` belong to
`L²(ℝ³)` for every `t ∈ I`. -/
structure IsFiniteEnergySolution (ε T : ℝ) (u : ℝ³ → ℝ → ℂ) : Prop where
  smooth : ContDiffOn ℝ ∞ (Function.uncurry u) (univ ×ˢ Icc 0 T)
  equation : ∀ t ∈ Icc 0 T, ∀ x : ℝ³,
    |Real.log ε| • (Complex.I * derivWithin (u x) (Icc 0 T) t) + (Δ (u · t)) x
      + ((1 - ‖u x t‖ ^ 2) / ε ^ 2) • u x t = 0
  finite_energy : ∀ t ∈ Icc 0 T, MemLp (fderiv ℝ (u · t)) 2 ∧ MemLp (fun x ↦ 1 - ‖u x t‖ ^ 2) 2

/-- The phase gradient `P(f) = Im(f̄ ∇f) / |f|²`, with components `Im(f̄ ∂_{x_j}f) / |f|²`. -/
def phaseGradient (f : ℝ³ → ℂ) (x : ℝ³) : ℝ³ :=
  WithLp.toLp 2 fun j : Fin 3 ↦
    (conj (f x) * fderiv ℝ f x (EuclideanSpace.single j 1)).im / ‖f x‖ ^ 2

/-- The residual `S_ε(u) = i ε² |log ε| u_t + ε² Δu + (1 - |u|²) u`, with the one-sided time derivative at the
endpoints of `I = [0, T]`. -/
def gpResidual (ε T : ℝ) (u : ℝ³ → ℝ → ℂ) (x : ℝ³) (t : ℝ) : ℂ :=
  (ε ^ 2 * |Real.log ε|) • (Complex.I * derivWithin (u x) (Icc 0 T) t) + ε ^ 2 • (Δ (u · t)) x
    + (1 - ‖u x t‖ ^ 2) • u x t

/-- The residual is `ε²` times the left-hand side of the Gross–Pitaevskii equation. -/
theorem gpResidual_eq {ε : ℝ} (hε : ε ≠ 0) (T : ℝ) (u : ℝ³ → ℝ → ℂ) (x : ℝ³) (t : ℝ) :
    gpResidual ε T u x t =
      ε ^ 2 • (|Real.log ε| • (Complex.I * derivWithin (u x) (Icc 0 T) t) + (Δ (u · t)) x
        + ((1 - ‖u x t‖ ^ 2) / ε ^ 2) • u x t) := by
  rw [gpResidual, smul_add, smul_add, smul_smul, smul_smul,
    mul_div_cancel₀ (1 - ‖u x t‖ ^ 2) (pow_ne_zero 2 hε)]

/-- The Gross–Pitaevskii equation of `IsFiniteEnergySolution` holds at `(x, t)` exactly when the residual vanishes there. -/
theorem gpResidual_eq_zero_iff {ε : ℝ} (hε : ε ≠ 0) (T : ℝ) (u : ℝ³ → ℝ → ℂ) (x : ℝ³) (t : ℝ) :
    gpResidual ε T u x t = 0 ↔
      |Real.log ε| • (Complex.I * derivWithin (u x) (Icc 0 T) t) + (Δ (u · t)) x
        + ((1 - ‖u x t‖ ^ 2) / ε ^ 2) • u x t = 0 := by
  rw [gpResidual_eq hε, smul_eq_zero_iff_right (pow_ne_zero 2 hε)]

/-- If `f = R e^{iθ}` near `x`, with `R` and `θ` real and differentiable at `x` and `R(x) ≠ 0`, then the phase
gradient of `f` at `x` is `∇θ(x)`. -/
theorem phaseGradient_eq_gradient {f : ℝ³ → ℂ} {R θ : ℝ³ → ℝ} {x : ℝ³}
    (hf : f =ᶠ[𝓝 x] fun y ↦ (R y : ℂ) * Complex.exp (Complex.I * (θ y : ℂ)))
    (hR : DifferentiableAt ℝ R x) (hθ : DifferentiableAt ℝ θ x) (h0 : R x ≠ 0) :
    phaseGradient f x = gradient θ x := by
  have hR' : HasFDerivAt (fun y ↦ (R y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ R x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hR.hasFDerivAt
  have hθ' : HasFDerivAt (fun y ↦ (θ y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ θ x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hθ.hasFDerivAt
  have hd := (hR'.mul (hθ'.const_mul Complex.I).cexp).congr_of_eventuallyEq hf
  set z := Complex.exp (Complex.I * (θ x : ℂ)) with hz
  have hn : ‖z‖ = 1 := by rw [hz, mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  have hzz : conj z * z = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hn]; norm_num
  have hfx : f x = (R x : ℂ) * z := hf.self_of_nhds
  have hnf : ‖f x‖ ^ 2 = R x ^ 2 := by
    rw [hfx, norm_mul, hn, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ext j
  have hg : gradient θ x j = fderiv ℝ θ x (EuclideanSpace.single j 1) := by
    rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (y := fderiv ℝ θ x), real_inner_comm,
      EuclideanSpace.inner_single_left, map_one, one_mul]
    rfl
  rw [hg, phaseGradient, hd.fderiv]
  change (conj (f x) * _).im / ‖f x‖ ^ 2 = _
  rw [hnf, div_eq_iff (pow_ne_zero 2 h0), hfx]
  set a := fderiv ℝ R x (EuclideanSpace.single j 1)
  set b := fderiv ℝ θ x (EuclideanSpace.single j 1)
  rw [map_mul, Complex.conj_ofReal]
  change ((R x : ℂ) * conj z * ((R x : ℂ) * (z * (Complex.I * (b : ℂ))) + z * (a : ℂ))).im = _
  have e : (R x : ℂ) * conj z * ((R x : ℂ) * (z * (Complex.I * (b : ℂ))) + z * (a : ℂ)) =
      ((R x * a : ℝ) : ℂ) + ((b * R x ^ 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    linear_combination ((R x : ℂ) ^ 2 * Complex.I * b + R x * a) * hzz
  rw [e, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]

end GPFilament

end
