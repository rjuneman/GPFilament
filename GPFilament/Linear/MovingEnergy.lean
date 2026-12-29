/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.MovingBalance
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # The mass and work identities along the linearised equation -/

@[expose] public noncomputable section

open MeasureTheory Set Function InnerProductSpace
open scoped ContDiff ComplexConjugate Laplacian

namespace GPFilament.Moving

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e" => fun i : Fin 3 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ³)

theorem mass_time_deriv {T : ℝ} (hT : 0 < T) {h : ℝ³ → ℝ → ℂ} (hh : IsSlabSobolev T h)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun t ↦ ∫ x, ‖h x t‖^2) (∫ x, 2 * ⟪h x t,dt T h x t⟫_ℝ) (Icc 0 T) t := by
  have hdt := (slab_envelope hT (time_sobolev hT hh)).congr (fun x _ hs ↦ time_eq hT hh.1 hs x)
  apply hasDerivIntegral ((UniformBound.const 2).mulEnvelope ((slab_envelope hT hh).inner hdt)) _ _ ht
  · intro r hr
    rw [show (fun x ↦ ‖h x r‖^2) = fun x ↦ ⟪h x r,h x r⟫_ℝ from funext
      (fun x ↦ (real_inner_self_eq_norm_sq (h x r)).symm)]
    exact ((slab_envelope hT hh).inner (slab_envelope hT hh)).integrable hr
  · intro x r hr
    have H := time_deriv hT hh.1 hr x
    rw [time_eq hT hh.1 hr x] at H
    simpa only [real_inner_self_eq_norm_sq,real_inner_comm (dt T h x r),two_mul] using H.inner ℝ H

theorem mass_transport_zero {T : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ} {Y : ℝ³ → ℝ → ℝ³}
    {θ : ℝ³ → ℝ → ℝ} (H : IsMovingData T V Y θ) {t : ℝ} (ht : t ∈ Icc 0 T)
    {h : ℝ³ → ℂ} (hh : IsSobolevSmooth h) :
    Integrable (fun x ↦ ⟪h x,transport (Y · t) (θ · t) h x⟫_ℝ) ∧
      (∫ x, ⟪h x,transport (Y · t) (θ · t) h x⟫_ℝ) = 0 := by
  let p (x : ℝ³) := ⟪h x,h x⟫_ℝ
  have dh := hh.1.differentiable (by simp)
  have dp := dh.inner ℝ dh
  have hp := l1_inner (l2 hh) (l2 hh)
  have hy (i : Fin 3) : Differentiable ℝ (fun x ↦ Y x t i) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).differentiable.comp
      ((smooth_velocity H ht).differentiable (by simp))
  have hdp (i : Fin 3) (x : ℝ³) : dx i p x = 2 * ⟪h x,dx i h x⟫_ℝ := by
    change dx i (fun x ↦ ⟪h x,h x⟫_ℝ) x = _
    rw [dx_inner dh dh,real_inner_comm (dx i h x),two_mul]
  have hF (i : Fin 3) (x : ℝ³) : dx i (fun x ↦ Y x t i * p x) x =
      Y x t i * (2 * ⟪h x,dx i h x⟫_ℝ) + dx i (fun x ↦ Y x t i) x * p x := by
    rw [dx_mul (hy i) dp,hdp]
  have hFi (i : Fin 3) : Integrable (dx i (fun x ↦ Y x t i * p x)) := by
    rw [funext (hF i)]
    exact ((bounded_velocity H ht i).mulL1 ((l1_inner (l2 hh) (l2 (partial_sobolev hh i))).const_mul 2)).add
      ((bounded_dx_velocity hT H ht i i).mulL1 hp)
  have hzero (i : Fin 3) : ∫ x, dx i (fun x ↦ Y x t i * p x) x = 0 :=
    integral_partial_zero ((hy i).mul dp) i ((bounded_velocity H ht i).mulL1 hp) (hFi i)
  have he (x : ℝ³) : ⟪h x,transport (Y · t) (θ · t) h x⟫_ℝ =
      (1/2 : ℝ) * ∑ i, dx i (fun x ↦ Y x t i * p x) x := by
    simp only [hF]
    simp only [transport_eq_sum,transportWeight,div_eq_sum ((smooth_velocity H ht).differentiable (by simp)),
      p,Fin.sum_univ_three,real_inner_complex,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
    ring
  refine ⟨l1_inner (l2 hh) (transport_firstOrder hT H ht hh).value,?_⟩
  simp_rw [he]
  rw [integral_const_mul,integral_finsetSum _ (fun i _ ↦ hFi i)]
  simp [hzero]

private theorem potential_identity (v z : ℂ) :
    ((‖v‖^2 - 1 : ℝ) : ℂ) * z + ((2 * ⟪v,z⟫_ℝ : ℝ) : ℂ) * v =
      ((2 * ‖v‖^2 - 1 : ℝ) : ℂ) * z + v^2 * conj z := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  apply Complex.ext <;> simp only [real_inner_complex,Complex.add_re,Complex.add_im,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im,pow_two] <;> ring

theorem equation_moving {c T : ℝ} {V : ℝ³ → ℝ → ℂ} {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ}
    {F h : ℝ³ → ℝ → ℂ}
    (hs : IsSchrodingerSolution c T (fun x t ↦ 1 - 2 * ‖V x t‖^2) (fun x t ↦ -V x t^2) F h)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ³) :
    Complex.I * c * movingDeriv T Y θ h x t = movingOperator c (V · t) (Y · t) (θ · t) (h · t) x + F x t := by
  have he := hs x t ht
  have hcast : ((2 * ‖V x t‖^2 - 1 : ℝ) : ℂ) = -(1 - 2 * ‖V x t‖^2 : ℂ) := by
    push_cast
    ring
  have hv := potential_identity (V x t) (h x t)
  rw [hcast] at hv
  dsimp only [movingDeriv,movingOperator]
  linear_combination he - hv

theorem work_pair {c : ℝ} (hc : 0 < c) {a u f : ℂ} (h : Complex.I * c * u = a + f) :
    ⟪a,u⟫_ℝ = -(1/c) * ⟪a,Complex.I * f⟫_ℝ := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp [Complex.mul_re,Complex.mul_im] at hr hi
  simp only [real_inner_complex,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]
  field_simp
  linear_combination a.re * hi - a.im * hr

theorem mass_pair {c : ℝ} (hc : 0 < c) {a u f : ℂ} (h : Complex.I * c * u = a + f) (z : ℂ) :
    ⟪z,u⟫_ℝ = (1/c) * (⟪a,Complex.I * z⟫_ℝ + ⟪f,Complex.I * z⟫_ℝ) := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp [Complex.mul_re,Complex.mul_im] at hr hi
  simp only [real_inner_complex,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]
  field_simp
  linear_combination z.re * hi - z.im * hr

end GPFilament.Moving
