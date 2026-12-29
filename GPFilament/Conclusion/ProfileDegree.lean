/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Conclusion.ProfileComparison
public import GPFilament.Geometry.Degree

@[expose] public noncomputable section

open Set Metric Filter
open scoped ContDiff InnerProductSpace Matrix Topology ComplexConjugate

namespace GPFilament.TrueProfile

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

def rotation (β : ℝ) : ℂ := Complex.exp (Complex.I * (β : ℂ))

theorem norm_rotation (β : ℝ) : ‖rotation β‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal β

theorem rotation_cancel (β : ℝ) : rotation β * rotation (-β) = 1 := by
  rw [rotation,rotation,← Complex.exp_add]
  simp

def firstOrder (f : ℝ² → ℂ) (y : ℝ²) : ℝ := ‖f y‖ + ‖fderiv ℝ f y‖

theorem firstOrder_add {f g : ℝ² → ℂ} {y : ℝ²}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
    firstOrder (fun z ↦ f z + g z) y ≤ firstOrder f y + firstOrder g y := by
  unfold firstOrder
  rw [show fderiv ℝ (fun z ↦ f z + g z) y = _ from (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv]
  linarith only [norm_add_le (f y) (g y),norm_add_le (fderiv ℝ f y) (fderiv ℝ g y)]

theorem firstOrder_rotation {f : ℝ² → ℂ} {y : ℝ²} (hf : DifferentiableAt ℝ f y) (β : ℝ) :
    firstOrder (fun z ↦ rotation β * f z) y = firstOrder f y := by
  simp only [firstOrder,norm_mul,fderiv_const_mul hf,norm_smul,norm_rotation,one_mul]

def detIndicator (A : ℝ² →L[ℝ] ℂ) : ℝ :=
  (conj (A (EuclideanSpace.single 0 1)) * A (EuclideanSpace.single 1 1)).im

theorem detIndicator_smul (k : ℂ) (A : ℝ² →L[ℝ] ℂ) :
    detIndicator (k • A) = Complex.normSq k * detIndicator A := by
  let a := A (EuclideanSpace.single 0 1)
  let b := A (EuclideanSpace.single 1 1)
  change (conj (k*a) * (k*b)).im = Complex.normSq k * (conj a*b).im
  simp only [Complex.normSq_apply,Complex.mul_im,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem degree_radius {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ r > 0, ∀ {ε β : ℝ} {f : ℝ² → ℂ}, 0 < ε → ContDiff ℝ ∞ f → f 0 = 0 →
      firstOrder (fun y ↦ f (ε • y) - rotation β * vortex w y) 0 < r →
      HasDegreeOneZero f := by
  obtain ⟨α,hα,_,hW⟩ := hw.exists_hasFDerivAt_zero
  let A₀ := α • planeToComplex
  have hp : 0 < detIndicator A₀ := by
    have h0 : A₀ (EuclideanSpace.single 0 1) = (α : ℂ) := by
      simp [A₀,planeToComplex_apply,Complex.real_smul]
    have h1 : A₀ (EuclideanSpace.single 1 1) = (α : ℂ)*Complex.I := by
      simp [A₀,planeToComplex_apply,Complex.real_smul]
    simp only [detIndicator,h0,h1,Complex.conj_ofReal,Complex.mul_im,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
    simp [hα]
  have hc : Continuous detIndicator := by unfold detIndicator; fun_prop
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp
    (hc.continuousAt.eventually (lt_mem_nhds hp))
  refine ⟨r,hr,?_⟩
  intro ε β f hε hf h0 hcore
  let k := rotation (-β)
  let A := fderiv ℝ f 0
  let g (y : ℝ²) := k * f (ε • y)
  have hk : k * rotation β = 1 := by simpa [k,mul_comm] using rotation_cancel β
  have hf' := hf.differentiable (by simp) (0 : ℝ²)
  have hD : HasFDerivAt g ((k*(ε:ℂ)) • A) 0 := by
    have he : HasFDerivAt (fun y : ℝ² ↦ ε • y)
        (ε • ContinuousLinearMap.id ℝ ℝ²) 0 :=
      (ε • ContinuousLinearMap.id ℝ ℝ²).hasFDerivAt
    have H₀ : HasFDerivAt f A (ε • (0:ℝ²)) := by simpa only [smul_zero] using hf'.hasFDerivAt
    have H := H₀.comp 0 he
    have H' := H.const_mul k
    have He : (k • A.comp (ε • ContinuousLinearMap.id ℝ ℝ²)) = (k*(ε:ℂ)) • A := by
      apply ContinuousLinearMap.ext
      intro y
      change k * A (ε • y) = (k * (ε:ℂ)) * A y
      rw [map_smul,Complex.real_smul,mul_assoc]
    exact He ▸ (show HasFDerivAt g (k • A.comp (ε • ContinuousLinearMap.id ℝ ℝ²)) 0 from H')
  have hnorm : ‖fderiv ℝ g 0 - A₀‖ < r := by
    have heq : (fun y ↦ g y - vortex w y) =
        fun y ↦ rotation (-β) * (f (ε • y) - rotation β * vortex w y) := by
      funext y
      change k * f (ε • y) - vortex w y = k * (f (ε • y) - rotation β * vortex w y)
      rw [mul_sub,← mul_assoc,hk,one_mul]
    have hd : DifferentiableAt ℝ (fun y ↦ f (ε • y) - rotation β * vortex w y) 0 :=
      ((hf.differentiable (by simp) _).comp 0 (differentiableAt_id.const_smul ε)).sub
        (hW.differentiableAt.const_mul _)
    have H : firstOrder (fun y ↦ g y - vortex w y) 0 < r := by
      rw [heq,firstOrder_rotation hd]
      exact hcore
    rw [firstOrder,show fderiv ℝ (fun y ↦ g y - vortex w y) 0 = _ from (hD.sub hW).fderiv] at H
    rw [hD.fderiv]
    linarith only [H,norm_nonneg (g 0 - vortex w 0)]
  have HD := hball (show fderiv ℝ g 0 ∈ ball A₀ r by simpa only [mem_ball,dist_eq_norm] using hnorm)
  change 0 < detIndicator (fderiv ℝ g 0) at HD
  rw [hD.fderiv,detIndicator_smul] at HD
  exact positive_local_degree h0 (Eventually.of_forall (fun _ ↦ hf.continuous.continuousAt))
    hf'.hasFDerivAt ((pos_of_mul_pos_right HD (Complex.normSq_nonneg _)))

end GPFilament.TrueProfile
