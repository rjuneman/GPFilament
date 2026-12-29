/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.WaveResidualMetric
public import GPFilament.Approximation.WaveResidualAmplitude

@[expose] public noncomputable section

namespace GPFilament.WaveResidual

open ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {P : Type}

def frozenNormals (a : Direction → Family P) : Direction → Family P :=
  fun i v _ ↦ a i v 0

def normalGap (a : Direction → Family P) : Direction → Family P :=
  fun i v y ↦ a i v y - frozenNormals a i v y

def logJets (w : Family P) (u : Direction → Family P) : Direction → Family P :=
  fun i v y ↦ u i v y / w v y

def jetRe (f : Direction → Family P) : Direction → Family P :=
  fun i v y ↦ (f i v y).re

def jetIm (f : Direction → Family P) : Direction → Family P :=
  fun i v y ↦ (f i v y).im

theorem pairFlat_project (u w : Direction → Family P) (v : ℝ × P) (y : ℝ²)
    (hw : ∀ i, (w i v y).im = 0) :
    ((pairFlat u w v y).re : ℂ) = pairFlat (jetRe u) w v y ∧
      ((pairFlat u w v y).im : ℂ) = pairFlat (jetIm u) w v y := by
  constructor <;> apply Complex.ext <;>
    simp [pairFlat,jetRe,jetIm,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,hw]

theorem pairError_project (T : TubeCoefficients P) (u w : Direction → Family P)
    (v : ℝ × P) (y : ℝ²) (hw : ∀ i, (w i v y).im = 0) :
    ((pairError T u w v y).re : ℂ) = pairError T (jetRe u) w v y ∧
      ((pairError T u w v y).im : ℂ) = pairError T (jetIm u) w v y := by
  constructor <;> apply Complex.ext <;>
    simp [pairError,jetRe,jetIm,secondTail,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im,Complex.add_re,
      Complex.add_im,hw]

theorem pairMetric_project (T : TubeCoefficients P) (u w : Direction → Family P)
    (v : ℝ × P) (y : ℝ²) (hw : ∀ i, (w i v y).im = 0) :
    ((pairMetric T u w v y).re : ℂ) = pairMetric T (jetRe u) w v y ∧
      ((pairMetric T u w v y).im : ℂ) = pairMetric T (jetIm u) w v y := by
  have H := pairFlat_project u w v y hw
  have H' := pairError_project T u w v y hw
  simp only [pairMetric,Complex.add_re,Complex.add_im,Complex.ofReal_add,H.1,H.2,H'.1,H'.2,and_self]

/-- Subtracting the trace of the normal phase derivative leaves a normal
difference and the full coefficient error. -/
theorem exterior_gradient_split (T : TubeCoefficients P) (w : Family P)
    (u μ a : Direction → Family P) (v : ℝ × P) (y : ℝ²) :
    pairMetric T u a v y / w v y + pairMetric T μ a v y -
        pairFlat u (frozenNormals a) v y / w v y =
      pairMetric T μ a v y +
        pairError T (logJets w u) a v y + pairFlat (logJets w u) (normalGap a) v y := by
  simp only [pairMetric,add_div,pairFlat_div_left,pairError_div_left]
  rw [← show _ = pairFlat (logJets w u) (normalGap a) v y from
    pairFlat_sub_right _ _ _ _ _]
  unfold logJets
  ring

/-- Before dividing by the vortex, the spatial terms can be split using the
regular core correction. -/
theorem core_gradient_split (T : TubeCoefficients P) (h : Family P)
    (w u μ a b : Direction → Family P) (v : ℝ × P) (y : ℝ²) :
    let l : Direction → Family P := fun i v y ↦ Complex.I * a i v y - b i v y
    pairMetric T (fun i v y ↦ w i v y + u i v y) l v y +
        h v y * pairMetric T μ l v y - Complex.I * pairFlat w (frozenNormals a) v y =
      Complex.I * (pairError T w a v y + pairFlat w (normalGap a) v y) -
        pairMetric T w b v y + pairMetric T u l v y + h v y * pairMetric T μ l v y := by
  dsimp only
  simp only [pairMetric,pairError,pairFlat,secondTail,normalGap,Fin.sum_univ_two]
  ring

/-- The core amplitude term uses the corrected vortex. Subtracting the
leading term with the original vortex leaves one product with the cutoff correction. -/
theorem core_radial_split (h W : ℂ) (r₁ r₂ r : ℝ) :
    Complex.I*h*(r₁+Complex.I*(r₂ : ℂ))-Complex.I*W*(Complex.I*(r : ℂ)) =
      Complex.I*h*(r₁+Complex.I*((r₂-r : ℝ) : ℂ))+
        Complex.I*(h-W)*(Complex.I*(r : ℂ)) := by
  push_cast
  ring

/-- Once the exterior cancellation has been applied, subtracting both
leading terms leaves the spatial difference and the amplitude remainder. -/
theorem exterior_leading_split (T : TubeCoefficients P) (W : Family P)
    (w μ a : Direction → Family P) (v : ℝ × P) (y : ℝ²)
    (ε q wSq H τ τ₀ r₁ r₂ : ℝ) :
    let b := (H+√2*ε*τ)/2
    let o := pairMetric T w a v y / W v y + pairMetric T μ a v y
    let δ := pairMetric T μ a v y + pairError T (logJets W w) a v y +
      pairFlat (logJets W w) (normalGap a) v y
    W v y ≠ 0 →
    Complex.I*W v y*((o.re+r₁ : ℝ) + Complex.I*(↑(o.im-2*(q-1)*b+r₂))) -
      (Complex.I*pairFlat w (frozenNormals a) v y +
        Complex.I*W v y*(Complex.I*(↑(√2*ε*τ₀*(1-wSq))))) =
      Complex.I*W v y*((δ.re+r₁ : ℝ) +
        Complex.I*(↑(δ.im+amplitudeRemainder ε q wSq H b τ τ₀+r₂))) := by
  dsimp only
  intro hn
  rw [← exterior_gradient_split]
  rw [Complex.sub_re,Complex.sub_im]
  have h := amplitude_remainder_eq ε q wSq H τ τ₀
  have he : (((-2*(q-1)*((H+√2*ε*τ)/2)-√2*ε*τ₀*(1-wSq) : ℝ)) : ℂ) =
    (amplitudeRemainder ε q wSq H ((H+√2*ε*τ)/2) τ τ₀ : ℂ) := congrArg Complex.ofReal h
  have hdiv :
      ((pairFlat w (frozenNormals a) v y / W v y).re : ℂ) +
        Complex.I*((pairFlat w (frozenNormals a) v y / W v y).im : ℂ) =
      pairFlat w (frozenNormals a) v y / W v y := by
    simpa [mul_comm] using Complex.re_add_im (pairFlat w (frozenNormals a) v y / W v y)
  have he' := congrArg (fun z : ℂ ↦ Complex.I*W v y*(Complex.I*z)) he
  have hdiv' := congrArg (fun z : ℂ ↦ Complex.I*W v y*z) hdiv
  rw [show Complex.I*W v y*(pairFlat w (frozenNormals a) v y / W v y) =
      Complex.I*pairFlat w (frozenNormals a) v y by field_simp [hn]] at hdiv'
  push_cast at he' ⊢
  linear_combination hdiv' + he'

end GPFilament.WaveResidual
