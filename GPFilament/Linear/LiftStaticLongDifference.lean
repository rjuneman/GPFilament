/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftStaticDirections
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import GPFilament.Linear.MovingCalculus

/-! # Conversion of the Cartesian longitudinal source to the quotient source -/

@[expose] public noncomputable section

open Filter
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.LiftStatic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem along_square_mul {X : E → E} {f g : E → ℂ} {x : E}
    (hX : ContDiffAt ℝ ∞ X x) (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    along X (along X (fun x ↦ f x * g x)) x =
      f x * along X (along X g) x + 2 * along X f x * along X g x +
        along X (along X f) x * g x := by
  have he : along X (fun x ↦ f x * g x) =ᶠ[nhds x]
      fun z ↦ f z * along X g z + along X f z * g z := by
    filter_upwards [(hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp),
      (hg.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)] with z hfz hgz
    exact along_mul (hfz.differentiableAt (by simp)) (hgz.differentiableAt (by simp))
  have hdf := hf.differentiableAt (by simp)
  have hdg := hg.differentiableAt (by simp)
  have hdf' := (along_smooth hX hf).differentiableAt (by simp)
  have hdg' := (along_smooth hX hg).differentiableAt (by simp)
  rw [show along X (along X (fun x ↦ f x * g x)) x =
      along X (fun z ↦ f z * along X g z + along X f z * g z) x from
    congrArg (fun A : E →L[ℝ] ℂ ↦ A (X x)) he.fderiv_eq]
  have hadd : along X (fun z ↦ f z * along X g z + along X f z * g z) x =
      along X (fun z ↦ f z * along X g z) x + along X (fun z ↦ along X f z * g z) x := by
    exact congrArg (fun A : E →L[ℝ] ℂ ↦ A (X x)) (fderiv_fun_add (hdf.mul hdg') (hdf'.mul hdg))
  rw [hadd,along_mul hdf hdg',along_mul hdf' hdg]
  ring

/-- The lower-order correction that replaces the Cartesian longitudinal square by its quotient square. -/
def longitudinalCorrection (X : E → E) (V f : E → ℂ) (p : E) : ℂ :=
  let q := fun p ↦ f p / V p
  show ℂ from -(along X (along X V) p) * q p -
    2 * Complex.I * ((along X V p / V p).im : ℂ) * V p * along X q p

theorem longitudinalCorrection_eq {X : E → E} {V f : E → ℂ} {p : E}
    (hX : ContDiffAt ℝ ∞ X p) (hV : ContDiffAt ℝ ∞ V p) (hf : ContDiffAt ℝ ∞ f p)
    (hn : V p ≠ 0) :
    let q := fun p ↦ f p / V p
    longitudinalCorrection X V f p =
      -along X (along X f) p + V p * (along X (along X q) p +
        2 * ((along X V p / V p).re : ℂ) * along X q p) := by
  intro q
  have hq : ContDiffAt ℝ ∞ q p := by
    change ContDiffAt ℝ ∞ (fun p ↦ f p / V p) p
    simp_rw [div_eq_mul_inv]
    exact hf.mul (hV.inv hn)
  have he : (fun p ↦ V p * q p) =ᶠ[nhds p] f := by
    filter_upwards [hV.continuousAt.eventually_ne hn] with z hz
    unfold q
    field_simp [hz]
  have he' : along X (fun p ↦ V p * q p) =ᶠ[nhds p] along X f := by
    filter_upwards [he.eventuallyEq_nhds] with z hz
    exact congrArg (fun A : E →L[ℝ] ℂ ↦ A (X z)) hz.fderiv_eq
  have hh : along X (along X (fun p ↦ V p * q p)) p = along X (along X f) p :=
    congrArg (fun A : E →L[ℝ] ℂ ↦ A (X p)) he'.fderiv_eq
  rw [← hh,along_square_mul hX hV hq]
  unfold longitudinalCorrection
  change _ - 2 * Complex.I * ((along X V p / V p).im : ℂ) * V p * along X q p = _
  have hx : ((along X V p / V p).re : ℂ) + Complex.I * ((along X V p / V p).im : ℂ) =
      along X V p / V p := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  have hV' : (((along X V p / V p).re : ℂ) + Complex.I * ((along X V p / V p).im : ℂ)) * V p =
      along X V p := by rw [hx]; field_simp
  linear_combination -2 * along X q p * hV'

theorem longitudinalCorrection_coeff {X : E → E} {V f : E → ℂ} {p : E} {a : E → ℝ}
    (hV : DifferentiableAt ℝ V p) (hf : DifferentiableAt ℝ f p)
    (ha : DifferentiableAt ℝ a p) (hn : V p ≠ 0) :
    longitudinalCorrection X V (fun p ↦ a p • f p) p =
      a p • longitudinalCorrection X V f p -
        (2 * Complex.I * ((along X V p / V p).im : ℂ) * ((along X a p : ℝ) : ℂ)) * f p := by
  let q := fun p ↦ f p / V p
  have hq : DifferentiableAt ℝ q p := by
    have hh := ((hasFDerivAt_inv hn).restrictScalars ℝ).comp p hV.hasFDerivAt
    change DifferentiableAt ℝ (fun p ↦ f p / V p) p
    simp_rw [div_eq_mul_inv]
    exact hf.mul hh.differentiableAt
  have he : (fun p ↦ (a p • f p) / V p) = (fun p ↦ a p • q p) := by
    funext p
    simp only [q,Complex.real_smul,div_eq_mul_inv]
    ring
  unfold longitudinalCorrection
  change -(along X (along X V) p) * ((a p • f p) / V p) -
    2 * Complex.I * ((along X V p / V p).im : ℂ) * V p * along X (fun p ↦ (a p • f p) / V p) p = _
  rw [congrFun he p,he,along_smul ha hq]
  have h : V p * q p = f p := by unfold q; field_simp
  simp only [Complex.real_smul]
  linear_combination -2 * Complex.I * ((along X V p / V p).im : ℂ) * ((along X a p : ℝ) : ℂ) * h

theorem along_norm_sq_of_ne {X : E → E} {V : E → ℂ} {p : E}
    (hV : DifferentiableAt ℝ V p) (hn : V p ≠ 0) :
    along X (fun p ↦ ‖V p‖ ^ 2) p =
      2 * ‖V p‖ ^ 2 * (along X V p / V p).re := by
  have he : (fun p ↦ ‖V p‖ ^ 2) = fun p ↦ ⟪V p,V p⟫_ℝ :=
    funext fun p ↦ (real_inner_self_eq_norm_sq _).symm
  rw [he,along_inner hV hV]
  have heq : (along X V p / V p).re = ⟪V p,along X V p⟫_ℝ / ‖V p‖ ^ 2 := by
    rw [Complex.div_re,Moving.real_inner_complex,Complex.normSq_eq_norm_sq]
    ring
  rw [heq]
  rw [real_inner_comm (along X V p) (V p)]
  field_simp [norm_ne_zero_iff.mpr hn]; ring

end GPFilament.LiftStatic

end
