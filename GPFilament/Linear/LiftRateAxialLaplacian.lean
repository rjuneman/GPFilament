/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateAxialResidual
public import GPFilament.Linear.LiftStaticLaplacianAlgebra
public import GPFilament.Linear.LiftStaticDirections
public import GPFilament.Linear.LiftStaticTubeOperator
import GPFilament.Linear.LiftStaticRadialDirections
import GPFilament.Linear.LiftStaticLongSource
public import GPFilament.Linear.LiftStaticGeometryBounds
import GPFilament.Linear.LiftStaticTangentSquare
import GPFilament.Linear.RegionalGeometry
import GPFilament.Linear.LiftGramExterior
import GPFilament.Linear.LiftTube
import GPFilament.Linear.LiftRateRemainderTangential

/-! # The real-coordinate identity for the phase part of the tube Laplacian -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Laplacian Topology

namespace GPFilament.LiftRate

open LiftStatic LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²
local notation "en" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1:ℝ) : ℝ²)

section PhaseProduct

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X : E → E} {f : E → ℂ} {φ : E → ℝ} {x : E}

private theorem along_phase_exponential (hφ : DifferentiableAt ℝ φ x) :
    along X (fun p ↦ Complex.exp (Complex.I*(φ p:ℂ))) x =
      Complex.exp (Complex.I*(φ x:ℂ))*(Complex.I*((along X φ x : ℝ) : ℂ)) := by
  have h := (Complex.I • Complex.ofRealCLM).hasFDerivAt.comp x hφ.hasFDerivAt
  change HasFDerivAt (fun p ↦ Complex.I*(φ p:ℂ)) _ x at h
  have H := ((Complex.hasDerivAt_exp (Complex.I*(φ x:ℂ))).hasFDerivAt.restrictScalars ℝ).comp x h
  change HasFDerivAt (fun p ↦ Complex.exp (Complex.I*(φ p:ℂ))) _ x at H
  unfold along
  rw [H.fderiv]
  change (Complex.I*((fderiv ℝ φ x (X x) : ℝ) : ℂ))*Complex.exp (Complex.I*(φ x:ℂ)) = _
  exact mul_comm _ _

private theorem phase_exponential_smooth (hφ : ContDiffAt ℝ ∞ φ x) :
    ContDiffAt ℝ ∞ (fun p ↦ Complex.exp (Complex.I*(φ p:ℂ))) x :=
  Complex.contDiff_exp.contDiffAt.comp x (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp x hφ))

theorem along_phase_product (hφ : DifferentiableAt ℝ φ x) (hf : DifferentiableAt ℝ f x) :
    along X (fun p ↦ Complex.exp (Complex.I*(φ p:ℂ))*f p) x =
      Complex.exp (Complex.I*(φ x:ℂ))*(along X f x+Complex.I*((along X φ x : ℝ) : ℂ)*f x) := by
  have h := (Complex.I • Complex.ofRealCLM).hasFDerivAt.comp x hφ.hasFDerivAt
  change HasFDerivAt (fun p ↦ Complex.I*(φ p:ℂ)) _ x at h
  have H := ((Complex.hasDerivAt_exp (Complex.I*(φ x:ℂ))).hasFDerivAt.restrictScalars ℝ).comp x h
  change HasFDerivAt (fun p ↦ Complex.exp (Complex.I*(φ p:ℂ))) _ x at H
  rw [along_mul H.differentiableAt hf,along_phase_exponential hφ]
  ring

theorem along_square_phase_product (hX : ContDiffAt ℝ ∞ X x) (hφ : ContDiffAt ℝ ∞ φ x)
    (hf : ContDiffAt ℝ ∞ f x) :
    along X (along X (fun p ↦ Complex.exp (Complex.I*(φ p:ℂ))*f p)) x =
      Complex.exp (Complex.I*(φ x:ℂ))*(along X (along X f) x +
        2*Complex.I*((along X φ x : ℝ) : ℂ)*along X f x +
        (Complex.I*((along X (along X φ) x : ℝ) : ℂ)-((along X φ x : ℝ) : ℂ)^2)*f x) := by
  let g (p : E) := along X f p+Complex.I*((along X φ p : ℝ) : ℂ)*f p
  have hG : ContDiffAt ℝ ∞ g x := (along_smooth hX hf).add
    ((contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp x (along_smooth hX hφ))).mul hf)
  have he : along X (fun p ↦ Complex.exp (Complex.I*(φ p:ℂ))*f p) =ᶠ[𝓝 x]
      fun p ↦ Complex.exp (Complex.I*(φ p:ℂ))*g p := by
    filter_upwards [(hφ.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp),
      (hf.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)] with p hp hp'
    exact along_phase_product (hp.differentiableAt (by simp)) (hp'.differentiableAt (by simp))
  have hD (u v : E → ℂ) (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
      along X (fun p ↦ u p+v p) x = along X u x+along X v x := by
    unfold along
    rw [fderiv_fun_add hu hv]
    rfl
  have hOf : along X (fun p ↦ ((along X φ p : ℝ) : ℂ)) x = ((along X (along X φ) x : ℝ) : ℂ) := by
    unfold along
    have H := Complex.ofRealCLM.hasFDerivAt.comp x ((along_smooth hX hφ).differentiableAt (by simp)).hasFDerivAt
    change HasFDerivAt (fun p ↦ (fderiv ℝ φ p (X p):ℂ)) _ x at H
    rw [H.fderiv]
    rfl
  have hCL (v : E → ℂ) (hv : DifferentiableAt ℝ v x) :
      along X (fun p ↦ Complex.I*v p) x = Complex.I*along X v x := by
    rw [along_mul (differentiableAt_const Complex.I) hv]
    simp [along]
  have hg : along X g x = along X (along X f) x+
      (Complex.I*((along X φ x : ℝ) : ℂ)*along X f x+Complex.I*((along X (along X φ) x : ℝ) : ℂ)*f x) := by
    unfold g
    have hd : DifferentiableAt ℝ (fun p ↦ ((along X φ p : ℝ):ℂ)) x :=
      (Complex.ofRealCLM.contDiff.contDiffAt.comp x (along_smooth hX hφ)).differentiableAt (by simp)
    have he : DifferentiableAt ℝ (fun p ↦ Complex.I*((along X φ p : ℝ):ℂ)) x :=
      (differentiableAt_const Complex.I).mul hd
    rw [hD (along X f) (fun p ↦ Complex.I*((along X φ p : ℝ):ℂ)*f p)
      ((along_smooth hX hf).differentiableAt (by simp)) (he.mul (hf.differentiableAt (by simp))),
      along_mul he (hf.differentiableAt (by simp)),hCL _ hd,hOf]
  have he' : along X (along X (fun p ↦ Complex.exp (Complex.I*(φ p:ℂ))*f p)) x =
      along X (fun p ↦ Complex.exp (Complex.I*(φ p:ℂ))*g p) x :=
    congrArg (fun L : E →L[ℝ] ℂ ↦ L (X x)) he.fderiv_eq
  rw [he']
  rw [along_phase_product (hφ.differentiableAt (by simp)) (hG.differentiableAt (by simp)),hg]
  unfold g
  ring_nf
  rw [Complex.I_sq]
  ring

end PhaseProduct

/-- The tube Laplacian divided by the background, in the regular-phase gauge. -/
theorem imaginary_tubeLaplacian_phase_eq {B : FilamentData} {t : ℝ} {f : Q → ℂ} {φ : Q → ℝ} {p : Q}
    (hφ : ContDiffAt ℝ ∞ φ p) (hf : ContDiffAt ℝ ∞ f p) (hV : f p ≠ 0)
    (hT : ContDiffAt ℝ ∞ (tangentDirection B t) p) :
    let g (p : Q) := Complex.exp (Complex.I*(φ p:ℂ))*f p
    let T := tangentDirection B t
    let N := fun i : Fin 2 ↦ vertical (en i)
    (tubeLaplacian B t g p/g p).im =
      (tubeLaplacian B t f p/f p).im + tubeLaplacian B t φ p +
        2*((∑ i : Fin 2, along (N i) φ p * (along (N i) f p/f p).re) +
          along T φ p*(along T f p/f p).re) := by
  intro g T N
  have he := Complex.exp_ne_zero (Complex.I*(φ p:ℂ))
  have hsq (X : Q → Q) (hX : ContDiffAt ℝ ∞ X p) :
      along X (along X g) p/g p = along X (along X f) p/f p +
        2*Complex.I*((along X φ p : ℝ) : ℂ)*(along X f p/f p) +
        (Complex.I*((along X (along X φ) p : ℝ) : ℂ)-((along X φ p : ℝ) : ℂ)^2) := by
    dsimp only [g]
    rw [along_square_phase_product hX hφ hf]
    field_simp [he,hV]
  have hfirst (X : Q → Q) : along X g p/g p = along X f p/f p+Complex.I*((along X φ p : ℝ) : ℂ) := by
    dsimp only [g]
    rw [along_phase_product (hφ.differentiableAt (by simp)) (hf.differentiableAt (by simp))]
    field_simp [he,hV]
  unfold tubeLaplacian
  rw [add_div,add_div,Finset.sum_div,add_div,add_div,Finset.sum_div]
  rw [hfirst (curvatureDirection B t),hsq _ hT]
  simp only [Fin.sum_univ_two]
  rw [hsq (vertical (en 0)) contDiffAt_const,hsq (vertical (en 1)) contDiffAt_const]
  have hr₂ : (2:ℂ).re = 2 := by norm_num
  have hi₂ : (2:ℂ).im = 0 := by norm_num
  simp only [T,N,Complex.add_im,Complex.sub_im,Complex.mul_im,Complex.mul_re,Complex.I_re,Complex.I_im,
    Complex.ofReal_im,Complex.ofReal_re,pow_two,hr₂,hi₂,zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero,sub_zero]
  ring

/-- The first-axial coefficient and the terms containing normal derivatives in the phase equation. -/
def phaseAxialLower (B : FilamentData) (t : ℝ) (f : Q → ℂ) (φ : Q → ℝ) (p : Q) : ℝ × ℝ :=
  let g := inverseMetric B t
  let X := horizontal (B.e₁ · t) (B.e₂ · t)
  let α := frameConnection (B.e₁ · t) (B.e₂ · t)
  let b := g p * along X g p + 2*g p^2*(along X f p/f p).re
  let e := (tubeLaplacian B t f p/f p).im +
    (∑ i : Fin 2, (along (vertical (en i)) (along (vertical (en i)) φ) p +
      2*along (vertical (en i)) φ p*(along (vertical (en i)) f p/f p).re)) +
    along (curvatureDirection B t) φ p +
    g p^2*(-(2*α p.1)*along axialDirection (along angularDirection φ) p
      +α p.1^2*along angularDirection (along angularDirection φ) p
      -deriv α p.1*along angularDirection φ p) -
    b*α p.1*along angularDirection φ p
  (b,e)

/-- The isolated pure axial second derivative in the imaginary equation for the physical field. -/
theorem imaginary_laplacian_axial_eq {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (hw : IsVortexProfile w) (hd : B.d ≤ 1) (hm : B.ε^(3/4:ℝ) ≤ 1/2)
    (s : ℝ) {y : ℝ²} (hr : B.r₁ ≤ ‖y‖) (hy : y ∈ ball 0 B.R) :
    let p : Q := (s,y)
    let x := B.point t s y
    let f (z : Q) := B.v z.1 z.2 t
    let φ (z : Q) := B.Θ z.1 z.2 t
    let D := phaseAxialLower B t f φ p
    ((Δ (B.V · t)) x / B.V x t).im =
      inverseMetric B t p^2 * iteratedDeriv 2 (fun u ↦ B.Θ u y t) s +
        D.1 * deriv (fun u ↦ B.Θ u y t) s+D.2 := by
  intro p x f φ D
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have hR : B.R < Regional.radius B := by
    have h := LiftGeometry.radius_pos H.toIsMovingTube
    rw [Regional.radius,LiftGeometry.radius_eq]
    linarith
  have hp : ‖p.2‖ < Regional.radius B := (mem_ball_zero_iff.mp hy).trans hR
  have hp' : p ∈ Regional.U B := ⟨mem_univ _,mem_ball_zero_iff.mpr hp⟩
  have hU : IsOpen (Regional.U B) := isOpen_univ.prod isOpen_ball
  have hΦ := (Hs.smooth.1 p hp').contDiffAt (hU.mem_nhds hp')
  have hf := (Hs.smooth.2 p hp').contDiffAt (hU.mem_nhds hp')
  have hT := (smoothTangentDirection_smooth Hs).contDiffAt.congr_of_eventuallyEq
    (tangentDirection_eq_nhds Hs hp).symm
  let g (z : Q) := Complex.exp (Complex.I*(φ z:ℂ))*f z
  have he : (B.V · t) ∘ uncurry (B.point t) =ᶠ[𝓝 p] g := by
    filter_upwards [hU.mem_nhds hp'] with z hz
    exact Hs.field z.1 z.2 hz.2
  have hV : f p ≠ 0 := by
    intro hn
    have hV := (remainder_outer_V hw H hd hm s hr hy).1
    apply hV
    change ((B.V · t) ∘ uncurry (B.point t)) p = 0
    simp only [he.eq_of_nhds,g,hn,mul_zero]
  have hL := tubeLaplacian_eq Hs hp (Regional.slice_smooth Hs)
  change (Δ (B.V · t)) x = _ at hL
  rw [hL,tubeLaplacian_congr he]
  change (tubeLaplacian B t g p / ((B.V · t) ∘ uncurry (B.point t)) p).im = _
  rw [he.eq_of_nhds,imaginary_tubeLaplacian_phase_eq hΦ hf hV hT]
  have hΦ₂ := tangent_square_expand Hs hp.le hΦ
  have hΦ₁ := horizontal_square_expand Hs hΦ
  have htφ : along (tangentDirection B t) φ p =
      inverseMetric B t p*along (horizontal (B.e₁ · t) (B.e₂ · t)) φ p := by
    unfold tangentDirection inverseMetric
    rw [along_smul_dir]
    rfl
  have htV : along (tangentDirection B t) f p =
      (inverseMetric B t p:ℂ)*along (horizontal (B.e₁ · t) (B.e₂ · t)) f p := by
    unfold tangentDirection inverseMetric
    rw [along_smul_dir,Complex.real_smul]
  have hAx : along axialDirection φ p = deriv (fun u ↦ B.Θ u y t) s :=
    along_axialDirection_eq (hΦ.differentiableAt (by simp))
  have hAx₂ : along axialDirection (along axialDirection φ) p = iteratedDeriv 2 (fun u ↦ B.Θ u y t) s :=
    along_axialDirection_two_eq (hΦ.of_le (by simp))
  unfold D phaseAxialLower tubeLaplacian
  rw [hΦ₂,hΦ₁,htφ,htV,mul_div_assoc,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Fin.sum_univ_two,smul_eq_mul]
  rw [show (along (horizontal (B.e₁ · t) (B.e₂ · t)) φ p) =
    along axialDirection φ p-frameConnection (B.e₁ · t) (B.e₂ · t) s*along angularDirection φ p by
      rw [horizontal_eq_axial_angular,along_sub_dir,along_smul_dir]; rfl,hAx,hAx₂]
  have hgEq : inverseMetric B t = fun q ↦ (Regional.lam B t*tubeMetric B t q)⁻¹ := rfl
  rw [hgEq]
  simp only [p,φ,f,add_div,Complex.add_im]
  ring

end GPFilament.LiftRate

end
