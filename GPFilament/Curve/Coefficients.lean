/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.Loop
public import GPFilament.Curve.FieldKernel
public import GPFilament.Curve.ChartPrimitive
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # The six coefficients of the linearized normal integrand -/

@[expose] public section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace Interval Matrix

set_option autoImplicit false

noncomputable section

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace NormalKernel

open _root_.GPFilament.Field

/-- A normal frame as a linear map from its two components to the ambient space. -/
def columns (e₁ e₂ : ℝ³) : ℝ² →L[ℝ] ℝ³ :=
  (show ℝ² →ₗ[ℝ] ℝ³ from
    { toFun := fun a => a 0 • e₁ + a 1 • e₂
      map_add' := fun a b => by simp [add_smul]; abel
      map_smul' := fun r a => by simp [smul_add, smul_smul] }).toContinuousLinearMap

theorem columns_apply (e₁ e₂ : ℝ³) (a : ℝ²) : columns e₁ e₂ a = a 0 • e₁ + a 1 • e₂ := rfl

/-- The two ambient scalar products with the normal frame. -/
def readComponents (e₁ e₂ : ℝ³) : ℝ³ →L[ℝ] ℝ² :=
  (show ℝ³ →ₗ[ℝ] ℝ² from
    { toFun := fun v => !₂[⟪v, e₁⟫_ℝ, ⟪v, e₂⟫_ℝ]
      map_add' := fun v w => by
        ext i
        fin_cases i <;> simp [inner_add_left]
      map_smul' := fun r v => by
        ext i
        fin_cases i <;> simp [real_inner_smul_left] }).toContinuousLinearMap

theorem readComponents_apply (e₁ e₂ v : ℝ³) :
    readComponents e₁ e₂ v = !₂[⟪v, e₁⟫_ℝ, ⟪v, e₂⟫_ℝ] := rfl

/-- Positive quarter turn on the real normal components. -/
def rotR : ℝ² →L[ℝ] ℝ² := (Matrix.toEuclideanLin !![0, -1; 1, 0]).toContinuousLinearMap

theorem rotR_apply (v : ℝ²) : rotR v = !₂[-v 1, v 0] := by
  ext i
  change ((!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v.ofLp) i = _
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem rotR_sq (v : ℝ²) : rotR (rotR v) = -v := by
  rw [rotR_apply (rotR v), rotR_apply v]
  ext i
  fin_cases i <;> simp

/-- Rotation of the two normal components by an angle. -/
def rotate (θ : ℝ) : ℝ² →L[ℝ] ℝ² :=
  Real.cos θ • ContinuousLinearMap.id ℝ ℝ² + Real.sin θ • rotR

theorem rotate_apply (θ : ℝ) (v : ℝ²) :
    rotate θ v = Real.cos θ • v + Real.sin θ • rotR v := rfl

theorem rotate_zero (v : ℝ²) : rotate 0 v = v := by simp [rotate_apply]

theorem rotate_inverse (θ : ℝ) (v : ℝ²) : rotate (-θ) (rotate θ v) = v := by
  simp only [rotate_apply, Real.cos_neg, Real.sin_neg, map_add, map_smul,
    rotR_sq, smul_add, smul_smul]
  match_scalars <;> nlinarith only [Real.sin_sq_add_cos_sq θ]

theorem hasDerivAt_rotate (a s x : ℝ) (v : ℝ²) :
    HasDerivAt (fun t => rotate (a * (t - s)) v) (a • rotR (rotate (a * (x - s)) v)) x := by
  let θ := a * (x - s)
  have hl : HasDerivAt (fun t => a * (t - s)) a x := by
    simpa using ((hasDerivAt_id x).sub_const s).const_mul a
  have hd : HasDerivAt (fun t => rotate (a * (t - s)) v)
      ((-Real.sin θ * a) • v + (Real.cos θ * a) • rotR v) x :=
    (((Real.hasDerivAt_cos θ).comp x hl).smul_const v).add
      (((Real.hasDerivAt_sin θ).comp x hl).smul_const (rotR v))
  convert hd using 1
  simp only [rotate_apply, map_add, map_smul, rotR_sq, smul_add, smul_smul]
  module

/-- The derivative of the components in a frame of connection `a`. -/
def covariantDeriv (a : ℝ) (y : ℝ → ℝ²) (s : ℝ) : ℝ² := deriv y s + a • rotR (y s)

section Framed

variable {L lam a : ℝ} {Γ e₁ e₂ : ℝ → ℝ³}

theorem readComponents_tangent (F : IsFramedCurve lam Γ e₁ e₂) (s : ℝ) :
    readComponents (e₁ s) (e₂ s) (framedTangent lam Γ s) = 0 := by
  rw [readComponents_apply, F.inner_tangent_fst, F.inner_tangent_snd]
  ext i
  fin_cases i <;> rfl

theorem readComponents_columns (F : IsFramedCurve lam Γ e₁ e₂) (s : ℝ) (v : ℝ²) :
    readComponents (e₁ s) (e₂ s) (columns (e₁ s) (e₂ s) v) = v := by
  rw [readComponents_apply, columns_apply, (F.normal_coeffs s v).2.1, (F.normal_coeffs s v).2.2]
  ext i
  fin_cases i <;> rfl

private theorem cross_cross_eq (u v w : ℝ³) :
    cross (cross u v) w = ⟪u, w⟫_ℝ • v - ⟪v, w⟫_ℝ • u := by
  apply WithLp.ofLp_injective
  simpa only [cross_apply, WithLp.ofLp_toLp, WithLp.ofLp_sub, WithLp.ofLp_smul,
    PiLp.inner_apply, Real.inner_apply, dotProduct, mul_comm] using
    cross_cross_eq_smul_sub_smul u.ofLp v.ofLp w.ofLp

theorem cross_tangent_columns (F : IsFramedCurve lam Γ e₁ e₂) (s : ℝ) (v : ℝ²) :
    cross (framedTangent lam Γ s) (columns (e₁ s) (e₂ s) v) = columns (e₁ s) (e₂ s) (rotR v) := by
  have ht : cross (e₁ s) (e₂ s) = framedTangent lam Γ s := F.cross_eq s
  rw [columns_apply, map_add, map_smul, map_smul, ← ht,
    cross_cross_eq, cross_cross_eq, rotR_apply, columns_apply]
  have h₁ := (F.orthonormal s).norm_eq_one 0
  have h₂ := (F.orthonormal s).norm_eq_one 1
  have h₁₂ := (F.orthonormal s).inner_eq_zero (i := 0) (j := 1) (by decide)
  change ‖e₁ s‖ = 1 at h₁
  change ‖e₂ s‖ = 1 at h₂
  change ⟪e₁ s, e₂ s⟫_ℝ = 0 at h₁₂
  have h₂₁ := (real_inner_comm (e₁ s) (e₂ s)).trans h₁₂
  simp only [real_inner_self_eq_norm_sq, h₁, h₂, h₁₂, h₂₁, one_pow, one_smul,
    zero_smul, sub_zero, zero_sub, smul_neg, Matrix.cons_val_zero, Matrix.cons_val_one]
  module

theorem cross_columns (F : IsFramedCurve lam Γ e₁ e₂) (s : ℝ) (u v : ℝ²) :
    cross (columns (e₁ s) (e₂ s) u) (columns (e₁ s) (e₂ s) v) =
      (u 0 * v 1 - u 1 * v 0) • framedTangent lam Γ s := by
  have had (A B : ℝ³ →L[ℝ] ℝ³) (c : ℝ³) : (A + B) c = A c + B c := rfl
  have hsm (r : ℝ) (A : ℝ³ →L[ℝ] ℝ³) (c : ℝ³) : (r • A) c = r • A c := rfl
  have ht : cross (e₁ s) (e₂ s) = framedTangent lam Γ s := F.cross_eq s
  simp only [columns_apply, map_add, map_smul, had, hsm, cross_self,
    cross_flip (e₂ s) (e₁ s), ht, smul_neg, smul_smul, smul_zero, zero_add, add_zero]
  module

theorem hasDerivAt_framedTangent (F : IsFramedCurve lam Γ e₁ e₂) (s : ℝ) :
    HasDerivAt (framedTangent lam Γ)
      (lam • columns (e₁ s) (e₂ s) (normalCurvature lam Γ e₁ e₂ s)) s := by
  have hg := (Field.smooth_deriv F.smooth).differentiable (by simp)
  have hzero : ⟪deriv (deriv Γ) s, framedTangent lam Γ s⟫_ℝ = 0 := by
    have h := deriv_inner_of_const hg hg (k := lam ^ 2) (fun u => by
      rw [real_inner_self_eq_norm_sq, F.speed]) s
    rw [real_inner_comm (deriv Γ s) (deriv (deriv Γ) s)] at h
    rw [framedTangent, real_inner_smul_right]
    have hz : ⟪deriv (deriv Γ) s, deriv Γ s⟫_ℝ = 0 := by
      linarith [real_inner_comm (deriv Γ s) (deriv (deriv Γ) s)]
    rw [hz, mul_zero]
  have hex := F.expand s (deriv (deriv Γ) s)
  rw [hzero, zero_smul, zero_add] at hex
  have hd : HasDerivAt (framedTangent lam Γ) (lam⁻¹ • deriv (deriv Γ) s) s :=
    (hg s).hasDerivAt.const_smul lam⁻¹
  convert hd using 1
  conv_rhs => rw [← hex]
  simp only [columns_apply, normalCurvature, Matrix.cons_val_zero, Matrix.cons_val_one, smul_add, smul_smul]
  match_scalars <;> field_simp [F.pos.ne']

theorem accel_eq (F : IsFramedCurve lam Γ e₁ e₂) (s : ℝ) :
    deriv (deriv Γ) s = lam^2 • columns (e₁ s) (e₂ s) (normalCurvature lam Γ e₁ e₂ s) := by
  have hd := ((hasDerivAt_framedTangent F s).const_smul lam).deriv
  rw [show lam • framedTangent lam Γ = deriv Γ from funext F.tangentB, smul_smul, ← sq] at hd
  exact hd

/-- The projected local counterterm in terms of the two derivative components of the lift. -/
theorem fieldVariation_zero_normal (F : IsFramedCurve lam Γ e₁ e₂) (s : ℝ)
    (X : ℝ → ℝ³) (η τ : ℝ) (w d : ℝ²)
    (hX : deriv X s = columns (e₁ s) (e₂ s) w - η • framedTangent lam Γ s)
    (hXX : deriv (deriv X) s = columns (e₁ s) (e₂ s) d - (η * lam) •
      columns (e₁ s) (e₂ s) (normalCurvature lam Γ e₁ e₂ s) + τ • framedTangent lam Γ s) :
    readComponents (e₁ s) (e₂ s) (fieldVariation Γ X s 0) =
      (1 / (2 * lam^2)) • rotR d + (η / (2 * lam)) • rotR (normalCurvature lam Γ e₁ e₂ s) := by
  have hd := F.tangentB s
  have hs := F.speed s
  have hi : ⟪deriv Γ s, deriv X s⟫_ℝ = -(lam * η) := by
    rw [← hd, hX, real_inner_smul_left, inner_sub_right, real_inner_smul_right,
      real_inner_comm (columns (e₁ s) (e₂ s) w) (framedTangent lam Γ s), columns_apply, (F.normal_coeffs s w).1,
      real_inner_self_eq_norm_sq, F.norm_tangent]
    ring
  rw [fieldVariation, ← Field.cross_apply, ← Field.cross_apply, ← Field.cross_apply,
    diff_zero, diff_zero, diffDeriv_zero, diffDeriv_zero, hi, hs, ← hd, accel_eq F, hX, hXX]
  have hsm (r : ℝ) (A : ℝ³ →L[ℝ] ℝ³) (c : ℝ³) : (r • A) c = r • A c := rfl
  have hsub (A B : ℝ³ →L[ℝ] ℝ³) (c : ℝ³) : (A - B) c = A c - B c := rfl
  simp only [hsm, hsub, map_add, map_sub, map_smul,
    cross_columns F, cross_tangent_columns F, cross_self, smul_zero,
    readComponents_columns F, readComponents_tangent F, add_zero, zero_sub,
    smul_add, smul_sub, smul_smul]
  match_scalars <;> field_simp [F.pos.ne']
  ring

theorem hasDerivAt_frameField (F : IsFramedLoop L lam a Γ e₁ e₂) {y : ℝ → ℝ²}
    (hy : Differentiable ℝ y) (s : ℝ) :
    HasDerivAt (frameField e₁ e₂ y)
      (columns (e₁ s) (e₂ s) (covariantDeriv a y s) -
        (lam * ⟪normalCurvature lam Γ e₁ e₂ s, y s⟫_ℝ) • framedTangent lam Γ s) s := by
  have dy (i : Fin 2) := (EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
    (hy s).hasDerivAt
  have d₁ := (F.framed.smooth_fst.differentiable (by simp) s).hasDerivAt
  have d₂ := (F.framed.smooth_snd.differentiable (by simp) s).hasDerivAt
  have hd : HasDerivAt (frameField e₁ e₂ y)
      (y s 0 • deriv e₁ s + deriv y s 0 • e₁ s + (y s 1 • deriv e₂ s + deriv y s 1 • e₂ s)) s :=
    ((dy 0).smul d₁).add ((dy 1).smul d₂)
  convert hd using 1
  simp only [covariantDeriv, columns_apply, rotR_apply, innerPlane, PiLp.add_apply,
    PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    (F.framed.frame_derivatives s).1, (F.framed.frame_derivatives s).2, F.connection,
    smul_add, smul_sub, smul_smul, smul_eq_mul]
  module

/-- The parallel frame, obtained by unwinding the connection from the periodic frame. -/
def parallelFrame (e₁ e₂ : ℝ → ℝ³) (a s h : ℝ) : ℝ² →L[ℝ] ℝ³ :=
  (columns (e₁ (s + h)) (e₂ (s + h))).comp (rotate (-a * h))

theorem parallelFrame_zero (e₁ e₂ : ℝ → ℝ³) (a s : ℝ) (v : ℝ²) :
    parallelFrame e₁ e₂ a s 0 v = columns (e₁ s) (e₂ s) v := by
  change columns (e₁ (s + 0)) (e₂ (s + 0)) (rotate (-a * 0) v) = _
  simp [rotate_zero]

/-- The offset derivative of a parallel normal vector is purely tangential. -/
theorem hasDerivAt_parallelFrame (F : IsFramedLoop L lam a Γ e₁ e₂) (s h : ℝ) (v : ℝ²) :
    HasDerivAt (fun r => parallelFrame e₁ e₂ a s r v)
      ((-(lam * ⟪normalCurvature lam Γ e₁ e₂ (s + h), rotate (-a * h) v⟫_ℝ)) •
        framedTangent lam Γ (s + h)) h := by
  let y (t : ℝ) := rotate (-a * (t - s)) v
  have hy (t : ℝ) := hasDerivAt_rotate (-a) s t v
  have hD (t : ℝ) : covariantDeriv a y t = 0 := by
    simp only [covariantDeriv, y, (hy t).deriv, neg_smul, neg_add_cancel]
  have hl : HasDerivAt (fun r => s + r) 1 h := (hasDerivAt_id h).const_add s
  have hy' : Differentiable ℝ y := fun t => (hy t).differentiableAt
  have hd := (hasDerivAt_frameField F hy' (s + h)).scomp h hl
  have he : frameField e₁ e₂ y ∘ (fun r => s + r) =
      fun r => parallelFrame e₁ e₂ a s r v := by
    funext r
    change columns (e₁ (s + r)) (e₂ (s + r)) (rotate (-a * (s + r - s)) v) = _
    rw [add_sub_cancel_left]
    rfl
  simpa only [he, hD, map_zero, zero_sub, neg_smul, one_smul, y, add_sub_cancel_left] using hd

/-- The lift changes the tangential derivative by a constant and adds `φ k` to the
normal derivative in arclength. -/
theorem hasDerivAt_constantSpeedLift (F : IsFramedLoop L lam a Γ e₁ e₂) {y : ℝ → ℝ²}
    (hy : ContDiff ℝ ∞ y) (s : ℝ) :
    let Y := frameField e₁ e₂ y
    let k := normalCurvature lam Γ e₁ e₂
    let φ := liftComponent L lam Γ Y
    let η := circleMean L (fun x => ⟪deriv (deriv Γ) x, Y x⟫_ℝ / lam)
    HasDerivAt (constantSpeedLift L lam Γ Y)
      (columns (e₁ s) (e₂ s) (covariantDeriv a y s + (lam * φ s) • k s) -
        η • framedTangent lam Γ s) s := by
  dsimp only
  let Y := frameField e₁ e₂ y
  let k := normalCurvature lam Γ e₁ e₂
  let g (x : ℝ) : ℝ := ⟪deriv (deriv Γ) x, Y x⟫_ℝ / lam
  let φ := liftComponent L lam Γ Y
  have hg : Continuous g := by
    have hΓ := (Field.smooth_deriv (Field.smooth_deriv F.framed.smooth)).continuous
    have he₁ := F.framed.smooth_fst.continuous
    have he₂ := F.framed.smooth_snd.continuous
    have hyc := hy.continuous
    unfold g Y frameField
    fun_prop
  have hp : HasDerivAt φ (g s - circleMean L g) s := ChartPrimitive.primitive_hasDerivAt hg s
  have he : constantSpeedLift L lam Γ Y = fun x => Y x + φ x • framedTangent lam Γ x := by
    funext x
    simp [constantSpeedLift, framedTangent, φ, smul_smul, div_eq_mul_inv]
  have hd := (hasDerivAt_frameField F (hy.differentiable (by simp)) s).add
    (hp.smul (hasDerivAt_framedTangent F.framed s))
  have hgs : g s = lam * ⟪k s, y s⟫_ℝ := by
    simp only [g, Y, k, frameField, inner_add_right, real_inner_smul_right, innerPlane,
      normalCurvature, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [F.framed.pos.ne']
  change HasDerivAt (constantSpeedLift L lam Γ Y)
    (columns (e₁ s) (e₂ s) (covariantDeriv a y s + (lam * φ s) • k s) -
      circleMean L g • framedTangent lam Γ s) s
  rw [he]
  convert hd using 1
  rw [hgs, map_add, map_smul]
  module

end Framed

/-- The ambient data at the base point and the offset point in arclength coordinates. -/
structure Data where
  offset : ℝ
  tangentBase : ℝ³
  tangentShift : ℝ³
  frameBase : ℝ² →L[ℝ] ℝ³
  frameShift : ℝ² →L[ℝ] ℝ³
  projectBase : ℝ³ →L[ℝ] ℝ²
  chord : ℝ³
  curvatureShift : ℝ²

def inversePower (d : Data) (j : ℕ) : ℝ := (‖d.chord‖ ^ j)⁻¹

def crossChord (d : Data) : ℝ² := d.projectBase (cross d.tangentShift d.chord)

def coeffA (d : Data) (v : ℝ²) : ℝ² :=
  (-d.offset * inversePower d 3) • d.projectBase (cross (d.frameShift v) d.chord)

def coeffB (d : Data) (v : ℝ²) : ℝ² :=
  (-inversePower d 3) • d.projectBase (cross d.tangentShift (d.frameShift v)) +
    (3 * ⟪d.chord, d.frameShift v⟫_ℝ * inversePower d 5) • crossChord d

def coeffC (d : Data) (v : ℝ²) : ℝ² :=
  inversePower d 3 • d.projectBase (cross d.tangentShift (d.frameBase v)) -
    (3 * ⟪d.chord, d.frameBase v⟫_ℝ * inversePower d 5) • crossChord d

def coeffD (d : Data) : ℝ² :=
  coeffA d d.curvatureShift +
    (3 * ⟪d.chord, d.tangentShift⟫_ℝ * inversePower d 5) • crossChord d

def coeffE (d : Data) : ℝ² :=
  inversePower d 3 • d.projectBase (cross d.tangentShift d.tangentBase) -
    (3 * ⟪d.chord, d.tangentBase⟫_ℝ * inversePower d 5) • crossChord d

def coeffF (d : Data) : ℝ² := (d.offset * inversePower d 3) • crossChord d

/-- The numerator obtained by projecting the three differentiated terms of the Biot–Savart kernel. -/
def variationNumerator (d : Data) (velocity jump : ℝ³) : ℝ² :=
  (-d.offset * inversePower d 3) • d.projectBase (cross velocity d.chord) +
    inversePower d 3 • d.projectBase (cross d.tangentShift jump) -
    (3 * ⟪d.chord, jump⟫_ℝ * inversePower d 5) • crossChord d

theorem variationNumerator_eq_six (d : Data) (u v v' : ℝ²) (φ₀ φh η : ℝ) :
    variationNumerator d
      (d.frameShift (v' + φh • d.curvatureShift) - η • d.tangentShift)
      (d.frameBase u + φ₀ • d.tangentBase - (d.frameShift v + φh • d.tangentShift)) =
    coeffA d v' + coeffB d v + coeffC d u + φh • coeffD d + φ₀ • coeffE d + η • coeffF d := by
  simp [variationNumerator, coeffA, coeffB, coeffC, coeffD, coeffE, coeffF,
    crossChord, inner_add_right, inner_sub_right, real_inner_smul_right, smul_add, smul_sub]
  module

/-- Away from zero, the divided-difference variation equals the projected raw kernel after
multiplication by the squared arclength offset. -/
theorem variationNumerator_eq_fieldVariation (d : Data) {lam h : ℝ} (hlam : 0 < lam)
    {Γ X : ℝ → ℝ³} (hΓ : ContDiff ℝ ∞ Γ) (hX : ContDiff ℝ ∞ X) (s : ℝ)
    (ho : d.offset = lam * h) (ht : d.tangentShift = lam⁻¹ • deriv Γ (s + h))
    (hq : d.chord = lam⁻¹ • dividedDiff Γ s h) :
    variationNumerator d (lam⁻¹ • deriv X (s + h)) (X s - X (s + h)) =
      (lam * h)^2 • d.projectBase (fieldVariation Γ X s h) := by
  have hv (c : ℝ → ℝ³) (hc : ContDiff ℝ ∞ c) :
      deriv c (s + h) = dividedDiff c s h + h • dividedDiffDeriv c s h := Field.deriv_eq hc s h
  have hj : X s - X (s + h) = (-h) • dividedDiff X s h := by
    rw [neg_smul, dividedDiff_eq hX, neg_sub]
  have hg (j : ℕ) : inversePower d j = lam^j * (‖dividedDiff Γ s h‖^j)⁻¹ := by
    rw [inversePower, hq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hlam, mul_pow,
      mul_inv_rev, inv_pow, inv_inv, mul_comm]
  rw [variationNumerator, crossChord, ho, ht, hq, hj, hg, hg, hv Γ hΓ, hv X hX]
  simp only [fieldVariation, ← cross_apply]
  have ca (A B : ℝ³ →L[ℝ] ℝ³) (c : ℝ³) : (A + B) c = A c + B c := rfl
  have cs (r : ℝ) (A : ℝ³ →L[ℝ] ℝ³) (c : ℝ³) : (r • A) c = r • A c := rfl
  simp only [ca, cs, map_add, map_sub, map_smul, real_inner_smul_left, real_inner_smul_right,
    Field.cross_self, Field.cross_flip (dividedDiffDeriv Γ s h) (dividedDiff Γ s h),
    Field.cross_flip (dividedDiffDeriv Γ s h) (dividedDiff X s h),
    Field.cross_flip (dividedDiffDeriv X s h) (dividedDiff Γ s h),
    Field.cross_flip (dividedDiff X s h) (dividedDiff Γ s h),
    smul_add, smul_sub, smul_smul, map_neg, smul_neg, map_zero, smul_zero]
  match_scalars <;> field_simp [hlam.ne']
  ring

section Taylor

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The order-three integral Taylor coefficient, including at the base point. -/
def thirdRemainder (f : ℝ → F) (h : ℝ) : F :=
  ∫ r in (0 : ℝ)..1, ((1 - r)^2 / 2) • iteratedDeriv 3 f (r * h)

/-- The quadratic Taylor polynomial and the rescaled integral remainder on a segment. -/
theorem eq_taylor_add_thirdRemainder {U : Set ℝ} (hU : IsOpen U) {f : ℝ → F}
    (hf : ContDiffOn ℝ ∞ f U) (h : ℝ) (hh : uIcc 0 h ⊆ U) :
    f h = f 0 + h • deriv f 0 + (h^2 / 2) • iteratedDeriv 2 f 0 +
      h^3 • thirdRemainder f h := by
  by_cases hn : h = 0
  · simp [hn]
  have hu : UniqueDiffOn ℝ (uIcc 0 h) := uniqueDiffOn_uIcc (Ne.symm hn)
  have he (j : ℕ) (x : ℝ) (hx : x ∈ uIcc 0 h) :
      iteratedDerivWithin j f (uIcc 0 h) x = iteratedDeriv j f x :=
    iteratedDerivWithin_eq_iteratedDeriv hu
      (((hf x (hh hx)).contDiffAt (hU.mem_nhds (hh hx))).of_le (by simp)) hx
  have ht := taylor_integral_remainder (n := 2) ((hf.mono hh).of_le (by simp))
  rw [show (2 : ℕ) = 0+1+1 by rfl, taylorWithinEval_succ, taylorWithinEval_succ,
    taylor_within_zero_eval, he _ _ left_mem_uIcc, he _ _ left_mem_uIcc] at ht
  norm_num [iteratedDeriv_one] at ht
  have hi : (∫ x in (0 : ℝ)..h, ((h-x)^2 / 2) • iteratedDerivWithin 3 f (uIcc 0 h) x) =
      ∫ x in (0 : ℝ)..h, ((h-x)^2 / 2) • iteratedDeriv 3 f x := by
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    rw [he 3 x hx]
  have hs : h^3 • thirdRemainder f h = ∫ x in (0 : ℝ)..h, ((h-x)^2 / 2) • iteratedDeriv 3 f x := by
    calc
      _ = h • ∫ r in (0 : ℝ)..1, ((h-r*h)^2 / 2) • iteratedDeriv 3 f (r*h) := by
        unfold thirdRemainder
        rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul]
        apply intervalIntegral.integral_congr
        intro r _
        simp only [smul_smul]
        congr 1
        ring
      _ = _ := by
        simpa only [zero_mul, one_mul] using intervalIntegral.smul_integral_comp_mul_right
          (a := 0) (b := 1) (fun x => ((h-x)^2 / 2) • iteratedDeriv 3 f x) h
  rw [hi, ← hs] at ht
  have he2 : (1 / 2 : ℝ) * h ^ 2 = h ^ 2 / 2 := by ring
  rw [he2] at ht
  exact sub_eq_iff_eq_add'.mp ht

end Taylor

end NormalKernel

end GPFilament
