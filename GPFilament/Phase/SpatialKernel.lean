/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.CurveTaylor
public import GPFilament.Phase.LocalBounds
public import GPFilament.Phase.ModelIntegrals

/-! # The subtracted spatial kernel and its axial value -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace Interval

namespace GPFilament.PhaseKernel

open NormalKernel (columns columns_apply accel_eq)

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def spatialIntegrand (c : ℝ → ℝ³) (x : ℝ³) (t : ℝ) : ℝ³ :=
  let R := x - c t
  (‖R‖^3)⁻¹ • Field.cross (deriv c t) R

def modelIntegrand (Z T Q : ℝ³) (h : ℝ) : ℝ³ :=
  let d := normalizedModel h Z T
  let A := Field.cross T Z
  let B := h • Field.cross Q Z + (h^2/2) • Field.cross T Q
  (d^3)⁻¹ • (A+B) + ((3/2)*h^2 * ⟪Z,Q⟫_ℝ * (d^5)⁻¹) • A

def spatialRest (c e₁ e₂ : ℝ → ℝ³) (s : ℝ) (z : ℝ²) (h : ℝ) : ℝ³ :=
  spatialIntegrand c (tubePoint c e₁ e₂ s z) (s+h) -
    modelIntegrand (columns (e₁ s) (e₂ s) z) (deriv c s) (deriv (deriv c) s) h

def localData (c e₁ e₂ : ℝ → ℝ³) (s : ℝ) (z : ℝ²) (h e : ℝ) : LocalData :=
  (e,h/e,e⁻¹ • columns (e₁ s) (e₂ s) z,deriv c s,deriv (deriv c) s,
    weightedAverage (deriv (deriv (deriv c))) 1 s h,
    -((1/2:ℝ) • weightedAverage (deriv (deriv (deriv c))) 2 s h))

theorem offset_eq {lam : ℝ} {c e₁ e₂ : ℝ → ℝ³} (hf : IsFramedCurve lam c e₁ e₂)
    (s : ℝ) (z : ℝ²) (h : ℝ) {e : ℝ} (he : 0 < e) :
    tubePoint c e₁ e₂ s z - c (s+h) =
      e • normalizedOffset e (h/e) (e⁻¹ • columns (e₁ s) (e₂ s) z)
        (deriv c s) (deriv (deriv c) s) (-((1/2:ℝ) • weightedAverage (deriv (deriv (deriv c))) 2 s h)) := by
  have H := curve_taylor hf.smooth s h
  have H' : tubePoint c e₁ e₂ s z - c (s+h) =
      columns (e₁ s) (e₂ s) z - (c (s+h) - c s) := by
    rw [tubePoint,columns_apply]
    abel
  rw [H',H,normalizedOffset]
  match_scalars <;> field_simp [he.ne']

theorem model_scale (Z T : ℝ³) (h : ℝ) {e : ℝ} (he : 0 < e) :
    normalizedModel h Z T = e * normalizedModel (h/e) (e⁻¹ • Z) T := by
  unfold normalizedModel
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg he.le (Real.sqrt_nonneg _))).mp
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
    norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr he.le)]
  field_simp [he.ne']

theorem acceleration_orthogonal {lam : ℝ} {c e₁ e₂ : ℝ → ℝ³}
    (hf : IsFramedCurve lam c e₁ e₂) (s : ℝ) : ⟪deriv c s,deriv (deriv c) s⟫_ℝ = 0 := by
  have H := (hf.normal_coeffs s (normalCurvature lam c e₁ e₂ s)).1
  change ⟪columns (e₁ s) (e₂ s) (normalCurvature lam c e₁ e₂ s),framedTangent lam c s⟫_ℝ = 0 at H
  have H' : ⟪framedTangent lam c s,columns (e₁ s) (e₂ s) (normalCurvature lam c e₁ e₂ s)⟫_ℝ = 0 :=
    (real_inner_comm _ _).trans H
  rw [accel_eq hf s,← hf.tangentB s,real_inner_smul_left,real_inner_smul_right,H',mul_zero,mul_zero]

theorem spatialRest_eq {lam : ℝ} {c e₁ e₂ : ℝ → ℝ³} (hf : IsFramedCurve lam c e₁ e₂)
    (s : ℝ) (z : ℝ²) (h : ℝ) {e : ℝ} (he : 0 < e)
    (hr : 0 < ‖tubePoint c e₁ e₂ s z-c (s+h)‖) (hd : 0 < normalizedModel h (columns (e₁ s) (e₂ s) z) (deriv c s)) :
    spatialRest c e₁ e₂ s z h = localAt (localData c e₁ e₂ s z h e) := by
  let Z := columns (e₁ s) (e₂ s) z
  let T := deriv c s
  let Q := deriv (deriv c) s
  let U := weightedAverage (deriv (deriv (deriv c))) 1 s h
  let W := -((1/2:ℝ) • weightedAverage (deriv (deriv (deriv c))) 2 s h)
  let d := normalizedModel h Z T
  let x := tubePoint c e₁ e₂ s z
  have hh : e*(h/e) = h := by field_simp [he.ne']
  have hz : e • (e⁻¹ • Z) = Z := by rw [smul_smul,mul_inv_cancel₀ he.ne',one_smul]
  have hw : x-c (s+h) = Z-h • T-(h^2/2) • Q+h^3 • W := by
    have H := offset_eq hf s z h he
    change x-c (s+h) = e • normalizedOffset e (h/e) (e⁻¹ • Z) T Q W at H
    rw [H,normalizedOffset]
    match_scalars <;> field_simp [he.ne']
  have ht : ⟪e⁻¹ • Z,T⟫_ℝ = 0 := by
    change ⟪e⁻¹ • columns (e₁ s) (e₂ s) z,deriv c s⟫_ℝ = 0
    rw [← hf.tangentB s,columns_apply,real_inner_smul_left,real_inner_smul_right,
      (hf.normal_coeffs s z).1,mul_zero,mul_zero]
  have hd' : 0 < normalizedModel (h/e) (e⁻¹ • Z) T := by
    have H : 0 < d := hd
    rw [show d = e*normalizedModel (h/e) (e⁻¹ • Z) T from model_scale Z T h he] at H
    exact pos_of_mul_pos_right H he.le
  have hr' : 0 < ‖normalizedOffset e (h/e) (e⁻¹ • Z) T Q W‖ := by
    rw [offset_eq hf s z h he,norm_smul,Real.norm_of_nonneg he.le] at hr
    exact pos_of_mul_pos_right hr he.le
  have H := normalized_local_kernel he (e⁻¹ • Z) T Q U W ht (acceleration_orthogonal hf s) hd' hr'
  dsimp only at H
  rw [hh,hz,← model_scale Z T h he,← hw,← tangent_taylor hf.smooth] at H
  change spatialIntegrand c x (s+h) - modelIntegrand Z T Q h = _
  unfold spatialIntegrand modelIntegrand
  rw [H,add_sub_cancel_left]
  rfl

theorem integrand_on_axis {c : ℝ → ℝ³} (hc : ContDiff ℝ ∞ c) (s h : ℝ) (hh : h ≠ 0) :
    spatialIntegrand c (c s) (s+h) = |h|⁻¹ • fieldNumerator c s h := by
  have hD : c s - c (s+h) = -(h • dividedDiff c s h) := by
    rw [dividedDiff_eq hc]
    abel
  let A := dividedDiff c s h
  let B := dividedDiffDeriv c s h
  have hC : Field.cross (deriv c (s+h)) (c s-c (s+h)) = h^2 • Field.cross A B := by
    rw [hD,Field.deriv_eq hc s h]
    change Field.cross (A+h • B) (-(h • A)) = _
    rw [map_add Field.cross,map_smul Field.cross]
    change Field.cross A (-(h • A)) + h • Field.cross B (-(h • A)) = _
    simp only [map_neg,map_smul,Field.cross_self,smul_zero,neg_zero,zero_add,Field.cross_flip B A]
    module
  change (‖c s-c (s+h)‖^3)⁻¹ • Field.cross (deriv c (s+h)) (c s-c (s+h)) =
    |h|⁻¹ • (‖A‖^3)⁻¹ • Field.cross A B
  rw [hC,hD,norm_neg,norm_smul,Real.norm_eq_abs]
  by_cases hA : ‖A‖ = 0
  · have hA' : ‖dividedDiff c s h‖ = 0 := hA
    simp [hA,hA']
  change ((|h| * ‖A‖)^3)⁻¹ • h^2 • Field.cross A B = _
  rw [smul_smul,smul_smul,← sq_abs h]
  congr 1
  field_simp [abs_ne_zero.mpr hh,hA]

theorem spatialRest_on_axis {lam : ℝ} {c e₁ e₂ : ℝ → ℝ³} (hf : IsFramedCurve lam c e₁ e₂)
    (s h : ℝ) (hh : h ≠ 0) :
    spatialRest c e₁ e₂ s 0 h =
      |h|⁻¹ • (fieldNumerator c s h-fieldNumerator c s 0) := by
  have hd : normalizedModel h 0 (deriv c s) = |h| * lam := by
    rw [normalizedModel,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,hf.speed,
      ← mul_pow,Real.sqrt_sq_eq_abs,abs_mul,abs_of_pos hf.pos]
  have hz : fieldNumerator c s 0 =
      (lam^3)⁻¹ • ((1/2:ℝ) • Field.cross (deriv c s) (deriv (deriv c) s)) := by
    unfold fieldNumerator
    rw [Field.diff_zero,Field.diffDeriv_zero,hf.speed,← Field.cross_apply,map_smul]
  unfold spatialRest
  rw [show tubePoint c e₁ e₂ s 0 = c s by simp [tubePoint],map_zero,
    integrand_on_axis hf.smooth s h hh,hz,smul_sub]
  congr 1
  unfold modelIntegrand
  rw [hd]
  simp only [map_zero,smul_zero,zero_add,add_zero,smul_smul]
  rw [← sq_abs h]
  congr 1
  field_simp [abs_ne_zero.mpr hh,hf.pos.ne']

theorem modelIntegrand_integral (Z T Q : ℝ³) (a : ℝ) (hz : 0 < ‖Z‖) (ht : 0 < ‖T‖) :
    (∫ h in -a..a, modelIntegrand Z T Q h) =
      let d := modelDistance ‖Z‖ (‖T‖*a)
      (2*a/(‖Z‖^2*d)) • Field.cross T Z +
      ((‖T‖^3)⁻¹*(Real.log ((‖T‖*a+d)/‖Z‖) - (‖T‖*a)/d)) • Field.cross T Q +
      (a^3/(‖Z‖^2*d^3) * ⟪Z,Q⟫_ℝ) • Field.cross T Z := by
  let d (h : ℝ) := modelDistance ‖Z‖ (‖T‖*h)
  have he (h : ℝ) : normalizedModel h Z T = d h := by
    unfold normalizedModel d modelDistance
    congr 1
    ring
  have hdpos (h : ℝ) : 0 < d h := Real.sqrt_pos.2 (by
    positivity)
  have hdcont : Continuous d := by unfold d modelDistance; fun_prop
  let p (h : ℝ) := (d h^3)⁻¹
  let q (h : ℝ) := h * (d h^3)⁻¹
  let r (h : ℝ) := h^2/(d h^3)
  let t (h : ℝ) := h^2/(d h^5)
  have hp : Continuous p := (hdcont.pow 3).inv₀ (fun h ↦ pow_ne_zero 3 (hdpos h).ne')
  have hq : Continuous q := continuous_id.mul hp
  have hr : Continuous r := (continuous_id.pow 2).div (hdcont.pow 3)
    (fun h ↦ pow_ne_zero 3 (hdpos h).ne')
  have ht' : Continuous t := (continuous_id.pow 2).div (hdcont.pow 5)
    (fun h ↦ pow_ne_zero 5 (hdpos h).ne')
  have hsplit (h : ℝ) : modelIntegrand Z T Q h =
      p h • Field.cross T Z + q h • Field.cross Q Z + r h • ((1/2:ℝ) • Field.cross T Q) +
        t h • (((3/2:ℝ)*⟪Z,Q⟫_ℝ) • Field.cross T Z) := by
    unfold modelIntegrand
    rw [he]
    dsimp only [p,q,r,t]
    module
  have hodd : Function.Odd q := by
    intro h
    change -h * (d (-h)^3)⁻¹ = -(h * (d h^3)⁻¹)
    unfold d modelDistance
    rw [mul_neg,neg_sq,neg_mul]
  let A := Field.cross T Z
  let B := Field.cross Q Z
  let C := (1/2:ℝ) • Field.cross T Q
  let D := ((3/2:ℝ)*⟪Z,Q⟫_ℝ) • Field.cross T Z
  have H (h : ℝ) : modelIntegrand Z T Q h = p h • A + q h • B + r h • C + t h • D := hsplit h
  have hpi : IntervalIntegrable (fun h ↦ p h • A) volume (-a) a :=
    (hp.smul continuous_const).intervalIntegrable _ _
  have hqi : IntervalIntegrable (fun h ↦ q h • B) volume (-a) a :=
    (hq.smul continuous_const).intervalIntegrable _ _
  have hri : IntervalIntegrable (fun h ↦ r h • C) volume (-a) a :=
    (hr.smul continuous_const).intervalIntegrable _ _
  have hti : IntervalIntegrable (fun h ↦ t h • D) volume (-a) a :=
    (ht'.smul continuous_const).intervalIntegrable _ _
  simp_rw [H]
  rw [intervalIntegral.integral_add ((hpi.add hqi).add hri) hti,
    intervalIntegral.integral_add (hpi.add hqi) hri,intervalIntegral.integral_add hpi hqi]
  simp only [intervalIntegral.integral_smul_const,integral_odd_symmetric hodd,zero_smul,add_zero]
  dsimp only [p,r,t]
  rw [scaled_model_pole hz ht, scaled_model_curvature hz ht,scaled_model_angular hz ht]
  dsimp only [A,C,D,d]
  have hpos : 0 < modelDistance ‖Z‖ (‖T‖ * a) := hdpos a
  match_scalars <;> field_simp [hz.ne',ht.ne',hpos.ne']

theorem spatialIntegrand_continuous {c : ℝ → ℝ³} (hf : ContDiff ℝ ∞ c) (x : ℝ³)
    (hsep : ∀ t, x ≠ c t) : Continuous (spatialIntegrand c x) := by
  let R (t : ℝ) := x-c t
  have hR : Continuous R := continuous_const.sub hf.continuous
  have hT := (Field.smooth_deriv hf).continuous
  have hC := (Field.cross.continuous.comp hT).clm_apply hR
  have hD := (hR.norm.pow 3).inv₀ (fun t ↦ pow_ne_zero 3 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hsep t))))
  exact hD.smul hC

theorem modelIntegrand_continuous (Z T Q : ℝ³) (hZ : 0 < ‖Z‖) :
    Continuous (fun h ↦ modelIntegrand Z T Q h) := by
  have hd : Continuous (fun h ↦ normalizedModel h Z T) := by unfold normalizedModel; fun_prop
  have hd₀ (h : ℝ) : normalizedModel h Z T ≠ 0 := by
    unfold normalizedModel
    exact (Real.sqrt_pos.mpr (by positivity)).ne'
  have hi₃ := (hd.pow 3).inv₀ fun h ↦ pow_ne_zero 3 (hd₀ h)
  have hi₅ := (hd.pow 5).inv₀ fun h ↦ pow_ne_zero 5 (hd₀ h)
  unfold modelIntegrand
  have hB := ((continuous_id.smul (continuous_const (y := Field.cross Q Z))).add
    ((((continuous_id : Continuous (id : ℝ → ℝ)).pow 2).div_const 2).smul (continuous_const (y := Field.cross T Q))))
  exact (hi₃.smul (continuous_const.add hB)).add
    (((((continuous_id.pow 2).const_mul (3/2:ℝ)).mul (continuous_const (y := ⟪Z,Q⟫_ℝ))).mul hi₅).smul
      continuous_const)

end GPFilament.PhaseKernel

end
