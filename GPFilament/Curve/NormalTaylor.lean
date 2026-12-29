/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.OffsetJet
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Offset derivatives of the framed kernel data -/

@[expose] public section

open Set Filter Function MeasureTheory
open scoped ContDiff InnerProductSpace Interval Matrix

set_option autoImplicit false

noncomputable section

namespace GPFilament.NormalKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

section Framed

variable {L lam a : ℝ} {Γ e₁ e₂ : ℝ → ℝ³}

private theorem offset_mul_taylor {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ²}
    (hf : ContDiffOn ℝ ∞ f U) (h : ℝ) (hh : uIcc 0 h ⊆ U) :
    h • f h = h • f 0 + h^2 • deriv f 0 +
      h^3 • thirdRemainder (fun t => t • f t) h := by
  have he (t : ℝ) (ht : t ∈ U) :
      deriv (fun r => r • f r) t = f t + t • deriv f t := by
    have hd := ((hf t ht).contDiffAt (hU.mem_nhds ht)).differentiableAt (by simp)
    change deriv ((id : ℝ → ℝ) • f) t = _
    simpa only [one_smul, id_eq, add_comm] using ((hasDerivAt_id t).smul hd.hasDerivAt).deriv
  have h0 := hU.mem_nhds (hh left_mem_uIcc)
  have hder : deriv (deriv (fun t => t • f t)) 0 = (2 : ℝ) • deriv f 0 := by
    have hhf := (hf 0 (hh left_mem_uIcc)).contDiffAt h0
    have hdf := hhf.differentiableAt (by simp)
    have hhf' : ContDiffAt ℝ 1 (deriv f) 0 := hhf.derivWithin (by simp)
    have hddf := hhf'.differentiableAt (by simp)
    have hdf' := ((hdf.hasDerivAt).add ((hasDerivAt_id 0).smul hddf.hasDerivAt)).deriv
    change deriv (fun t => f t + t • deriv f t) 0 = _ at hdf'
    have hae : deriv (fun t => t • f t) =ᶠ[nhds 0] fun t => f t + t • deriv f t := by
      filter_upwards [h0] with t ht
      exact he t ht
    rw [hae.deriv_eq, hdf']
    simp [two_smul]
  have hs : ContDiffOn ℝ ∞ (fun t => t • f t) U := contDiff_id.contDiffOn.smul hf
  have heq := eq_taylor_add_thirdRemainder hU hs h hh
  change h • f h = _ at heq
  rw [zero_smul, zero_add, he 0 (hh left_mem_uIcc), zero_smul, add_zero,
    show iteratedDeriv 2 (fun t => t • f t) = deriv (deriv (fun t => t • f t)) by
      exact (iteratedDeriv_succ (n := 1) (f := fun t => t • f t)).trans (congrArg deriv iteratedDeriv_one),
    hder, smul_smul, show h ^ 2 / 2 * 2 = h ^ 2 by ring] at heq
  exact heq

/-- The curvature in the parallel frame at offset `h`. -/
def parallelCurvature (lam a s : ℝ) (Γ e₁ e₂ : ℝ → ℝ³) (h : ℝ) : ℝ² :=
  rotate (a * h) (normalCurvature lam Γ e₁ e₂ (s + h))

theorem parallelCurvature_zero (lam a s : ℝ) (Γ e₁ e₂ : ℝ → ℝ³) :
    parallelCurvature lam a s Γ e₁ e₂ 0 = normalCurvature lam Γ e₁ e₂ s := by
  simp [parallelCurvature, rotate_zero]

theorem parallelFrame_parallelCurvature (lam a s : ℝ) (Γ e₁ e₂ : ℝ → ℝ³) (h : ℝ) :
    parallelFrame e₁ e₂ a s h (parallelCurvature lam a s Γ e₁ e₂ h) =
      columns (e₁ (s + h)) (e₂ (s + h)) (normalCurvature lam Γ e₁ e₂ (s + h)) := by
  change columns (e₁ (s + h)) (e₂ (s + h))
      (rotate (-a * h) (rotate (a * h) (normalCurvature lam Γ e₁ e₂ (s + h)))) = _
  rw [neg_mul, rotate_inverse]

/-- The chord, tangent, frame and curvature data for the physical offset `lam * h`. -/
def framedData (lam a s : ℝ) (Γ e₁ e₂ : ℝ → ℝ³) (h : ℝ) : Data where
  offset := lam * h
  tangentBase := framedTangent lam Γ s
  tangentShift := framedTangent lam Γ (s + h)
  frameBase := columns (e₁ s) (e₂ s)
  frameShift := parallelFrame e₁ e₂ a s h
  projectBase := readComponents (e₁ s) (e₂ s)
  chord := lam⁻¹ • dividedDiff Γ s h
  curvatureShift := parallelCurvature lam a s Γ e₁ e₂ h

theorem framedData_chord_zero (lam a s : ℝ) (Γ e₁ e₂ : ℝ → ℝ³) :
    (framedData lam a s Γ e₁ e₂ 0).chord = framedTangent lam Γ s := by
  rw [framedData, Field.diff_zero]
  rfl

theorem framedData_chord_hasDerivAt_zero (F : IsFramedCurve lam Γ e₁ e₂) (a s : ℝ) :
    HasDerivAt (fun h => (framedData lam a s Γ e₁ e₂ h).chord)
      ((lam / 2) • columns (e₁ s) (e₂ s) (normalCurvature lam Γ e₁ e₂ s)) 0 := by
  have hd := (hasDerivAt_dividedDiff F.smooth s 0).const_smul lam⁻¹
  rw [Field.diffDeriv_zero, accel_eq F, smul_smul, smul_smul] at hd
  change HasDerivAt (lam⁻¹ • dividedDiff Γ s) _ _
  convert hd using 1
  match_scalars
  field_simp [F.pos.ne']

theorem framedData_tangent_hasDerivAt (F : IsFramedCurve lam Γ e₁ e₂) (a s h : ℝ) :
    HasDerivAt (fun t => (framedData lam a s Γ e₁ e₂ t).tangentShift)
      (lam • parallelFrame e₁ e₂ a s h (parallelCurvature lam a s Γ e₁ e₂ h)) h := by
  have hl : HasDerivAt (fun t => s + t) 1 h := (hasDerivAt_id h).const_add s
  rw [parallelFrame_parallelCurvature]
  simpa only [one_smul, Function.comp_def, framedData] using (hasDerivAt_framedTangent F (s + h)).scomp h hl

theorem framedData_inversePower_zero (F : IsFramedCurve lam Γ e₁ e₂) (a s : ℝ) (j : ℕ) :
    inversePower (framedData lam a s Γ e₁ e₂ 0) j = 1 := by
  rw [inversePower, framedData_chord_zero, F.norm_tangent, one_pow, inv_one]

theorem framedData_inversePower_hasDerivAt_zero (F : IsFramedCurve lam Γ e₁ e₂) (a s : ℝ) (j : ℕ) :
    HasDerivAt (fun h => inversePower (framedData lam a s Γ e₁ e₂ h) j) 0 0 := by
  let Q (h : ℝ) := (framedData lam a s Γ e₁ e₂ h).chord
  have hQ : Q 0 = framedTangent lam Γ s := framedData_chord_zero lam a s Γ e₁ e₂
  have hN : ‖Q 0‖ = 1 := hQ ▸ F.norm_tangent s
  have hd := (framedData_chord_hasDerivAt_zero F a s).norm_sq
  change HasDerivAt (fun h => ‖Q h‖ ^ 2)
    (2 * ⟪Q 0, (lam / 2) • columns (e₁ s) (e₂ s) (normalCurvature lam Γ e₁ e₂ s)⟫_ℝ) 0 at hd
  have he : ⟪Q 0, columns (e₁ s) (e₂ s) (normalCurvature lam Γ e₁ e₂ s)⟫_ℝ = 0 := by
    rw [hQ, real_inner_comm (columns (e₁ s) (e₂ s) (normalCurvature lam Γ e₁ e₂ s)),
      columns_apply, (F.normal_coeffs s _).1]
  rw [real_inner_smul_right, he, mul_zero, mul_zero] at hd
  have hr := hd.sqrt (by norm_num [hN])
  simp only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] at hr
  have hi := (hr.pow j).inv (by norm_num [hN])
  change HasDerivAt ((fun h => ‖Q h‖)^j)⁻¹ 0 0
  simpa only [hN, mul_zero, neg_zero, zero_div] using hi

theorem framedData_chord_smooth (F : IsFramedCurve lam Γ e₁ e₂) (a s : ℝ) :
    ContDiff ℝ ∞ (fun h => (framedData lam a s Γ e₁ e₂ h).chord) := by
  exact ((Field.diff_smooth F.smooth).comp
    (by fun_prop : ContDiff ℝ ∞ (fun h : ℝ => (s, h)))).const_smul lam⁻¹

theorem framedData_tangent_smooth (F : IsFramedCurve lam Γ e₁ e₂) (a s : ℝ) :
    ContDiff ℝ ∞ (fun h => (framedData lam a s Γ e₁ e₂ h).tangentShift) := by
  have hΓ := Field.smooth_deriv F.smooth
  change ContDiff ℝ ∞ (fun h : ℝ => lam⁻¹ • deriv Γ (s + h))
  fun_prop

theorem framedData_crossChord_smooth (F : IsFramedCurve lam Γ e₁ e₂) (a s : ℝ) :
    ContDiff ℝ ∞ (fun h => crossChord (framedData lam a s Γ e₁ e₂ h)) := by
  let d := framedData lam a s Γ e₁ e₂
  let p := readComponents (e₁ s) (e₂ s)
  have ht : ContDiff ℝ ∞ (fun t => (d t).tangentShift) := framedData_tangent_smooth F a s
  have hQ : ContDiff ℝ ∞ (fun t => (d t).chord) := framedData_chord_smooth F a s
  change ContDiff ℝ ∞ (fun t => p (Field.cross ((d t).tangentShift) ((d t).chord)))
  fun_prop

theorem framedData_inversePower_smooth (F : IsFramedCurve lam Γ e₁ e₂) (a s : ℝ) (j : ℕ)
    {U : Set ℝ} (hQ : ∀ h ∈ U, (framedData lam a s Γ e₁ e₂ h).chord ≠ 0) :
    ContDiffOn ℝ ∞ (fun h => inversePower (framedData lam a s Γ e₁ e₂ h) j) U := by
  exact (((framedData_chord_smooth F a s).contDiffOn.norm ℝ hQ).pow j).inv
    (fun h hh => pow_ne_zero _ (norm_ne_zero_iff.mpr (hQ h hh)))

theorem parallelFrame_smooth (F : IsFramedLoop L lam a Γ e₁ e₂) (s : ℝ) (v : ℝ²) :
    ContDiff ℝ ∞ (fun h => parallelFrame e₁ e₂ a s h v) := by
  have hr : ContDiff ℝ ∞ (fun h : ℝ => rotate (-a * h) v) := by
    simp only [rotate_apply]
    fun_prop
  have h₁ := F.framed.smooth_fst
  have h₂ := F.framed.smooth_snd
  change ContDiff ℝ ∞ (fun h => columns (e₁ (s + h)) (e₂ (s + h)) (rotate (-a * h) v))
  simp only [columns_apply]
  fun_prop

private theorem fromColumns (A : ℝ² →L[ℝ] ℝ³) :
    columns (A !₂[1, 0]) (A !₂[0, 1]) = A := by
  ext v : 1
  rw [columns_apply, ← map_smul, ← map_smul, ← map_add]
  congr 1
  ext i
  fin_cases i <;> simp

private theorem columnDeriv {f g : ℝ → ℝ³} {df dg : ℝ³} {h : ℝ}
    (hf : HasDerivAt f df h) (hg : HasDerivAt g dg h) :
    HasDerivAt (fun t => columns (f t) (g t)) (columns df dg) h := by
  let e (i : Fin 2) := StrongDual.smulRightL ℝ ℝ² ℝ³ (EuclideanSpace.proj i)
  have he (u v : ℝ³) : e 0 u + e 1 v = columns u v := by ext x : 1; rfl
  have hd := ((e 0).hasFDerivAt.comp_hasDerivAt h hf).add ((e 1).hasFDerivAt.comp_hasDerivAt h hg)
  change HasDerivAt (fun t => e 0 (f t) + e 1 (g t)) (e 0 df + e 1 dg) h at hd
  simpa only [he] using hd

theorem parallelFrame_clm_smooth (F : IsFramedLoop L lam a Γ e₁ e₂) (s : ℝ) :
    ContDiff ℝ ∞ (parallelFrame e₁ e₂ a s) := by
  let e (i : Fin 2) := StrongDual.smulRightL ℝ ℝ² ℝ³ (EuclideanSpace.proj i)
  have he (u v : ℝ³) : e 0 u + e 1 v = columns u v := by ext x : 1; rfl
  have hs₀ := (e 0).contDiff.comp (parallelFrame_smooth F s !₂[1, 0])
  have hs₁ := (e 1).contDiff.comp (parallelFrame_smooth F s !₂[0, 1])
  have hs := hs₀.add hs₁
  change ContDiff ℝ ∞ (fun h => e 0 (parallelFrame e₁ e₂ a s h !₂[1, 0]) +
    e 1 (parallelFrame e₁ e₂ a s h !₂[0, 1])) at hs
  simpa only [he, fromColumns] using hs

theorem hasDerivAt_parallelFrame_clm (F : IsFramedLoop L lam a Γ e₁ e₂) (s h : ℝ) :
    HasDerivAt (parallelFrame e₁ e₂ a s)
      ((innerSL ℝ (parallelCurvature lam a s Γ e₁ e₂ h)).smulRight
        ((-lam) • framedTangent lam Γ (s + h))) h := by
  let E := parallelFrame e₁ e₂ a s
  let k := normalCurvature lam Γ e₁ e₂ (s + h)
  have hd := columnDeriv (hasDerivAt_parallelFrame F s h !₂[1, 0])
    (hasDerivAt_parallelFrame F s h !₂[0, 1])
  change HasDerivAt (fun t => columns (E t !₂[1, 0]) (E t !₂[0, 1])) _ h at hd
  simp_rw [fromColumns] at hd
  change HasDerivAt E _ h
  convert hd using 1
  ext v : 1
  have hi (θ : ℝ) (u w : ℝ²) : ⟪rotate θ u, w⟫_ℝ = ⟪u, rotate (-θ) w⟫_ℝ := by
    simp only [rotate_apply, rotR_apply, Real.cos_neg, Real.sin_neg, innerPlane, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  change ⟪rotate (a * h) k, v⟫_ℝ • ((-lam) • framedTangent lam Γ (s + h)) = _
  simp only [columns_apply, neg_mul, ← hi, innerPlane, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_one, mul_zero, add_zero, zero_add, smul_smul]
  module

theorem normalCurvature_smooth (F : IsFramedLoop L lam a Γ e₁ e₂) :
    ContDiff ℝ ∞ (normalCurvature lam Γ e₁ e₂) := by
  have hg := Field.smooth_deriv (Field.smooth_deriv F.framed.smooth)
  have h₁ := F.framed.smooth_fst
  have h₂ := F.framed.smooth_snd
  unfold normalCurvature
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.comp
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun x => ⟪deriv (deriv Γ) x, e₁ x⟫_ℝ / lam ^ 2)
    exact (hg.inner ℝ h₁).div_const _
  · change ContDiff ℝ ∞ (fun x => ⟪deriv (deriv Γ) x, e₂ x⟫_ℝ / lam ^ 2)
    exact (hg.inner ℝ h₂).div_const _

theorem parallelCurvature_smooth (F : IsFramedLoop L lam a Γ e₁ e₂) (s : ℝ) :
    ContDiff ℝ ∞ (parallelCurvature lam a s Γ e₁ e₂) := by
  have hk := normalCurvature_smooth F
  unfold parallelCurvature
  simp only [rotate_apply]
  fun_prop

theorem framedData_tangent_jet (F : IsFramedLoop L lam a Γ e₁ e₂) (s : ℝ) :
    let k := normalCurvature lam Γ e₁ e₂ s
    let dk := deriv (parallelCurvature lam a s Γ e₁ e₂) 0
    let T := framedTangent lam Γ s
    let E := columns (e₁ s) (e₂ s)
    OffsetJet (fun h => (framedData lam a s Γ e₁ e₂ h).tangentShift) T (lam • E k)
      (lam • E dk - (lam^2 * ‖k‖^2) • T) := by
  dsimp only
  let k := parallelCurvature lam a s Γ e₁ e₂
  let E := parallelFrame e₁ e₂ a s
  have he (v : ℝ²) : E 0 v = columns (e₁ s) (e₂ s) v := parallelFrame_zero e₁ e₂ a s v
  have hk : k 0 = normalCurvature lam Γ e₁ e₂ s := parallelCurvature_zero lam a s Γ e₁ e₂
  have ht : (framedData lam a s Γ e₁ e₂ 0).tangentShift = framedTangent lam Γ s := by simp [framedData]
  refine OffsetJet.of_derivatives (df := fun h => lam • E h (k h)) ht
    (framedData_tangent_hasDerivAt F.framed a s) (by rw [he, hk]) ?_
  have hd := (((hasDerivAt_parallelFrame_clm F s 0).clm_apply
    ((parallelCurvature_smooth F s).differentiable (by simp) 0).hasDerivAt).const_smul lam)
  change HasDerivAt (fun h => lam • E h (k h))
    (lam • (((innerSL ℝ (k 0)).smulRight ((-lam) • framedTangent lam Γ (s + 0))) (k 0) +
      E 0 (deriv k 0))) 0 at hd
  convert hd using 1
  simp only [he, hk, add_zero, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    real_inner_self_eq_norm_sq, smul_add, smul_smul]
  module

theorem framedData_chord_jet (F : IsFramedLoop L lam a Γ e₁ e₂) (s : ℝ) :
    let k := normalCurvature lam Γ e₁ e₂ s
    let dk := deriv (parallelCurvature lam a s Γ e₁ e₂) 0
    let T := framedTangent lam Γ s
    let E := columns (e₁ s) (e₂ s)
    OffsetJet (fun h => (framedData lam a s Γ e₁ e₂ h).chord) T ((lam / 2) • E k)
      ((lam / 3) • E dk - (lam^2 * ‖k‖^2 / 3) • T) := by
  dsimp only
  let T := framedTangent lam Γ
  let k := normalCurvature lam Γ e₁ e₂ s
  let dk := deriv (parallelCurvature lam a s Γ e₁ e₂) 0
  let E := columns (e₁ s) (e₂ s)
  have hjet := framedData_tangent_jet F s
  change OffsetJet (fun h => T (s + h)) (T s) (lam • E k)
    (lam • E dk - (lam^2 * ‖k‖^2) • T s) at hjet
  have hder : deriv (fun h => T (s + h)) = fun h => deriv T (s + h) := by
    funext h
    rw [show (fun h => T (s + h)) = (fun h => T (h + s)) by funext h; rw [add_comm],
      deriv_comp_add_const, add_comm]
  have hf : ContDiff ℝ ∞ T := (Field.smooth_deriv F.framed.smooth).const_smul lam⁻¹
  have hQ : (fun h => (framedData lam a s Γ e₁ e₂ h).chord) = Field.average T 0 s := by
    funext h
    simp only [framedData, dividedDiff, T, Field.average, framedTangent, pow_zero, one_smul,
      intervalIntegral.integral_smul]
  rw [hQ]
  have hdx : Field.average (deriv T) 1 s 0 = (lam / 2) • E k := by
    rw [Field.average_one_zero]
    have h := hjet.first.deriv
    simp only [hder, add_zero] at h
    rw [h, smul_smul]
    module
  refine OffsetJet.of_derivatives (Field.average_zero s) (fun h => Field.average_deriv hf 0 s h) hdx ?_
  have hd := Field.average_deriv (Field.smooth_deriv hf) 1 s 0
  have hz : Field.average (deriv (deriv T)) (1 + 1) s 0 = (1 / 3 : ℝ) • deriv (deriv T) s := by
    norm_num [Field.average, intervalIntegral.integral_smul_const, integral_pow]
  rw [hz] at hd
  have htt := hjet.second.deriv
  rw [hder, show (fun h => deriv T (s + h)) = (fun h => deriv T (h + s)) by funext h; rw [add_comm],
    deriv_comp_add_const, zero_add] at htt
  rw [htt, smul_sub, smul_smul, smul_smul] at hd
  convert hd using 1
  module

theorem framedData_frame_jet (F : IsFramedLoop L lam a Γ e₁ e₂) (s : ℝ) (v : ℝ²) :
    let k := normalCurvature lam Γ e₁ e₂ s
    let dk := deriv (parallelCurvature lam a s Γ e₁ e₂) 0
    let T := framedTangent lam Γ s
    let E := columns (e₁ s) (e₂ s)
    OffsetJet (fun h => parallelFrame e₁ e₂ a s h v) (E v) (-(lam * ⟪k, v⟫_ℝ) • T)
      (-(lam * ⟪dk, v⟫_ℝ) • T - (lam^2 * ⟪k, v⟫_ℝ) • E k) := by
  dsimp only
  let k := parallelCurvature lam a s Γ e₁ e₂
  let T (h : ℝ) := framedTangent lam Γ (s + h)
  have hk : k 0 = normalCurvature lam Γ e₁ e₂ s := parallelCurvature_zero lam a s Γ e₁ e₂
  have he (h : ℝ) : ⟪normalCurvature lam Γ e₁ e₂ (s + h), rotate (-a * h) v⟫_ℝ = ⟪k h, v⟫_ℝ := by
    simp only [k, parallelCurvature, rotate_apply, neg_mul, Real.cos_neg, Real.sin_neg, innerPlane,
      rotR_apply, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    ring
  refine OffsetJet.of_derivatives (df := fun h => -(lam * ⟪k h, v⟫_ℝ) • T h)
    (parallelFrame_zero e₁ e₂ a s v) (fun h => ?_) (by simp [hk, T]) ?_
  · simpa only [he] using hasDerivAt_parallelFrame F s h v
  · have hd := ((parallelCurvature_smooth F s).differentiable (by simp) 0).hasDerivAt.inner ℝ
      (hasDerivAt_const (0 : ℝ) v)
    rw [inner_zero_right, zero_add] at hd
    have ht := (framedData_tangent_jet F s).first
    have hh := ((hd.const_mul lam).neg).smul ht
    change HasDerivAt (fun h => -(lam * ⟪k h, v⟫_ℝ) • T h)
      (-(lam * ⟪k 0, v⟫_ℝ) • (lam • columns (e₁ s) (e₂ s) (normalCurvature lam Γ e₁ e₂ s)) +
        -(lam * ⟪deriv k 0, v⟫_ℝ) • T 0) 0 at hh
    convert hh using 1
    simp only [hk, T, add_zero, smul_smul]
    module

theorem framedData_crossChord_zero (lam a s : ℝ) (Γ e₁ e₂ : ℝ → ℝ³) :
    crossChord (framedData lam a s Γ e₁ e₂ 0) = 0 := by
  rw [crossChord, framedData_chord_zero]
  simp [framedData]

theorem framedData_crossChord_hasDerivAt_zero (F : IsFramedCurve lam Γ e₁ e₂) (a s : ℝ) :
    HasDerivAt (fun h => crossChord (framedData lam a s Γ e₁ e₂ h))
      (-(lam / 2) • rotR (normalCurvature lam Γ e₁ e₂ s)) 0 := by
  let t (h : ℝ) := (framedData lam a s Γ e₁ e₂ h).tangentShift
  let Q (h : ℝ) := (framedData lam a s Γ e₁ e₂ h).chord
  let k := normalCurvature lam Γ e₁ e₂ s
  let p := readComponents (e₁ s) (e₂ s)
  let E := columns (e₁ s) (e₂ s)
  have ht := framedData_tangent_hasDerivAt F a s 0
  rw [parallelCurvature_zero, parallelFrame_zero] at ht
  have hQ := framedData_chord_hasDerivAt_zero F a s
  have hd := p.hasFDerivAt.comp_hasDerivAt 0
    ((Field.cross.hasFDerivAt.comp_hasDerivAt 0 ht).clm_apply hQ)
  have hs : t 0 = framedTangent lam Γ s := by simp [t, framedData]
  have hq : Q 0 = framedTangent lam Γ s := framedData_chord_zero lam a s Γ e₁ e₂
  change HasDerivAt (fun h => p (Field.cross (t h) (Q h))) _ 0
  change HasDerivAt (fun h => p (Field.cross (t h) (Q h)))
    (p (Field.cross (lam • E k) (Q 0) + Field.cross (t 0) ((lam / 2) • E k))) 0 at hd
  convert hd using 1
  rw [hs, hq, Field.cross_flip (lam • E k), map_smul, map_smul, cross_tangent_columns F]
  simp only [map_add, map_neg, map_smul, p, k, readComponents_columns F]
  module

theorem framedData_coeffF_taylor (F : IsFramedLoop L lam a Γ e₁ e₂) (s h : ℝ) {U : Set ℝ}
    (hU : IsOpen U) (hh : uIcc 0 h ⊆ U)
    (hQ : ∀ t ∈ U, (framedData lam a s Γ e₁ e₂ t).chord ≠ 0) :
    coeffF (framedData lam a s Γ e₁ e₂ h) =
      (-(lam^2 * h^2 / 2)) • rotR (normalCurvature lam Γ e₁ e₂ s) +
        h^3 • thirdRemainder (fun t => coeffF (framedData lam a s Γ e₁ e₂ t)) h := by
  let d := framedData lam a s Γ e₁ e₂
  let g (t : ℝ) := lam * inversePower (d t) 3
  let f (t : ℝ) := g t • crossChord (d t)
  have hg : ContDiffOn ℝ ∞ g U := contDiffOn_const.mul (framedData_inversePower_smooth F.framed a s 3 hQ)
  have hc := framedData_crossChord_smooth F.framed a s
  have hf : ContDiffOn ℝ ∞ f U := hg.smul hc.contDiffOn
  have h₀ : f 0 = 0 := by simp [f, d, framedData_crossChord_zero]
  have h₁ : deriv f 0 = (-(lam ^ 2 / 2)) • rotR (normalCurvature lam Γ e₁ e₂ s) := by
    have hgd := (framedData_inversePower_hasDerivAt_zero F.framed a s 3).const_mul lam
    have hd := (hgd.smul (framedData_crossChord_hasDerivAt_zero F.framed a s)).deriv
    change deriv f 0 = _ at hd
    rw [hd]
    simp only [framedData_inversePower_zero F.framed, mul_one, mul_zero, zero_smul, add_zero,
      smul_smul]
    module
  have hf' : (fun t => t • f t) = fun t => coeffF (d t) := by
    funext t
    simp only [f, g, d, coeffF, framedData, smul_smul]
    congr 1
    ring
  have he := offset_mul_taylor hU hf h hh
  change (fun t => t • f t) h = _ at he
  rw [hf', h₀, h₁, smul_zero, zero_add, smul_smul,
    show h^2 * -(lam^2 / 2) = -(lam^2 * h^2 / 2) by ring] at he
  exact he

theorem framedData_coeffA_taylor (F : IsFramedLoop L lam a Γ e₁ e₂) (s h : ℝ) (v : ℝ²) {U : Set ℝ}
    (hU : IsOpen U) (hh : uIcc 0 h ⊆ U)
    (hQ : ∀ t ∈ U, (framedData lam a s Γ e₁ e₂ t).chord ≠ 0) :
    coeffA (framedData lam a s Γ e₁ e₂ h) v = (lam * h) • rotR v +
      h^3 • thirdRemainder (fun t => coeffA (framedData lam a s Γ e₁ e₂ t) v) h := by
  let d := framedData lam a s Γ e₁ e₂
  let p := readComponents (e₁ s) (e₂ s)
  let b (t : ℝ) := p (Field.cross (parallelFrame e₁ e₂ a s t v) ((d t).chord))
  let g (t : ℝ) := -lam * inversePower (d t) 3
  let f (t : ℝ) := g t • b t
  have hg : ContDiffOn ℝ ∞ g U := contDiffOn_const.mul (framedData_inversePower_smooth F.framed a s 3 hQ)
  have hb : ContDiff ℝ ∞ b := by
    have hE := parallelFrame_smooth F s v
    have hQ' : ContDiff ℝ ∞ (fun t => (d t).chord) := framedData_chord_smooth F.framed a s
    unfold b
    fun_prop
  have hf : ContDiffOn ℝ ∞ f U := hg.smul hb.contDiffOn
  have hb₀ : b 0 = -rotR v := by
    simp only [b, d, p, parallelFrame_zero, framedData_chord_zero]
    rw [Field.cross_flip (columns (e₁ s) (e₂ s) v), cross_tangent_columns F.framed,
      map_neg, readComponents_columns F.framed]
  have hb₁ : HasDerivAt b 0 0 := by
    have hd := p.hasFDerivAt.comp_hasDerivAt 0 ((Field.cross.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_parallelFrame F s 0 v)).clm_apply (framedData_chord_hasDerivAt_zero F.framed a s))
    change HasDerivAt b _ 0 at hd
    convert hd using 1
    have hsm (r : ℝ) (A : ℝ³ →L[ℝ] ℝ³) (c : ℝ³) : (r • A) c = r • A c := rfl
    simp only [p, Function.comp_def, parallelFrame_zero, framedData_chord_zero, add_zero, map_add, map_smul,
      hsm, cross_columns F.framed, Field.cross_self, readComponents_tangent F.framed, map_zero, smul_zero]
  have h₀ : f 0 = lam • rotR v := by
    simp [f, g, d, hb₀, framedData_inversePower_zero F.framed]
  have h₁ : deriv f 0 = 0 := by
    have hgd := (framedData_inversePower_hasDerivAt_zero F.framed a s 3).const_mul (-lam)
    have hd := (hgd.smul hb₁).deriv
    change deriv f 0 = _ at hd
    simpa using hd
  have hf' : (fun t => t • f t) = fun t => coeffA (d t) v := by
    funext t
    simp only [f, g, d, b, p, coeffA, framedData, smul_smul]
    congr 1
    ring
  have he := offset_mul_taylor hU hf h hh
  change (fun t => t • f t) h = _ at he
  rw [hf', h₀, h₁, smul_zero, add_zero, smul_smul, mul_comm h lam] at he
  exact he

theorem rotate_inner (θ : ℝ) (u v : ℝ²) : ⟪rotate θ u, rotate θ v⟫_ℝ = ⟪u, v⟫_ℝ := by
  simp only [rotate_apply, rotR_apply, innerPlane, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (u 0 * v 0 + u 1 * v 1) * Real.sin_sq_add_cos_sq θ

end Framed

end GPFilament.NormalKernel
