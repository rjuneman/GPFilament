/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Conclusion.ZerosGeometry
public import GPFilament.Phase.SolidAngleAlgebra
public import GPFilament.Curve.AreaBasic

@[expose] public noncomputable section

open Set Function
open scoped ContDiff InnerProductSpace Matrix Topology

namespace GPFilament.TrueProfile

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def normalize (v : ℝ³) : ℝ³ := ‖v‖⁻¹ • v

theorem norm_normalize {v : ℝ³} (hv : v ≠ 0) : ‖normalize v‖ = 1 := by
  rw [normalize,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

theorem normalize_sub_le {u v : ℝ³} (hu : u ≠ 0) (hv : v ≠ 0) :
    ‖normalize u - normalize v‖ ≤ ‖v‖⁻¹ * (2*‖u-v‖) := by
  have H (a : ℝ³) (ha : a ≠ 0) : ‖a‖ • normalize a = a := by
    rw [normalize,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr ha),one_smul]
  have he : normalize u - normalize v = ‖v‖⁻¹ • ((u-v) + (‖v‖-‖u‖) • normalize u) := by
    have hi : ‖v‖⁻¹ * ‖v‖ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
    rw [sub_smul,H u hu,smul_add,smul_sub,smul_sub,smul_smul,hi,one_smul,← (show normalize v = ‖v‖⁻¹ • v from rfl)]
    abel
  rw [he,norm_smul,Real.norm_of_nonneg (by positivity)]
  gcongr
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_normalize hu,mul_one,Real.norm_eq_abs]
  linarith [((abs_norm_sub_norm_le v u).trans_eq (norm_sub_rev v u))]

def tangent (γ : ℝ → ℝ → ℝ³) (s t : ℝ) : ℝ³ := normalize (deriv (γ · t) s)

def projected (v a : ℝ³) : ℝ³ := a - ⟪v,a⟫_ℝ • v

def first (γ a : ℝ → ℝ → ℝ³) (s t : ℝ) : ℝ³ := normalize (projected (tangent γ s t) (a s t))

def second (γ a : ℝ → ℝ → ℝ³) (s t : ℝ) : ℝ³ := Field.cross (tangent γ s t) (first γ a s t)

theorem cross_bound (u v : ℝ³) : ‖Field.cross u v‖ ≤ ‖u‖*‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← real_inner_self_eq_norm_sq,SolidAngle.cross_inner_cross,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_comm v u]
  nlinarith [sq_nonneg ⟪u,v⟫_ℝ]

theorem cross_unit {u v : ℝ³} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : ⟪u,v⟫_ℝ = 0) : ‖Field.cross u v‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq,SolidAngle.cross_inner_cross,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hu,hv,h]
  norm_num

theorem frame_point {u v a b : ℝ³} (hu : u ≠ 0) (hv : 1/2 ≤ ‖v‖)
    (ha : ‖a‖ = 1) (hab : ⟪a,b⟫_ℝ = 0) (hc : Field.cross a b = normalize v)
    {δ : ℝ} (hδ : ‖u-v‖ ≤ δ) (hsmall : 4*δ < 1) :
    let U := normalize u
    let V := projected U a
    let A := normalize V
    let B := Field.cross U A
    V ≠ 0 ∧ Orthonormal ℝ ![A,B] ∧ Field.cross A B = U ∧ ‖A-a‖ ≤ 12*δ ∧ ‖B-b‖ ≤ 12*δ := by
  dsimp only
  let U := normalize u
  let V := projected U a
  let A := normalize V
  let B := Field.cross U A
  have hv' : v ≠ 0 := by intro h; norm_num [h] at hv
  have hU : ‖U‖ = 1 := norm_normalize hu
  have ht : ‖U-normalize v‖ ≤ 4*δ := by
    refine (normalize_sub_le hu hv').trans ?_
    have hi : ‖v‖⁻¹ ≤ 2 := (inv_le_comm₀ (by norm_num) (norm_pos_iff.mpr hv')).mp (by norm_num; exact hv)
    calc
      _ ≤ 2*(2*δ) := mul_le_mul hi (by gcongr) (by positivity) (by norm_num)
      _ = _ := by ring
  have hp : ‖V-a‖ ≤ 4*δ := by
    have H : ⟪U,a⟫_ℝ = ⟪U-normalize v,a⟫_ℝ := by
      rw [inner_sub_left,← hc,SolidAngle.inner_cross_self_left,sub_zero]
    rw [show V-a = -(⟪U,a⟫_ℝ • U) by unfold V projected; abel,
      norm_neg,norm_smul,Real.norm_eq_abs,hU,mul_one,H]
    simpa only [ha,mul_one] using (abs_real_inner_le_norm (U-normalize v) a).trans
      (mul_le_mul_of_nonneg_right ht (norm_nonneg a))
  have hV : V ≠ 0 := by
    intro he
    rw [he,zero_sub,norm_neg,ha] at hp
    linarith
  have hUA : ⟪U,A⟫_ℝ = 0 := by
    have H : ⟪U,V⟫_ℝ = 0 := by
      rw [show V = a - ⟪U,a⟫_ℝ • U from rfl,inner_sub_right,real_inner_smul_right,
        real_inner_self_eq_norm_sq,hU]
      ring
    change ⟪U, ‖V‖⁻¹ • V⟫_ℝ = 0
    rw [real_inner_smul_right,H,mul_zero]
  have hA : ‖A‖ = 1 := norm_normalize hV
  have hB : ‖B‖ = 1 := cross_unit hU hA hUA
  have hAB : ⟪A,B⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact SolidAngle.inner_cross_self_right _ _
  have hn : normalize a = a := by simp [normalize,ha]
  have ha' : a ≠ 0 := by intro h; simp [h] at ha
  have hAa : ‖A-a‖ ≤ 8*δ := by
    have H := normalize_sub_le hV ha'
    rw [hn,ha,inv_one,one_mul] at H
    exact H.trans (by linarith)
  have he : Field.cross (normalize v) a = b := by
    rw [← hc,Area.cross_cross,real_inner_self_eq_norm_sq,ha,show ⟪b,a⟫_ℝ = 0 from (real_inner_comm _ _).trans hab]
    simp
  change V ≠ 0 ∧ Orthonormal ℝ ![A,B] ∧ Field.cross A B = U ∧ _ ∧ _
  refine ⟨hV,?_ ,?_,by linarith [norm_nonneg (u-v)],?_⟩
  · rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hA,hB,hAB,show ⟪B,A⟫_ℝ = 0 from (real_inner_comm _ _).trans hAB]
  · change Field.cross A (Field.cross U A) = U
    rw [SolidAngle.cross_cross,real_inner_self_eq_norm_sq,hA,show ⟪A,U⟫_ℝ = 0 from (real_inner_comm _ _).trans hUA]
    simp
  · rw [← he,show B - Field.cross (normalize v) a =
        Field.cross U (A-a) + Field.cross (U-normalize v) a by
      unfold B
      rw [map_sub, map_sub, show (Field.cross U - Field.cross (normalize v)) a =
        Field.cross U a - Field.cross (normalize v) a from rfl]
      abel]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (cross_bound _ _) (cross_bound _ _)).trans ?_
    rw [hU,ha,one_mul,mul_one]
    linarith

theorem compare_frame {L T δ : ℝ} (hT : 0 < T) {γ c a b : ℝ → ℝ → ℝ³}
    (hγ : IsEmbeddedFamily L T γ) (_hc : IsEmbeddedFamily L T c)
    (hframe : IsOrientedNormalFrame L T c a b) (hsmall : 4*δ < 1)
    (hspeed : ∀ t ∈ Icc 0 T, ∀ s, 1/2 ≤ ‖deriv (c · t) s‖)
    (hclose : ∀ t ∈ Icc 0 T, ∀ s, ‖deriv (γ · t) s - deriv (c · t) s‖ ≤ δ) :
    IsOrientedNormalFrame L T γ (first γ a) (second γ a) ∧
      ∀ t ∈ Icc 0 T, ∀ s, ‖first γ a s t-a s t‖ ≤ 12*δ ∧ ‖second γ a s t-b s t‖ ≤ 12*δ := by
  have hpoint (t : ℝ) (ht : t ∈ Icc 0 T) (s : ℝ) := frame_point (hγ.deriv_ne_zero t ht s)
    (hspeed t ht s) ((hframe.orthonormal t ht s).1 0)
    ((hframe.orthonormal t ht s).2 (show (0:Fin 2) ≠ 1 by decide))
    (hframe.cross_eq t ht s) (hclose t ht s) hsmall
  have hτ : ContDiffOn ℝ ∞ (uncurry (tangent γ)) (univ ×ˢ Icc 0 T) := by
    have H := contDiffOn_deriv hT hγ.smooth
    have hn := H.norm ℝ fun z hz ↦ hγ.deriv_ne_zero z.2 hz.2 z.1
    exact (hn.inv fun z hz ↦ norm_ne_zero_iff.mpr (hγ.deriv_ne_zero z.2 hz.2 z.1)).smul H
  have hV : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ projected (tangent γ z.1 z.2) (a z.1 z.2))
      (univ ×ˢ Icc 0 T) :=
    hframe.smooth.1.sub ((hτ.inner ℝ hframe.smooth.1).smul hτ)
  have hA : ContDiffOn ℝ ∞ (uncurry (first γ a)) (univ ×ˢ Icc 0 T) := by
    have hn := hV.norm ℝ fun z hz ↦ (hpoint z.2 hz.2 z.1).1
    exact (hn.inv fun z hz ↦ norm_ne_zero_iff.mpr (hpoint z.2 hz.2 z.1).1).smul hV
  have hB : ContDiffOn ℝ ∞ (uncurry (second γ a)) (univ ×ˢ Icc 0 T) :=
    (Field.cross.contDiff.comp_contDiffOn hτ).clm_apply hA
  refine ⟨⟨⟨hA,hB⟩,?_,fun t ht s ↦ (hpoint t ht s).2.1,fun t ht s ↦ (hpoint t ht s).2.2.1⟩,
    fun t ht s ↦ (hpoint t ht s).2.2.2⟩
  intro t ht
  have hp (s : ℝ) : tangent γ (s+L) t = tangent γ s t := by
    unfold tangent
    congr 1
    exact (deriv_comp_add_const (γ · t) L s).symm.trans
      (congrArg (fun f ↦ deriv f s) (funext (hγ.periodic t ht)))
  have ha (s : ℝ) : first γ a (s+L) t = first γ a s t := by
    simp only [first,hp,(hframe.periodic t ht).1 s]
  exact ⟨ha,fun s ↦ by simp only [second,hp,ha]⟩

end GPFilament.TrueProfile
