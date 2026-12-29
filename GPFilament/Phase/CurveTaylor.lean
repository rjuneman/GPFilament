/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.ParametricIntegral
public import GPFilament.Curve.Coefficients
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # Taylor coefficients for the curve and the moving normal frame -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace Interval

namespace GPFilament.PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def weightedAverage (f : ℝ → E) (k : ℕ) (s h : ℝ) : E :=
  ∫ t in (0 : ℝ)..1, (1-t)^k • f (s+t*h)

/-- An integration by parts gives one more order of spatial Taylor expansion. -/
theorem weightedAverage_step {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (k : ℕ) (s h : ℝ) :
    weightedAverage f k s h =
      ((k+1 : ℝ)⁻¹) • (f s + h • weightedAverage (deriv f) (k+1) s h) := by
  let u (t : ℝ) := (1-t)^(k+1)
  let v (t : ℝ) := f (s+t*h)
  have hu (t : ℝ) : HasDerivAt u (-(k+1:ℝ)*(1-t)^k) t := by
    have H := ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).pow (k+1)
    refine H.congr_deriv ?_
    simp only [Nat.cast_add,Nat.cast_one,Pi.sub_apply,id_eq,Nat.add_sub_cancel,zero_sub]
    ring
  have hv (t : ℝ) : HasDerivAt v (h • deriv f (s+t*h)) t := by
    have H := (hasDerivAt_const t s).add ((hasDerivAt_id t).mul_const h)
    have H' : HasDerivAt (fun t : ℝ ↦ s+t*h) h t := by
      refine H.congr_deriv ?_
      simp
    exact ((hf.differentiable (by simp) _).hasDerivAt.scomp t H')
  have hc : Continuous (fun t : ℝ ↦ deriv f (s+t*h)) :=
    (hf.deriv' (n := ∞)).continuous.comp (by fun_prop)
  have H := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivAt
    (a := 0) (b := 1)
    (continuous_iff_continuousAt.mpr fun t ↦ (hu t).continuousAt).continuousOn
    (continuous_iff_continuousAt.mpr fun t ↦ (hv t).continuousAt).continuousOn
    (fun t _ ↦ hu t) (fun t _ ↦ hv t)
    ((by fun_prop : Continuous (fun t : ℝ ↦ -(k+1:ℝ)*(1-t)^k)).intervalIntegrable _ _)
    ((continuous_const.smul hc).intervalIntegrable _ _)
  have hl (t : ℝ) : u t • (h • deriv f (s+t*h)) = h • (u t • deriv f (s+t*h)) := by
    rw [smul_smul,smul_smul,mul_comm (u t)]
  have hr (t : ℝ) : (-(k+1:ℝ)*(1-t)^k) • v t = -(k+1:ℝ) • ((1-t)^k • v t) := by
    rw [smul_smul]
  simp_rw [hl, hr, intervalIntegral.integral_smul] at H
  have h₀ : u 0 = 1 := by simp [u]
  have h₁ : u 1 = 0 := by simp [u]
  rw [h₁,h₀,zero_smul,one_smul,zero_sub] at H
  change h • weightedAverage (deriv f) (k+1) s h =
    -v 0 - (-(k+1:ℝ)) • weightedAverage f k s h at H
  have hv₀ : v 0 = f s := by simp [v]
  rw [hv₀] at H
  have hp : (k + 1 : ℝ) ≠ 0 := by positivity
  calc
    _ = (k+1 : ℝ)⁻¹ • ((k+1:ℝ) • weightedAverage f k s h) := by
      rw [smul_smul,inv_mul_cancel₀ hp,one_smul]
    _ = _ := by congr 1; rw [H]; module

theorem curve_taylor {c : ℝ → ℝ³} (hc : ContDiff ℝ ∞ c) (s h : ℝ) :
    c (s+h)-c s = h • deriv c s + (h^2/2) • deriv (deriv c) s +
      h^3 • ((1/2:ℝ) • weightedAverage (deriv (deriv (deriv c))) 2 s h) := by
  have h0 := dividedDiff_eq hc s h
  have hD : dividedDiff c s h = weightedAverage (deriv c) 0 s h := by
    simp [dividedDiff,weightedAverage]
  rw [hD] at h0
  rw [← h0, weightedAverage_step (Field.smooth_deriv hc) 0,
    weightedAverage_step (Field.smooth_deriv (Field.smooth_deriv hc)) 1]
  norm_num only [Nat.cast_zero, Nat.cast_one, zero_add, inv_one, one_smul,
    one_add_one_eq_two]
  module

theorem tangent_taylor {c : ℝ → ℝ³} (hc : ContDiff ℝ ∞ c) (s h : ℝ) :
    deriv c (s+h) = deriv c s + h • deriv (deriv c) s +
      h^2 • weightedAverage (deriv (deriv (deriv c))) 1 s h := by
  have h0 := dividedDiff_eq (Field.smooth_deriv hc) s h
  have hD : dividedDiff (deriv c) s h = weightedAverage (deriv (deriv c)) 0 s h := by
    simp [dividedDiff,weightedAverage]
  rw [hD] at h0
  rw [weightedAverage_step (Field.smooth_deriv (Field.smooth_deriv hc)) 0] at h0
  norm_num only [Nat.cast_zero,zero_add,inv_one,one_smul] at h0
  have he : deriv c (s+h) - deriv c s =
      h • deriv (deriv c) s + h^2 • weightedAverage (deriv (deriv (deriv c))) 1 s h := by
    rw [← h0]
    module
  simpa only [add_assoc] using (sub_eq_iff_eq_add'.mp he)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [CompleteSpace E] in
/-- Averaging a family with a smooth weight is smooth in the base point and offset. -/
theorem param_average_smooth {f : ℝ → P → E} {K : Set P}
    (hK : Convex ℝ K) (hu : UniqueDiffOn ℝ K)
    (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ K)) {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) :
    ContDiffOn ℝ ∞ (fun p : (ℝ × P) × ℝ ↦ ∫ t in (0:ℝ)..1, w t • f (p.1.1+t*p.2) p.1.2)
      ((univ ×ˢ K) ×ˢ univ) := by
  let S : Set ((ℝ × P) × ℝ) := (univ ×ˢ K) ×ˢ univ
  let A (q : ((ℝ × P) × ℝ) × ℝ) : ℝ × P := (q.1.1.1+q.2*q.1.2,q.1.1.2)
  have hc : ContDiff ℝ ∞ A := by unfold A; fun_prop
  have hm : MapsTo A (S ×ˢ Icc 0 1) (univ ×ˢ K) := fun _ h ↦ ⟨mem_univ _,h.1.1.2⟩
  have hd : ContDiff ℝ ∞ (fun q : ((ℝ × P) × ℝ) × ℝ ↦ w q.2) := hw.comp contDiff_snd
  have H : ContDiffOn ℝ ∞
      (uncurry fun (p : (ℝ × P) × ℝ) (t : ℝ) ↦ w t • f (p.1.1+t*p.2) p.1.2) (S ×ˢ Icc 0 1) :=
    hd.contDiffOn.smul (hf.comp hc.contDiffOn hm)
  have hs : Convex ℝ S := (convex_univ.prod hK).prod convex_univ
  have hsu : UniqueDiffOn ℝ (S ∩ univ) := by
    rw [inter_univ]
    exact (uniqueDiffOn_univ.prod hu).prod uniqueDiffOn_univ
  have h := interval_integral_contDiffOn hs isOpen_univ hsu (by norm_num : (0:ℝ) < 1)
    (F := fun p t ↦ w t • f (p.1.1+t*p.2) p.1.2)
    (by simpa only [inter_univ] using H)
  simpa only [inter_univ] using h

omit [CompleteSpace E] in
/-- Taylor remainders of a family are smooth jointly in the base point and the offset. -/
theorem weightedAverage_family_smooth {f : ℝ → P → E} {K : Set P}
    (hK : Convex ℝ K) (hu : UniqueDiffOn ℝ K)
    (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ K)) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun p : (ℝ × P) × ℝ ↦ weightedAverage (f · p.1.2) k p.1.1 p.2)
      ((univ ×ˢ K) ×ˢ univ) :=
  param_average_smooth hK hu hf (w := fun t ↦ (1-t)^k) (by fun_prop)

omit [CompleteSpace E] in
/-- Bounds for the averaged Taylor coefficients in the base variables. The fixed
offset does not cost any additional spatial or parameter derivatives. -/
theorem weightedAverage_family_bound {f : ℝ → P → E} {K : Set P}
    (hK : Convex ℝ K) (hu : UniqueDiffOn ℝ K)
    (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ K)) (k i : ℕ) {C : ℝ} (_hC : 0 ≤ C)
    (hb : ∀ x ∈ univ ×ˢ K, ‖iteratedFDerivWithin ℝ i (uncurry f) (univ ×ˢ K) x‖ ≤ C)
    (h : ℝ) (x : ℝ × P) (hx : x ∈ univ ×ˢ K) :
    ‖iteratedFDerivWithin ℝ i
      (fun p : ℝ × P ↦ weightedAverage (f · p.2) k p.1 h) (univ ×ˢ K) x‖ ≤ C := by
  let S : Set (ℝ × P) := univ ×ˢ K
  let T (t : ℝ) : (ℝ × P) →ᴬ[ℝ] (ℝ × P) :=
    { toFun := fun p ↦ (p.1+t*h,p.2)
      linear := LinearMap.id
      map_vadd' := fun p q ↦ by
        change ((q.1+p.1)+t*h,q.2+p.2) = (q.1+(p.1+t*h),q.2+p.2)
        rw [add_assoc]
      cont := by fun_prop }
  have hs : Convex ℝ S := convex_univ.prod hK
  have hsu : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hu
  let F (p : ℝ × P) (t : ℝ) := (1-t)^k • f (p.1+t*h) p.2
  have hF : ContDiffOn ℝ ∞ (uncurry F) (S ×ˢ Icc 0 1) := by
    let A (q : (ℝ × P) × ℝ) : ℝ × P := (q.1.1+q.2*h,q.1.2)
    have hA : ContDiff ℝ ∞ A := by unfold A; fun_prop
    have hm : MapsTo A (S ×ˢ Icc 0 1) S := fun _ h ↦ ⟨mem_univ _,h.1.2⟩
    have hw : ContDiff ℝ ∞ (fun q : (ℝ × P) × ℝ ↦ (1-q.2)^k) := by fun_prop
    exact hw.contDiffOn.smul (hf.comp hA.contDiffOn hm)
  have he := interval_integral_taylor (F := F) hs (U := univ) isOpen_univ
    (by simpa only [inter_univ] using hsu) (by norm_num : (0:ℝ) < 1)
    (by simpa only [inter_univ] using (hF.of_le (show (i:ℕ∞ω) ≤ ∞ by simp)))
  rw [inter_univ] at he
  have he' := he.eq_iteratedFDerivWithin_of_uniqueDiffOn le_rfl hsu hx
  change _ = iteratedFDerivWithin ℝ i _ S x at he'
  change ‖iteratedFDerivWithin ℝ i (fun x ↦ ∫ t in (0:ℝ)..1, F x t) S x‖ ≤ _
  rw [← he']
  have hb' (t : Icc (0:ℝ) 1) :
      ‖(iteratedFDerivWithin ℝ i (uncurry F) ((S ∩ univ) ×ˢ Icc 0 1) (x,t.val)).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.inl ℝ (ℝ × P) ℝ)‖ ≤ C := by
    simp only [inter_univ]
    let A := freezeRight (H := ℝ × P) t.val
    have hmaps : MapsTo A S (S ×ˢ Icc 0 1) := fun _ hp ↦ ⟨hp,t.property⟩
    have hA := affine_iterated A (hsu.prod (uniqueDiffOn_Icc (by norm_num))) hsu hmaps hx
      (hF.of_le (show (i:ℕ∞ω) ≤ ∞ by simp))
    have ht : A x = (x,t.val) := rfl
    rw [ht] at hA
    change iteratedFDerivWithin ℝ i (uncurry F ∘ A) S x =
      (iteratedFDerivWithin ℝ i (uncurry F) (S ×ˢ Icc 0 1) (x,t.val)).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.inl ℝ (ℝ × P) ℝ) at hA
    rw [← hA]
    have hm : MapsTo (T t) S S := fun _ hp ↦ ⟨mem_univ _,hp.2⟩
    have hsmooth := hf.comp (T t).contDiff.contDiffOn hm
    change ‖iteratedFDerivWithin ℝ i ((1-t.val)^k • (uncurry f ∘ T t)) S x‖ ≤ C
    rw [iteratedFDerivWithin_const_smul_apply ((hsmooth.of_le (show (i:ℕ∞ω) ≤ ∞ by simp)) x hx) hsu hx,
      norm_smul]
    have hh : ‖iteratedFDerivWithin ℝ i (uncurry f ∘ T t) S x‖ ≤ C := by
      apply (affine_iterated_bound (T t) hsu hsu hm hx (hf.of_le (by simp))).trans
      have hnorm : ‖(T t).contLinear‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hnorm)).trans
        (hb _ (hm hx))
    have hw : ‖(1-t.val)^k‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr t.property.2) _)]
      exact pow_le_one₀ (sub_nonneg.mpr t.property.2) (by linarith [t.property.1])
    exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans hh
  have H := norm_integral_le_of_norm_le_const
    (μ := Field.intervalMeasure (a := (0:ℝ)) (b := 1))
    (Filter.Eventually.of_forall (fun t ↦ by simpa only [inter_univ] using hb' t))
  refine H.trans_eq ?_
  have hmass := Field.integral_intervalMeasure (a := (0:ℝ)) (b := 1) zero_le_one (fun _ ↦ (1:ℝ))
  rw [integral_const,intervalIntegral.integral_const] at hmass
  simp at hmass
  simp [hmass]

end GPFilament.PhaseKernel

end
