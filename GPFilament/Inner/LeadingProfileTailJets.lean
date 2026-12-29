/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.LeadingProfileTailOrders
import all GPFilament.Planar.RadialWeights
import all GPFilament.Planar.CoreEstimate

@[expose] public noncomputable section

open MeasureTheory Set Filter Function InnerProductSpace
open scoped Real ContDiff InnerProductSpace Laplacian Topology Matrix

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace LeadingProfile

private theorem radial_to_cartesian_point (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {g : ℝ → ℝ} {A a : ℝ}, ContDiffOn ℝ ∞ g (Ioi 0) →
      ∀ x : ℝ², 1 ≤ ‖x‖ →
        (∀ j ≤ n, |iteratedDeriv j g ‖x‖| ≤ A * ‖x‖^(a-j)) →
        ‖iteratedFDeriv ℝ n (fun y => g ‖y‖) x‖ ≤ C * A * ‖x‖ ^ (a - n) := by
  obtain ⟨B, hB, hjet⟩ := exists_norm_jet_bound n
  refine ⟨n.factorial * B ^ n, by positivity, fun {g A a} hg x hx hbound => ?_⟩
  let r := ‖x‖
  have hr : 0 < r := zero_lt_one.trans_le hx
  let S : ℝ² →L[ℝ] ℝ² := r⁻¹ • ContinuousLinearMap.id ℝ ℝ²
  let T : ℝ →L[ℝ] ℝ := r • ContinuousLinearMap.id ℝ ℝ
  let f := (fun y : ℝ² => ‖y‖) ∘ S
  let v := g ∘ T
  have hS y : S y = r⁻¹ • y := rfl
  have hT t : T t = r * t := by simp [T, smul_eq_mul]
  have hSx : ‖S x‖ = 1 := by rw [hS, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
  have hgf : v ∘ f = fun y => g ‖y‖ := by
    funext y
    change g (T ‖S y‖) = _
    rw [hT, hS, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  have hS' : ‖S‖ ≤ r⁻¹ := by
    unfold S
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hr.le) ContinuousLinearMap.norm_id_le
  have hT' : ‖T‖ ≤ r := by
    unfold T
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le ContinuousLinearMap.norm_id_le
  let U : Set ℝ² := S ⁻¹' {0}ᶜ
  let V : Set ℝ := T ⁻¹' Ioi 0
  have hU₀ : IsOpen ({0}ᶜ : Set ℝ²) := isClosed_singleton.isOpen_compl
  have hU : IsOpen U := hU₀.preimage S.continuous
  have hV : IsOpen V := isOpen_Ioi.preimage T.continuous
  have hs : S x ∈ ({0}ᶜ : Set ℝ²) :=
    mem_compl_singleton_iff.mpr (norm_pos_iff.mp (show 0 < ‖S x‖ by rw [hSx]; exact one_pos))
  have hmap : MapsTo f U V := by
    intro y hy
    change 0 < T ‖S y‖
    rw [hT]
    exact mul_pos hr (norm_pos_iff.mpr (mem_compl_singleton_iff.mp hy))
  have hnorm : ContDiffOn ℝ ∞ (fun y : ℝ² => ‖y‖) {0}ᶜ := fun y hy =>
    (contDiffAt_norm ℝ (mem_compl_singleton_iff.mp hy)).contDiffWithinAt
  have hfc := hnorm.comp_continuousLinearMap S
  have hvc := hg.comp_continuousLinearMap T
  have hxU : x ∈ U := hs
  have hTfx : T (f x) = r := by change T ‖S x‖ = _; rw [hSx, hT, mul_one]
  have houter j (hj : j ≤ n) : ‖iteratedFDerivWithin ℝ j v V (f x)‖ ≤ A * r ^ a := by
    have hh := norm_iteratedFDeriv_comp_linear_le isOpen_Ioi (hg.of_le (by simp : (j : ℕ∞ω) ≤ ∞)) T
      (show T (f x) ∈ Ioi 0 by rw [hTfx]; exact hr)
    rw [iteratedFDerivWithin_of_isOpen _ hV (hmap hxU)]
    rw [hTfx] at hh
    simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at hh ⊢
    refine hh.trans ((mul_le_mul (hbound j hj) (pow_le_pow_left₀ (norm_nonneg _) hT' j)
      (pow_nonneg (norm_nonneg _) _) ((abs_nonneg _).trans (hbound j hj))).trans_eq ?_)
    rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hr, sub_add_cancel]
  have hinner j (hj : 1 ≤ j) (hjn : j ≤ n) : ‖iteratedFDerivWithin ℝ j f U x‖ ≤ (B / r) ^ j := by
    rw [iteratedFDerivWithin_of_isOpen _ hU hxU]
    refine (norm_iteratedFDeriv_comp_linear_le hU₀ (hnorm.of_le (by simp : (j : ℕ∞ω) ≤ ∞)) S hs).trans ?_
    have hBp : B ≤ B ^ j := by simpa only [pow_one] using (pow_le_pow_right₀ hB hj)
    exact (mul_le_mul ((hjet j hjn _ hSx).trans hBp) (pow_le_pow_left₀ (norm_nonneg _) hS' j)
      (pow_nonneg (norm_nonneg _) _) (by positivity)).trans_eq (by rw [div_eq_mul_inv, mul_pow])
  have hh := norm_iteratedFDerivWithin_comp_le hvc hfc (by simp : (n : ℕ∞ω) ≤ ∞)
    hV.uniqueDiffOn hU.uniqueDiffOn hmap hxU houter hinner
  rw [iteratedFDerivWithin_of_isOpen _ hU hxU, hgf] at hh
  refine hh.trans_eq ?_
  calc
    _ = n.factorial * B ^ n * A * (r ^ a * r ^ (-(n : ℝ))) := by
      rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast r n, ← Real.rpow_neg hr.le]
      ring
    _ = _ := by rw [← Real.rpow_add hr, sub_eq_add_neg]


theorem logNorm_order (n : ℕ) :
    ∃ B ≥ 0, ∀ j ≤ n, ∀ y : ℝ², 1 ≤ ‖y‖ →
      ‖iteratedFDeriv ℝ j (fun y : ℝ² ↦ Real.log ‖y‖) y‖ ≤
        B * (1 + Real.log ‖y‖) * ‖y‖^(0-j:ℝ) := by
  obtain ⟨A,hA,hP⟩ := exists_rpow_radialOrder n (-1)
  choose C hC hC' using fun j : Fin (n+1) ↦ radial_to_cartesian_point (j:ℕ)
  let D := ∑ j : Fin (n+1), C j
  have hD : 0 ≤ D := Finset.sum_nonneg (fun _ _ ↦ hC _)
  let K := max 1 A
  have hK : 0 ≤ K := zero_le_one.trans (le_max_left ..)
  refine ⟨D*K,by positivity,fun j hj y hy ↦ ?_⟩
  let l : Fin (n+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  have hR : ∀ i ≤ j, |iteratedDeriv i Real.log ‖y‖| ≤
      (K*(1+Real.log ‖y‖))*‖y‖^(0-i:ℝ) := by
    intro i hi
    have hl := Real.log_nonneg hy
    cases i with
    | zero =>
      simp only [iteratedDeriv_zero, Nat.cast_zero,sub_zero, Real.rpow_zero,mul_one,abs_of_nonneg hl]
      exact (le_add_of_nonneg_left zero_le_one).trans (le_mul_of_one_le_left (by positivity) (le_max_left ..))
    | succ i =>
      rw [iteratedDeriv_succ', Real.deriv_log']
      have H := hP i (by omega) ‖y‖ hy
      simp only [Real.rpow_neg_one] at H
      refine H.trans ?_
      rw [show (0:ℝ)-(i.succ:ℕ) = -1-i by push_cast; ring]
      exact mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_mul_of_one_le_right hK (by linarith))) (by positivity)
  have H := hC' l (A := K*(1+Real.log ‖y‖)) (a := 0)
    (Real.contDiffOn_log.mono (fun _ hr ↦ ne_of_gt hr)) y hy hR
  exact H.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ ↦ hC j) (Finset.mem_univ l))
      (show 0 ≤ K*(1+Real.log ‖y‖) by have := Real.log_nonneg hy; positivity))
    (by positivity)).trans_eq (by ring))

private theorem logNorm_smooth : ContDiffOn ℝ ∞ (fun y : ℝ² ↦ Real.log ‖y‖) {0}ᶜ := by
  intro y hy
  have hy' := mem_compl_singleton_iff.mp hy
  exact ((Real.contDiffAt_log.mpr (norm_ne_zero_iff.mpr hy')).comp y (contDiffAt_norm ℝ hy')).contDiffWithinAt

theorem tailPhaseMode_bounds (n : ℕ) :
    ∃ A ≥ 0, ∀ j ≤ n, ∀ a y : ℝ², 1 ≤ ‖y‖ →
      ‖iteratedFDeriv ℝ j (radialPhase tailPhase a) y‖ ≤
        A * ‖a‖ * ‖y‖^(-1-j:ℝ) * (1+Real.log ‖y‖)^2 ∧
      ‖iteratedFDeriv ℝ j (radialPhase tailAmplitude a) y‖ ≤
        A * ‖a‖ * ‖y‖^(-1-j:ℝ) * (1+Real.log ‖y‖)^2 := by
  obtain ⟨B,hB,hB'⟩ := logNorm_order n
  obtain ⟨C,hC,hC'⟩ := exists_radialPhase_order n
  obtain ⟨A,hA,hP⟩ := inv_nat_pow_order n 1 |>.2
  have hP' : HasRadialOrder n A (-1) (fun r : ℝ ↦ r⁻¹) := by simpa using hP
  let U : Set ℝ² := {0}ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  let F (a y : ℝ²) := radialPhase (fun r ↦ r⁻¹) a y
  let L (y : ℝ²) := Real.log ‖y‖
  have hF (a : ℝ²) : ContDiffOn ℝ ∞ (F a) U := fun _ hy ↦
    (radialPhase_smoothAt (contDiffOn_id.inv (fun _ hr ↦ ne_of_gt hr)) a
      (mem_compl_singleton_iff.mp hy)).contDiffWithinAt
  have hL : ContDiffOn ℝ ∞ L U := logNorm_smooth
  let D := (2:ℝ)^n * B * (C*A)
  let E := max D ((2:ℝ)^n * B * D)
  refine ⟨E,le_trans (by positivity : 0 ≤ D) (le_max_left ..),fun j hj a y hy ↦ ?_⟩
  let r := ‖y‖
  let l := 1 + Real.log r
  have hp : 0 < r := zero_lt_one.trans_le hy
  have hl : 1 ≤ l := by dsimp [l]; linarith [Real.log_nonneg hy]
  have hyU : y ∈ U := mem_compl_singleton_iff.mpr (norm_pos_iff.mp hp)
  have h₁ (i : ℕ) (hi : i ≤ n) : ‖iteratedFDeriv ℝ i L y‖ ≤ (B*l)*r^(0-i:ℝ) := hB' i hi y hy
  have h₂ (i : ℕ) (hi : i ≤ n) : ‖iteratedFDeriv ℝ i (F a) y‖ ≤ (C*A*‖a‖)*r^(-1-i:ℝ) :=
    hC' hA (contDiffOn_id.inv (fun _ hr ↦ ne_of_gt hr)) hP' a i hi y hy
  have h₃ (i : ℕ) (hi : i ≤ n) : ‖iteratedFDeriv ℝ i (fun z ↦ L z * F a z) y‖ ≤
      (D*‖a‖*l)*r^(-1-i:ℝ) := by
    have H := Matching.product_jet (n := i) hU hL (hF a) hyU hp
      (by positivity : 0 ≤ B*l) (by positivity : 0 ≤ C*A*‖a‖)
      (fun q hq ↦ h₁ q (hq.trans hi)) (fun q hq ↦ h₂ q (hq.trans hi))
    refine H.trans ?_
    have hpow : (2:ℝ)^i ≤ 2^n := pow_le_pow_right₀ (by norm_num) hi
    calc
      _ ≤ (2:ℝ)^n * (B*l) * (C*A*‖a‖) * r^(0+(-1)-i:ℝ) := by gcongr
      _ = _ := by rw [zero_add]; dsimp [D]; ring
  have h₄ : ‖iteratedFDeriv ℝ j (fun z ↦ L z * (L z * F a z)) y‖ ≤
      E * ‖a‖ * r^(-1-j:ℝ)*l^2 := by
    have H := Matching.product_jet (n := j) hU hL (hL.mul (hF a)) hyU hp
      (by positivity : 0 ≤ B*l) (by positivity : 0 ≤ D*‖a‖*l)
      (fun q hq ↦ h₁ q (hq.trans hj)) (fun q hq ↦ h₃ q (hq.trans hj))
    refine H.trans ?_
    have hpow : (2:ℝ)^j ≤ 2^n := pow_le_pow_right₀ (by norm_num) hj
    calc
      _ ≤ (2:ℝ)^n * (B*l) * (D*‖a‖*l) * r^(0+(-1)-j:ℝ) := by gcongr
      _ = ((2:ℝ)^n*B*D)*‖a‖*r^(-1-j:ℝ)*l^2 := by rw [zero_add]; ring
      _ ≤ _ := by gcongr; exact le_max_right ..
  have he : radialPhase tailPhase a = (-1/2:ℝ) • fun z ↦ L z * (L z * F a z) := by
    funext z
    simp only [radialPhase, tailPhase, L, F, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_inv]
    ring
  have he' : radialPhase tailAmplitude a = (-1/2:ℝ) • fun z ↦ L z * F a z := by
    funext z
    simp only [radialPhase, tailAmplitude, L, F, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_inv]
    ring
  rw [he,he',iteratedFDeriv_const_smul_apply (((hL.mul (hL.mul (hF a))).contDiffAt (hU.mem_nhds hyU)).of_le
    (by simp)),iteratedFDeriv_const_smul_apply (((hL.mul (hF a)).contDiffAt (hU.mem_nhds hyU)).of_le (by simp))]
  simp only [norm_smul, Real.norm_eq_abs]
  have hhalf : |(-1/2:ℝ)| ≤ 1 := by norm_num
  refine ⟨(mul_le_of_le_one_left (norm_nonneg _) hhalf).trans h₄,
    (mul_le_of_le_one_left (norm_nonneg _) hhalf).trans ((h₃ j hj).trans ?_)⟩
  calc
    _ ≤ E*‖a‖*l*r^(-1-j:ℝ) := by gcongr; exact le_max_left ..
    _ = E*‖a‖*r^(-1-j:ℝ)*l := by ring
    _ ≤ _ := by gcongr; nlinarith

end LeadingProfile
end GPFilament
