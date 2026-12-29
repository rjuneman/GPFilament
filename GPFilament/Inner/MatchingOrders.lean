/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.MatchingCutoff
public import GPFilament.Planar.InverseLow
import GPFilament.Planar.InverseCorrection
import all GPFilament.Planar.InverseKernelWeights
import all GPFilament.Planar.RadialDerivatives

/-! # Weighted jet estimates for matching sources and solutions -/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Function
open scoped ContDiff InnerProductSpace Real Topology

namespace GPFilament.Matching

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem product_jet {F : Type*} [NormedRing F] [NormedAlgebra ℝ F]
    {f g : ℝ² → F} {U : Set ℝ²} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U) {x : ℝ²} (hx : x ∈ U) {n : ℕ}
    {r a b A B : ℝ} (hr : 0 < r) (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (h₁ : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ ≤ A * r ^ (a-i))
    (h₂ : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g x‖ ≤ B * r ^ (b-i)) :
    ‖iteratedFDeriv ℝ n (fun x ↦ f x * g x) x‖ ≤ (2:ℝ)^n * A * B * r ^ (a+b-n) := by
  have H := norm_iteratedFDerivWithin_mul_le hf hg hU.uniqueDiffOn hx (n := n) (by simp)
  simp_rw [iteratedFDerivWithin_of_isOpen _ hU hx] at H
  refine H.trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * (A * B * r ^ (a+b-n)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hej := Nat.cast_sub (R := ℝ) hin
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (mul_le_mul (h₁ i hin) (h₂ (n-i) (Nat.sub_le ..)) (norm_nonneg _) (by positivity)).trans_eq ?_
      rw [show (A*r^(a-(i:ℝ)))*(B*r^(b-((n-i:ℕ):ℝ))) =
          A*B*(r^(a-(i:ℝ))*r^(b-((n-i:ℕ):ℝ))) by ring, ← Real.rpow_add hr, hej]
      congr 2
      ring
    _ = _ := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      push_cast
      ring

theorem cutoff_jets (n : ℕ) : ∃ D : ℝ, 0 ≤ D ∧
    ∀ {R : ℝ}, 0 < R → ∀ i ≤ n, ∀ x : ℝ²,
      ‖iteratedFDeriv ℝ i (matchingCutoff R) x‖ ≤ D * (R⁻¹)^i := by
  have hc := cutoff_smooth 1
  have hb (j : Fin (n+1)) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ²,
      ‖iteratedFDeriv ℝ (j:ℕ) (matchingCutoff 1) x‖ ≤ B := by
    obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : ℝ²) 1).exists_bound_of_continuousOn
      (hc.continuous_iteratedFDeriv (m := (j:ℕ)) (by simp)).continuousOn
    refine ⟨max B 0,le_max_right ..,fun x ↦ ?_⟩
    by_cases hx : ‖x‖ ≤ 1
    · exact (hB _ (mem_closedBall_zero_iff.mpr hx)).trans (le_max_left ..)
    · have hlt : (15:ℝ)/16 * 1 < ‖x‖ := by linarith [lt_of_not_ge hx]
      have he : matchingCutoff 1 =ᶠ[𝓝 x] (0 : ℝ² → ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hlt] with y hy
        exact cutoff_zero one_pos hy.le
      rw [(he.iteratedFDeriv ℝ (j:ℕ)).eq_of_nhds,iteratedFDeriv_zero,Pi.zero_apply,norm_zero]
      exact le_max_right .. 
  choose B hB hb using hb
  let D := ∑ j : Fin (n+1), B j
  have hD : 0 ≤ D := Finset.sum_nonneg fun j _ ↦ hB j
  refine ⟨D,hD,fun {R} hR i hi x ↦ ?_⟩
  let L : ℝ² →L[ℝ] ℝ² := R⁻¹ • ContinuousLinearMap.id ℝ ℝ²
  have hdef : matchingCutoff R = matchingCutoff 1 ∘ L := by
    funext y
    have hL : ‖L y‖ = ‖y‖ / R := by
      change ‖R⁻¹ • y‖ = _
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hR.le),div_eq_mul_inv,mul_comm]
    simp only [Function.comp_apply, matchingCutoff, hL, div_one]
  have hLnorm : ‖L‖ ≤ R⁻¹ := by
    calc
      ‖L‖ = R⁻¹ * ‖ContinuousLinearMap.id ℝ ℝ²‖ := by
        change ‖R⁻¹ • ContinuousLinearMap.id ℝ ℝ²‖ = _
        rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
      _ ≤ _ := by simp
  rw [hdef,L.iteratedFDeriv_comp_right hc x (by simp)]
  have he := (iteratedFDeriv ℝ i (matchingCutoff 1) (L x)).norm_compContinuousLinearMap_le (fun _ ↦ L)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at he
  let j : Fin (n+1) := ⟨i,Nat.lt_succ_of_le hi⟩
  exact he.trans (mul_le_mul ((hb j (L x)).trans (Finset.single_le_sum (fun k _ ↦ hB k) (Finset.mem_univ j)))
    (pow_le_pow_left₀ (norm_nonneg _) hLnorm i) (by positivity) hD)

theorem cutoff_source_order {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {R A : ℝ} {h : ℝ² → ℂ} {g : planarSource},
      8 ≤ R → IsMatchingSource w R n A h →
      (∀ y, (g : ℝ² → ℂ) y = -(matchingCutoff R y : ℂ) * h y) →
      HasOrder w n (B * A * (1 + Real.log R)^2) (-2) (-1) 0 g := by
  obtain ⟨D,hD,hD'⟩ := cutoff_jets n
  let B := (2:ℝ)^n * D
  have hB : 0 ≤ B := by positivity
  refine ⟨B,hB,fun {R A h g} hR hh hg ↦ ?_⟩
  have hR₀ : 0 < R := by linarith
  have hA := source_nonneg hh
  have hJ : 1 ≤ (1 + Real.log R)^2 := by
    have := Real.log_nonneg (show 1 ≤ R by linarith)
    nlinarith
  let u := fun y : ℝ² ↦ -matchingCutoff R y
  have hu : ContDiff ℝ ∞ u := (cutoff_smooth R).neg
  have huv : ∀ i ≤ n, ∀ x : ℝ², ‖iteratedFDeriv ℝ i u x‖ ≤ D * (R⁻¹)^i := by
    intro i hi x
    change ‖iteratedFDeriv ℝ i (-matchingCutoff R) x‖ ≤ _
    simpa only [iteratedFDeriv_neg, Pi.neg_apply, norm_neg] using hD' hR₀ i hi x
  have hnegc : ∀ i ≤ n, ∀ x : ℝ², ‖iteratedFDeriv ℝ i (fun y ↦ (u y : ℂ)) x‖ ≤ D * (R⁻¹)^i := by
    intro i hi x
    have H := Complex.ofRealCLM.norm_iteratedFDeriv_comp_left (f := u) (x := x)
      (hu.contDiffAt.of_le (by simp : (i : ℕ∞ω) ≤ ∞)) le_rfl
    exact H.trans ((mul_le_mul_of_nonneg_right Complex.ofRealCLM_norm.le (norm_nonneg _)).trans
      ((one_mul _).trans_le (huv i hi x)))
  have hbpow (j : ℕ) (hj : j ≤ n) : (2:ℝ)^j * D ≤ B :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hD
  have hcomp (p : ℂ →L[ℝ] ℝ) (s : ℝ)
      (hp : ∀ c : ℝ, ∀ z : ℂ, p ((c:ℂ)*z) = c*p z)
      (hhp : ∀ j ≤ n, ∀ x, 1 ≤ ‖x‖ → ‖x‖ < R →
        ‖iteratedFDeriv ℝ j (fun y ↦ p (GLSolvability.psi w h y)) x‖ ≤
          A * ‖x‖ ^ (s-j) * (1 + Real.log ‖x‖)^2) :
      ∀ j ≤ n, ∀ x, 1 ≤ ‖x‖ →
        ‖iteratedFDeriv ℝ j (fun y ↦ p (GLSolvability.psi w g y)) x‖ ≤
          B * A * (1 + Real.log R)^2 * ‖x‖ ^ (s-j) * (1 + Real.log ‖x‖)^0 := by
    intro j hj x hx
    have hr := zero_lt_one.trans_le hx
    have he : (fun y ↦ p (GLSolvability.psi w g y)) =
        fun y ↦ u y * p (GLSolvability.psi w h y) := by
      funext y
      unfold GLSolvability.psi
      rw [hg y,mul_div_assoc,← Complex.ofReal_neg,hp]
    rw [he,pow_zero,mul_one]
    by_cases hxr : ‖x‖ < R
    · let V : Set ℝ² := ball 0 R ∩ {0}ᶜ
      have hV : IsOpen V := isOpen_ball.inter isClosed_singleton.isOpen_compl
      have hxV : x ∈ V := ⟨mem_ball_zero_iff.mpr hxr,mem_compl_singleton_iff.mpr (norm_pos_iff.mp hr)⟩
      have hW : ContDiffOn ℝ ∞ (fun y : ℝ² ↦ Complex.I * GLSolvability.vortex w y) V :=
        (contDiff_const.mul hw.toGL.contDiff_vortex).contDiffOn
      have hhV : ContDiffOn ℝ ∞ h V := hh.smooth.mono inter_subset_left
      have hVin : ∀ y ∈ V, Complex.I * GLSolvability.vortex w y ≠ 0 :=
        fun y hy ↦ mul_ne_zero Complex.I_ne_zero
          (hw.toGL.vortex_ne_zero (mem_compl_singleton_iff.mp hy.2))
      have hquot : ContDiffOn ℝ ∞ (fun y ↦ p (GLSolvability.psi w h y)) V := by
        simpa only [Function.comp_def, GLSolvability.psi,div_eq_mul_inv,Pi.inv_apply,Pi.mul_apply] using
          p.contDiff.comp_contDiffOn (hhV.mul (hW.inv hVin))
      have hlog : (1 + Real.log ‖x‖)^2 ≤ (1 + Real.log R)^2 :=
        pow_le_pow_left₀ (by linarith [Real.log_nonneg hx]) (by linarith [Real.log_le_log hr hxr.le]) _
      have H := product_jet hV hu.contDiffOn hquot hxV hr hD (mul_nonneg hA (sq_nonneg _))
        (n := j) (a := 0) (b := s) (A := D) (B := A * (1 + Real.log R)^2)
        (fun i hi ↦ by
          have HH := huv i (hi.trans hj) x
          rw [zero_sub, Real.rpow_neg hr.le,Real.rpow_natCast,← inv_pow]
          exact HH.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (inv_le_inv₀ hR₀ hr |>.mpr hxr.le) _) hD))
        (fun i hi ↦ (hhp i (hi.trans hj) x hx hxr).trans (by
          calc
            _ ≤ A * ‖x‖ ^ (s-i) * (1 + Real.log R)^2 :=
              mul_le_mul_of_nonneg_left hlog (by positivity)
            _ = _ := by ring))
      rw [zero_add] at H
      exact H.trans (by
        calc
          _ ≤ B * (A * (1 + Real.log R)^2) * ‖x‖ ^ (s-j) := by
            gcongr
            exact hbpow j hj
          _ = _ := by ring)
    · have hlt : 15/16 * R < ‖x‖ := by linarith [le_of_not_gt hxr]
      have H : (fun y ↦ u y * p (GLSolvability.psi w h y)) =ᶠ[𝓝 x] (0 : ℝ² → ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hlt] with y hy
        simp [u,cutoff_zero hR₀ hy.le]
      rw [(H.iteratedFDeriv ℝ j).eq_of_nhds,iteratedFDeriv_zero,Pi.zero_apply,norm_zero]
      positivity
  refine ⟨?_,?_,?_⟩
  · intro j hj x hx
    have hxr : x ∈ ball (0:ℝ²) R := mem_ball_zero_iff.mpr (by linarith)
    have hde : (g : ℝ² → ℂ) = fun y ↦ (u y : ℂ) * h y := funext fun y ↦ by
      simpa only [u,Complex.ofReal_neg] using hg y
    rw [hde]
    have H := product_jet isOpen_ball (Complex.ofRealCLM.contDiff.comp hu).contDiffOn hh.smooth hxr
      (n := j) (r := 1) (a := 0) (b := 0) (A := D) (B := A) one_pos hD hA
      (fun i hi ↦ by
        rw [Real.one_rpow,mul_one]
        exact (hnegc i (hi.trans hj) x).trans (mul_le_of_le_one_right hD
          (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith : 1 ≤ R)))))
      (fun i hi ↦ by simpa using hh.core i (hi.trans hj) x hx)
    simp only [Real.one_rpow,mul_one] at H
    exact H.trans ((mul_le_mul_of_nonneg_right (hbpow j hj) hA).trans
      (le_mul_of_one_le_right (mul_nonneg hB hA) hJ))
  · exact hcomp Complex.reCLM (-2) (fun c z ↦ by simp [Complex.mul_re]) hh.phase
  · exact hcomp Complex.imCLM (-1) (fun c z ↦ by simp [Complex.mul_im]) hh.amplitude

end GPFilament.Matching

end
