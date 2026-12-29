/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.LeadingProfileTailOrders

@[expose] public noncomputable section

open MeasureTheory Set Filter Function InnerProductSpace
open scoped Real ContDiff InnerProductSpace Laplacian Topology Matrix

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace LeadingProfile

theorem exists_compact_jets {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ² → E} {K : Set ℝ²} {U : Set ℝ²} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) (hf : ContDiffOn ℝ ∞ f U) (n : ℕ) :
    ∃ B ≥ 0, ∀ j ≤ n, ∀ y ∈ K, ‖iteratedFDeriv ℝ j f y‖ ≤ B := by
  have H (j : Fin (n+1)) : ∃ B ≥ 0, ∀ y ∈ K, ‖iteratedFDeriv ℝ (j:ℕ) f y‖ ≤ B := by
    have hc : ContinuousOn (iteratedFDeriv ℝ (j:ℕ) f) U := by
      have hh := hf.continuousOn_iteratedFDerivWithin (m := (j:ℕ)) (by simp) hU.uniqueDiffOn
      exact hh.congr (iteratedFDerivWithin_of_isOpen _ hU).symm
    obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (hc.mono hKU)
    exact ⟨max 0 B,le_max_left ..,fun y hy ↦ (hB y hy).trans (le_max_right ..)⟩
  choose B hB h using H
  refine ⟨∑ j : Fin (n+1), B j,Finset.sum_nonneg (fun _ _ ↦ hB _),fun j hj y hy ↦ ?_⟩
  let i : Fin (n+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  exact (h i y hy).trans (Finset.single_le_sum (fun j _ ↦ hB j) (Finset.mem_univ i))

theorem affine_jets_on_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : ℝ² → E} {K U : Set ℝ²} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hu : ContDiffOn ℝ ∞ u U) (hv : ContDiffOn ℝ ∞ v U) (n : ℕ) (D : ℝ) :
    ∃ B ≥ 0, ∀ {c : ℝ}, |c| ≤ D →
      ∀ j ≤ n, ∀ y ∈ K, ‖iteratedFDeriv ℝ j (u+c • v) y‖ ≤ B := by
  obtain ⟨A,hA,hA'⟩ := exists_compact_jets hK hU hKU hu n
  obtain ⟨B,hB,hB'⟩ := exists_compact_jets hK hU hKU hv n
  refine ⟨A+max 0 D*B,by positivity,fun {c} hc j hj y hy ↦ ?_⟩
  have hN := hU.mem_nhds (hKU hy)
  have hu' := (hu.contDiffAt hN).of_le (show (j:ℕ∞ω) ≤ ∞ by simp)
  have hv' := (hv.contDiffAt hN).of_le (show (j:ℕ∞ω) ≤ ∞ by simp)
  have H : ContDiffAt ℝ j (c • v) y := hv'.const_smul c
  rw [iteratedFDeriv_add_apply hu' H,iteratedFDeriv_const_smul_apply hv']
  refine (norm_add_le ..).trans (add_le_add (hA' j hj y hy) ?_)
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul (hc.trans (le_max_right ..)) (hB' j hj y hy) (norm_nonneg _) (le_max_left ..)

theorem exists_matching_cutoff_order (n : ℕ) :
    ∃ B ≥ 0, ∀ {w : ℝ → ℝ} (_hw : IsVortexProfile w) {R : ℝ}, 8 ≤ R →
      ∀ {u : ℝ² → ℂ} {A a b : ℝ} {L : ℕ}, ContDiff ℝ ∞ u →
      HasOrder w n A a b L u →
      HasOrder w n (B*A) a b L (fun y ↦ -(matchingCutoff R y : ℂ)*u y) := by
  obtain ⟨D,hD,hD'⟩ := Matching.cutoff_jets n
  let B := max 1 ((2:ℝ)^n*D)
  have hB : 0 ≤ B := zero_le_one.trans (le_max_left ..)
  refine ⟨B,hB,fun {w} hw {R} hR {u A a b L} hu ho ↦ ?_⟩
  have hA := (norm_nonneg _).trans (ho.core 0 (Nat.zero_le _) 0 (by simp))
  have hR₀ : 0 < R := by linarith
  let χ := matchingCutoff R
  let U : Set ℝ² := {0}ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hχ : ContDiff ℝ ∞ χ := Matching.cutoff_smooth R
  have hz : ContDiffOn ℝ ∞ (GLSolvability.psi w u) U := contDiffOn_psi_smooth hw hu
  have hcomp (p : ℂ →L[ℝ] ℝ) (s : ℝ)
      (hp : ∀ (c : ℝ) z, p ((c:ℂ)*z) = c*p z)
      (h : ∀ j ≤ n, ∀ y : ℝ², 1 ≤ ‖y‖ →
        ‖iteratedFDeriv ℝ j (fun x ↦ p (GLSolvability.psi w u x)) y‖ ≤
          A*‖y‖^(s-j)*(1+Real.log ‖y‖)^L) :
      ∀ j ≤ n, ∀ y : ℝ², 1 ≤ ‖y‖ →
        ‖iteratedFDeriv ℝ j (fun x ↦ p (GLSolvability.psi w (fun z ↦ -(χ z : ℂ)*u z) x)) y‖ ≤
          (B*A)*‖y‖^(s-j)*(1+Real.log ‖y‖)^L := by
    intro j hj y hy
    let r := ‖y‖
    let l := (1+Real.log r)^L
    have hr : 0 < r := zero_lt_one.trans_le hy
    have hl : 0 ≤ l := by dsimp [l]; have := Real.log_nonneg hy; positivity
    have hY : y ∈ U := mem_compl_singleton_iff.mpr (norm_pos_iff.mp hr)
    have he : (fun x ↦ p (GLSolvability.psi w (fun z ↦ -(χ z : ℂ)*u z) x)) =
        fun x ↦ -χ x * p (GLSolvability.psi w u x) := by
      funext x
      simp only [GLSolvability.psi,mul_div_assoc,← Complex.ofReal_neg,hp]
    rw [he]
    by_cases hYr : r ≤ R
    · have hJ (i : ℕ) (hi : i ≤ j) :
          ‖iteratedFDeriv ℝ i (fun x ↦ -χ x) y‖ ≤ D*r^(0-i:ℝ) := by
        change ‖iteratedFDeriv ℝ i (-χ) y‖ ≤ _
        rw [iteratedFDeriv_neg,Pi.neg_apply,norm_neg,zero_sub,Real.rpow_neg hr.le,Real.rpow_natCast,← inv_pow]
        exact (hD' hR₀ i (hi.trans hj) y).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (inv_anti₀ hr hYr) _) hD)
      have H := Matching.product_jet (n := j) hU hχ.neg.contDiffOn (p.contDiff.comp_contDiffOn hz)
        hY hr hD (mul_nonneg hA hl) hJ
        (fun i hi ↦ (h i (hi.trans hj) y hy).trans_eq (by change A*r^(s-i)*l = _; ring))
      refine H.trans ?_
      rw [zero_add]
      have hB' : (2:ℝ)^j*D ≤ B :=
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hD).trans (le_max_right ..)
      calc
        _ ≤ B*(A*l)*r^(s-j) := by gcongr
        _ = _ := by change _ = B*A*r^(s-j)*l; ring
    · have H : (fun x ↦ -χ x * p (GLSolvability.psi w u x)) =ᶠ[𝓝 y] (0 : ℝ² → ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
          (show 15/16*R < ‖y‖ by linarith [lt_of_not_ge hYr])] with x hx
        simp [χ,Matching.cutoff_zero hR₀ hx.le]
      rw [(H.iteratedFDeriv ℝ j).eq_of_nhds,iteratedFDeriv_zero,Pi.zero_apply,norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg hB hA) (by positivity)) hl
  refine ⟨?_,hcomp Complex.reCLM a (fun c z ↦ by simp [Complex.mul_re]) ho.phase,
    hcomp Complex.imCLM b (fun c z ↦ by simp [Complex.mul_im]) ho.amplitude⟩
  intro j hj y hy
  have H : (fun x ↦ -(χ x : ℂ)*u x) =ᶠ[𝓝 y] -u := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
      (show ‖y‖ < 7/8*R by linarith)] with z hz
    simp [χ,Matching.cutoff_one hR₀ hz.le]
  rw [(H.iteratedFDeriv ℝ j).eq_of_nhds,iteratedFDeriv_neg,Pi.neg_apply,norm_neg]
  exact (ho.core j hj y hy).trans (le_mul_of_one_le_left hA (le_max_left ..))

end LeadingProfile
end GPFilament
