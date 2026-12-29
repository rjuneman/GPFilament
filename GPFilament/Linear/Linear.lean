/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Conclusion.Construction
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # The stage linear bound from an energy inequality -/

@[expose] public noncomputable section

open Set

namespace GPFilament

/-- Integrate a differential upper bound with a square-root forcing term on a closed interval. -/
private theorem sqrt_energy_bound {T K A : ℝ} (hT : 0 < T) (hK : 0 ≤ K) (hA : 0 ≤ A)
    {Q Q' : ℝ → ℝ} (hQ : ContinuousOn Q (Icc 0 T)) (hQ₀ : Q 0 = 0)
    (hQ' : ∀ t ∈ Ioo 0 T, HasDerivAt Q (Q' t) t)
    (hQn : ∀ t ∈ Icc 0 T, 0 ≤ Q t)
    (hQb : ∀ t ∈ Ioo 0 T, Q' t ≤ 2*K*Q t + 2*A*√(Q t)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    √(Q t) ≤ Real.exp (K*T) * (A*T) := by
  have hreg (δ : ℝ) (hδ : 0 < δ) : Real.exp (-K*t) * √(Q t) ≤ A*t+δ := by
    let y (s : ℝ) := √(Q s+δ^2)
    let e (s : ℝ) := Real.exp (-K*s)
    let J (s : ℝ) := e s*y s-A*s
    have hpos (s : ℝ) (hs : s ∈ Icc 0 T) : 0 < Q s+δ^2 :=
      add_pos_of_nonneg_of_pos (hQn s hs) (sq_pos_of_pos hδ)
    have hy (s : ℝ) (hs : s ∈ Ioo 0 T) :
        HasDerivAt y (Q' s/(2*y s)) s :=
      ((hQ' s hs).add_const (δ^2)).sqrt (hpos s (Ioo_subset_Icc_self hs)).ne'
    have hJ (s : ℝ) (hs : s ∈ Ioo 0 T) :
        HasDerivAt J (e s*((-K)*y s+Q' s/(2*y s))-A) s := by
      have he : HasDerivAt e (e s*(-K)) s := by
        simpa only [e,id_eq,mul_one] using (((hasDerivAt_id s).const_mul (-K)).exp)
      convert (he.mul (hy s hs)).sub ((hasDerivAt_id s).const_mul A) using 1
      · rfl
      · ring
    have hEc : Continuous e := Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have hYc : ContinuousOn y (Icc 0 T) :=
      Real.continuous_sqrt.comp_continuousOn (hQ.add continuousOn_const)
    have hJc : ContinuousOn J (Icc 0 T) :=
      (hEc.continuousOn.mul hYc).sub (continuous_const.mul continuous_id).continuousOn
    have hanti : AntitoneOn J (Icc 0 T) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hJc
      · intro s hs
        rw [interior_Icc] at hs
        exact (hJ s hs).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        rw [(hJ s hs).deriv]
        have hs' := Ioo_subset_Icc_self hs
        have hysq : (y s)^2 = Q s+δ^2 := Real.sq_sqrt (hpos s hs').le
        have hsy : 0 < y s := Real.sqrt_pos.2 (hpos s hs')
        have hroot : √(Q s) ≤ y s := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg δ))
        have hd : Q' s/(2*y s) ≤ K*y s+A := by
          apply (div_le_iff₀ (by positivity : 0 < 2*y s)).2
          calc
            _ ≤ 2*K*Q s+2*A*√(Q s) := hQb s hs
            _ ≤ 2*K*(y s)^2+2*A*y s :=
              add_le_add (mul_le_mul_of_nonneg_left (by rw [hysq]; exact le_add_of_nonneg_right (sq_nonneg δ))
                (by positivity)) (mul_le_mul_of_nonneg_left hroot (by positivity))
            _ = _ := by ring
        have he : e s ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hK hs.1.le])
        have hle : (-K)*y s+Q' s/(2*y s) ≤ A := by linarith
        exact sub_nonpos.mpr ((mul_le_mul_of_nonneg_left hle (Real.exp_nonneg _)).trans
          (mul_le_of_le_one_left hA he))
    have hj := hanti (show 0 ∈ Icc 0 T from ⟨le_rfl,hT.le⟩) ht ht.1
    have hJ₀ : J 0 = δ := by simp [J,e,y,hQ₀,Real.sqrt_sq hδ.le]
    rw [hJ₀] at hj
    change e t*y t-A*t ≤ δ at hj
    have hh : √(Q t) ≤ y t := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg δ))
    exact (mul_le_mul_of_nonneg_left hh (Real.exp_nonneg _)).trans (by linarith)
  have hlim : Real.exp (-K*t) * √(Q t) ≤ A*t := by
    by_contra! hbad
    have hδ : 0 < (Real.exp (-K*t)*√(Q t)-A*t)/2 := by linarith
    linarith [hreg _ hδ]
  have hscaled := mul_le_mul_of_nonneg_left hlim (Real.exp_nonneg (K*t))
  rw [← mul_assoc,← Real.exp_add,show K*t+(-K*t)=0 by ring,Real.exp_zero,one_mul] at hscaled
  exact hscaled.trans (mul_le_mul
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK))
    (mul_le_mul_of_nonneg_left ht.2 hA) (mul_nonneg hA ht.1) (Real.exp_nonneg _))

/-- L18 (Theorem 4), last step: the linear estimate about the approximations follows from an energy `Q` for smooth solutions which controls the norm of `H¹` with a loss
`c⁻¹` and grows at most at the rate `2Λ|log ε|`. Here `c = ε²|log ε|`, and the constants do not depend on `ε`. -/
theorem stage_linear_of_energy {T Λ C ε₀ : ℝ} (hT : 0 < T) (hΛ : 0 ≤ Λ) (hC : 0 ≤ C) (hε₀ : ε₀ ≤ Real.exp (-1)) {D : ℝ → TerminalStage}
    (h : ∀ ε ∈ Ioo 0 ε₀, ∀ {F Φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℂ}, IsSlabSobolev T F → IsSlabSobolev T Φ → (∀ x, Φ x 0 = 0) →
      IsSchrodingerSolution (ε ^ 2 * |Real.log ε|) T (fun X t ↦ 1 - 2 * ‖(D ε).U (ε • X) t‖ ^ 2) (fun X t ↦ -(D ε).U (ε • X) t ^ 2) F Φ →
      ∃ Q Q' : ℝ → ℝ, ContinuousOn Q (Icc 0 T) ∧ Q 0 = 0 ∧ (∀ t ∈ Ioo 0 T, HasDerivAt Q (Q' t) t) ∧
        (∀ t ∈ Icc 0 T, 0 ≤ Q t ∧ (ε ^ 2 * |Real.log ε|) ^ 2 * hNorm 1 (Φ · t) ^ 2 ≤ C * Q t) ∧
        ∀ t ∈ Ioo 0 T, Q' t ≤ 2 * Λ * |Real.log ε| * Q t + C * (ε ^ 2 * |Real.log ε|)⁻¹ * √(Q t) * hNorm 1 (F · t)) :
    ∃ B, HasStageLinearBound T Λ B ε₀ D := by
  refine ⟨√C*C*T/2,?_⟩
  intro ε hε F Φ S hF hΦ hΦ₀ hsol hS t ht
  let c := ε^2*|Real.log ε|
  let K := Λ*|Real.log ε|
  let A := C*c⁻¹*S/2
  have hlog : Real.log ε < -1 := (Real.log_lt_iff_lt_exp hε.1).2 (hε.2.trans_le hε₀)
  have hlog₁ : 1 ≤ |Real.log ε| := by
    rw [abs_of_neg (by linarith : Real.log ε < 0)]
    linarith
  have hcε : ε^2 ≤ c := le_mul_of_one_le_right (sq_nonneg _) hlog₁
  have hc : 0 < c := (sq_pos_of_pos hε.1).trans_le hcε
  have hK : 0 ≤ K := mul_nonneg hΛ (abs_nonneg _)
  have hS₀ : 0 ≤ S := (Sobolev.hNorm_nonneg 1 (F · t)).trans (hS t ht)
  have hA : 0 ≤ A := by positivity
  obtain ⟨Q,Q',hQ,hQ₀,hQ',hQn,hQb⟩ := h ε hε hF hΦ hΦ₀ hsol
  have hQb' (s : ℝ) (hs : s ∈ Ioo 0 T) : Q' s ≤ 2*K*Q s+2*A*√(Q s) := by
    calc
      _ ≤ 2*Λ*|Real.log ε| * Q s+C*c⁻¹*√(Q s)*hNorm 1 (F · s) := hQb s hs
      _ ≤ 2*Λ*|Real.log ε| * Q s+C*c⁻¹*√(Q s)*S := by
        gcongr
        exact hS s (Ioo_subset_Icc_self hs)
      _ = _ := by dsimp [K,A]; ring
  have hroot := sqrt_energy_bound hT hK hA hQ hQ₀ hQ' (fun s hs ↦ (hQn s hs).1) hQb' ht
  have hnorm : c*hNorm 1 (Φ · t) ≤ √C*√(Q t) := by
    apply (sq_le_sq₀ (mul_nonneg hc.le (Sobolev.hNorm_nonneg 1 (Φ · t))) (by positivity)).mp
    calc
      _ = c^2*hNorm 1 (Φ · t)^2 := by ring
      _ ≤ C*Q t := (hQn t ht).2
      _ = _ := by rw [mul_pow,Real.sq_sqrt hC,Real.sq_sqrt (hQn t ht).1]
  have hcinv : c⁻¹ ^ 2 ≤ ε ^ (-(4:ℝ)) := by
    rw [Real.rpow_neg hε.1.le,show ε ^ (4:ℝ) = ε ^ (4:ℕ) by norm_num,
      show ε ^ (4:ℕ) = (ε^2)^2 by ring,← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (sq_pos_of_pos hε.1) hcε) 2
  have he : Real.exp (K*T) = ε ^ (-(Λ*T)) := by
    rw [Real.rpow_def_of_pos hε.1]
    congr 1
    dsimp [K]
    rw [abs_of_neg (by linarith : Real.log ε < 0)]
    ring
  calc
    hNorm 1 (Φ · t) ≤ (√C*√(Q t))*c⁻¹ := by
      rw [← div_eq_mul_inv]
      exact (le_div_iff₀ hc).2 (by simpa only [mul_comm] using hnorm)
    _ ≤ (√C*(Real.exp (K*T)*(A*T)))*c⁻¹ := by gcongr
    _ = (√C*C*T/2)*c⁻¹ ^ 2*Real.exp (K*T)*S := by dsimp [A]; ring
    _ ≤ (√C*C*T/2)*ε ^ (-(4:ℝ))*Real.exp (K*T)*S := by gcongr
    _ = (√C*C*T/2*ε ^ (-(4+Λ*T)))*S := by
      rw [he,neg_add,Real.rpow_add hε.1]
      ring

end GPFilament
