/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Conclusion.ZeroFamilyJets

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff Topology NNReal

namespace GPFilament.ZeroFamily

variable {Y E : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def diagonal (a b : ℝ) : ℝ × Y →L[ℝ] (ℝ × Y) :=
  (a • ContinuousLinearMap.fst ℝ ℝ Y).prod (b • ContinuousLinearMap.snd ℝ ℝ Y)

theorem diagonal_apply (a b : ℝ) (x : ℝ × Y) :
    diagonal a b x = (a*x.1,b • x.2) := rfl

theorem norm_diagonal_le {a b C : ℝ} (ha : |a| ≤ C) (hb : |b| ≤ C) :
    ‖diagonal (Y := Y) a b‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ ((abs_nonneg _).trans ha) fun x ↦ ?_
  rw [diagonal_apply,Prod.norm_def,norm_mul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le
    ((mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) ((abs_nonneg _).trans ha)))
    ((mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) ((abs_nonneg _).trans hb)))

theorem diagonal_sub_zero (a b : ℝ) :
    diagonal (Y := Y) a b - diagonal a 0 = diagonal 0 b := by
  ext x <;> simp [diagonal_apply]

theorem iterated_comp_linear_open {U : Set (ℝ × Y)} (hU : IsOpen U)
    {f : ℝ × Y → E} (hf : ContDiffOn ℝ ∞ f U)
    (J : ℝ × Y →L[ℝ] (ℝ × Y)) {x : ℝ × Y} (hx : J x ∈ U) (n : ℕ) :
    iteratedFDeriv ℝ n (f ∘ J) x =
      (iteratedFDeriv ℝ n f (J x)).compContinuousLinearMap (fun _ ↦ J) := by
  have hpre : IsOpen (J ⁻¹' U) := hU.preimage J.continuous
  rw [← iteratedFDerivWithin_of_isOpen _ hpre hx,
    J.iteratedFDerivWithin_comp_right hf hU.uniqueDiffOn hpre.uniqueDiffOn hx (by simp),
    iteratedFDerivWithin_of_isOpen _ hU hx]

theorem iterated_smul_open {U : Set (ℝ × Y)} (hU : IsOpen U)
    {f : ℝ × Y → E} (hf : ContDiffOn ℝ ∞ f U)
    {x : ℝ × Y} (hx : x ∈ U) (a : ℝ) (n : ℕ) :
    iteratedFDeriv ℝ n (a • f) x = a • iteratedFDeriv ℝ n f x := by
  simpa only [iteratedFDerivWithin_of_isOpen _ hU hx] using
    (iteratedFDerivWithin_const_smul_apply (a := a)
      ((hf x hx).of_le (by simp : (n:ℕ∞ω) ≤ ∞)) hU.uniqueDiffOn hx)

theorem multilinear_comp_difference {n : ℕ}
    (L : (ℝ × Y) [×n]→L[ℝ] E) (A B : ℝ × Y →L[ℝ] (ℝ × Y))
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    ‖L.compContinuousLinearMap (fun _ ↦ A) - L.compContinuousLinearMap (fun _ ↦ B)‖ ≤
      ‖L‖ * n * ‖A-B‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro x
  change ‖L (fun i ↦ A (x i)) - L (fun i ↦ B (x i))‖ ≤ _
  refine (L.norm_image_sub_le' _ _).trans ?_
  have H (i : Fin n) : (∏ j, if j = i then ‖A (x i)-B (x i)‖
      else max ‖A (x j)‖ ‖B (x j)‖) ≤ ‖A-B‖ * ∏ j, ‖x j‖ := by
    have hi : ∏ j : Fin n, (if j = i then ‖A-B‖ else 1) = ‖A-B‖ := by
      simp [Finset.prod_ite_eq']
    rw [← hi,← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod₀ (fun j _ ↦ by split <;> positivity)
    intro j hj
    by_cases hj' : j = i
    · subst j
      rw [ite_eq_left rfl,ite_eq_left rfl]
      exact (A-B).le_opNorm _
    · rw [ite_eq_right hj',ite_eq_right hj',one_mul]
      exact max_le ((A.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hA))
        ((B.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hB))
  calc
    _ ≤ ‖L‖ * ∑ _ : Fin n, (‖A-B‖ * ∏ j, ‖x j‖) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ ↦ H i)) (norm_nonneg _)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

theorem normalized_error {r R ρ ν : ℝ} {e : ℝ × Y → E}
    (hρ : 0 < ρ) (hν : 1 ≤ ν) (hsmall : ρ*ν ≤ 1) (hr : ρ*R ≤ r)
    (he : ContDiffOn ℝ ∞ e (univ ×ˢ ball 0 r)) {n : ℕ}
    (hb : ∀ x ∈ univ ×ˢ ball 0 r, ‖iteratedFDeriv ℝ n e x‖ ≤ ρ*ν^n)
    {x : ℝ × Y} (hx : x ∈ univ ×ˢ ball 0 R) :
    ‖iteratedFDeriv ℝ n (ρ⁻¹ • (e ∘ diagonal ν⁻¹ ρ)) x‖ ≤ 1 := by
  let J := diagonal (Y := Y) ν⁻¹ ρ
  let U : Set (ℝ × Y) := univ ×ˢ ball 0 r
  have hm : MapsTo J (univ ×ˢ ball 0 R) U := by
    intro x hx
    refine ⟨mem_univ _,mem_ball_zero_iff.mpr ?_⟩
    change ‖ρ • x.2‖ < r
    rw [norm_smul,Real.norm_of_nonneg hρ.le]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hx.2) hρ).trans_le hr
  have hn := norm_diagonal_le (Y := Y) (C := ν⁻¹)
    (by rw [abs_of_nonneg (by positivity : 0 ≤ ν⁻¹)])
    (by rw [abs_of_pos hρ]; rw [← one_div]; exact (le_div_iff₀ (by linarith : 0 < ν)).mpr hsmall)
  have hU : IsOpen U := isOpen_univ.prod isOpen_ball
  rw [iterated_smul_open (isOpen_univ.prod isOpen_ball) (he.comp J.contDiff.contDiffOn hm) hx,
    iterated_comp_linear_open hU he J (hm hx),norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ρ⁻¹)]
  calc
    _ ≤ ρ⁻¹ * ((ρ*ν^n)*ν⁻¹^n) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      gcongr
      exact hb _ (hm hx)
    _ = 1 := by simp [hρ.ne',show ν ≠ 0 by linarith]

theorem normalized_centered {r R ρ ν M : ℝ} {H : ℝ × Y → E}
    (hr₀ : 0 < r) (hρ : 0 < ρ) (hν : 1 ≤ ν) (hρ₁ : ρ ≤ 1) (hr : ρ*R ≤ r)
    (hH : ContDiffOn ℝ ∞ H (univ ×ˢ ball 0 r)) (h0 : ∀ s, H (s,0) = 0)
    {n : ℕ} (hM : 0 ≤ M)
    (hb : ∀ i ≤ n+1, ∀ x ∈ univ ×ˢ ball 0 r, ‖iteratedFDeriv ℝ i H x‖ ≤ M)
    {x : ℝ × Y} (hx : x ∈ univ ×ˢ ball 0 R) :
    ‖iteratedFDeriv ℝ n (ρ⁻¹ • (H ∘ diagonal ν⁻¹ ρ)) x‖ ≤ M*(R+n) := by
  let J := diagonal (Y := Y) ν⁻¹ ρ
  let J₀ := diagonal (Y := Y) ν⁻¹ 0
  let U : Set (ℝ × Y) := univ ×ˢ ball 0 r
  let V : Set (ℝ × Y) := univ ×ˢ ball 0 R
  have hm : MapsTo J V U := by
    intro x hx
    refine ⟨mem_univ _,mem_ball_zero_iff.mpr ?_⟩
    change ‖ρ • x.2‖ < r
    rw [norm_smul,Real.norm_of_nonneg hρ.le]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hx.2) hρ).trans_le hr
  have hm₀ : MapsTo J₀ V U := fun t _ ↦ ⟨mem_univ _,by simp [J₀,diagonal_apply,hr₀]⟩
  have hU : IsOpen U := isOpen_univ.prod isOpen_ball
  have hV : IsOpen V := isOpen_univ.prod isOpen_ball
  have hν' : |ν⁻¹| ≤ 1 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ ν⁻¹)]
    exact inv_le_one_of_one_le₀ hν
  have hJ : ‖J‖ ≤ 1 := norm_diagonal_le hν' (by rwa [abs_of_pos hρ])
  have hJ₀ : ‖J₀‖ ≤ 1 := norm_diagonal_le hν' (by simp)
  have hD : ‖J - J₀‖ ≤ ρ := by
    rw [show J-J₀ = diagonal 0 ρ from diagonal_sub_zero _ _]
    exact norm_diagonal_le (by simpa using hρ.le) (by rw [abs_of_pos hρ])
  let A := iteratedFDeriv ℝ n H (J x)
  let A₀ := iteratedFDeriv ℝ n H (J₀ x)
  have hA : ‖A-A₀‖ ≤ M*ρ*R := by
    have hc : Convex ℝ U := convex_univ.prod (convex_ball _ _)
    have hdiff : DifferentiableOn ℝ (iteratedFDeriv ℝ n H) U := by
      intro t ht
      exact ((hH.contDiffAt (hU.mem_nhds ht)).differentiableAt_iteratedFDeriv (by simp : (n:ℕ∞ω) < ∞)).differentiableWithinAt
    have H' := hc.norm_image_sub_le_of_norm_fderivWithin_le hdiff (fun t ht ↦ by
      rw [fderivWithin_of_isOpen hU ht,norm_fderiv_iteratedFDeriv]
      exact hb (n+1) le_rfl t ht) (hm₀ hx) (hm hx)
    change ‖A-A₀‖ ≤ M*‖J x - J₀ x‖ at H'
    have hdist : ‖J x - J₀ x‖ ≤ ρ*R := by
      rw [show J x - J₀ x = (J-J₀) x from rfl,show J-J₀ = diagonal 0 ρ from diagonal_sub_zero _ _,
        diagonal_apply,zero_mul,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),norm_smul,
        Real.norm_of_nonneg hρ.le]
      exact mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hx.2).le hρ.le
    exact (H'.trans (mul_le_mul_of_nonneg_left hdist hM)).trans_eq (by ring)
  have hzero : A₀.compContinuousLinearMap (fun _ ↦ J₀) = 0 := by
    rw [← iterated_comp_linear_open hU hH J₀ (hm₀ hx)]
    have he : H ∘ J₀ = 0 := by
      funext t
      simp only [comp_apply,J₀,diagonal_apply,zero_smul,Pi.zero_apply,h0]
    simp [he,iteratedFDeriv_zero]
  have hcomm : A.compContinuousLinearMap (fun _ ↦ J) =
      (A-A₀).compContinuousLinearMap (fun _ ↦ J) +
        (A₀.compContinuousLinearMap (fun _ ↦ J)-A₀.compContinuousLinearMap (fun _ ↦ J₀)) := by
    rw [hzero]
    ext t
    simp [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hbound : ‖A.compContinuousLinearMap (fun _ ↦ J)‖ ≤ ρ*(M*(R+n)) := by
    rw [hcomm]
    have H₁ : ‖(A-A₀).compContinuousLinearMap (fun _ ↦ J)‖ ≤ M*ρ*R := by
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hJ)).trans hA
    have H₂ := (multilinear_comp_difference A₀ J J₀ hJ hJ₀).trans
      (mul_le_mul (mul_le_mul_of_nonneg_right (hb n (by omega) _ (hm₀ hx)) (by positivity)) hD
        (norm_nonneg _) (by positivity))
    exact (norm_add_le _ _).trans ((add_le_add H₁ H₂).trans_eq (by ring))
  rw [iterated_smul_open hV (hH.comp J.contDiff.contDiffOn hm) hx,
    iterated_comp_linear_open hU hH J (hm hx),norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ρ⁻¹)]
  exact (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq (by field_simp)

end GPFilament.ZeroFamily
