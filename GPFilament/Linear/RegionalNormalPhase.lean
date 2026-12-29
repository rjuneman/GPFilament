/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.RegionalPerturbation

/-! # The transverse phase density and its coefficient errors -/

@[expose] public noncomputable section

open Set Metric Function InnerProductSpace
open scoped ContDiff InnerProductSpace Matrix

namespace GPFilament.Regional

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

def angularCoefficient (y : ℝ²) : Fin 2 → ℝ :=
  ![-(2*y 1/‖y‖^2), 2*y 0/‖y‖^2]

def normalPhase (ρ : ℝ) (D : Fin 2 → ℝ) (A : Fin 2 → ℂ) (z : ℂ) : ℝ :=
  ρ^2 * ((‖A 0‖^2+‖A 1‖^2) - 2*(D 0*(A 0).re+D 1*(A 1).re)*z.im + 2*ρ^2*z.im^2)

def normalPhaseEnergy (A : Fin 2 → ℂ) (z : ℂ) : ℝ :=
  (‖A 0‖^2+‖A 1‖^2)+z.im^2

theorem normalPhaseEnergy_nonneg (A : Fin 2 → ℂ) (z : ℂ) :
    0 ≤ normalPhaseEnergy A z := by unfold normalPhaseEnergy; positivity

theorem abs_re_mul_im_le (a b : ℂ) : 2 * |a.re*b.im| ≤ ‖a‖^2+b.im^2 := by
  have H := sq_nonneg (|a.re|-|b.im|)
  have h := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm a) 2
  rw [abs_mul]
  nlinarith only [H,h,sq_abs a.re,sq_abs b.im]

theorem angularCoefficient_bound {y : ℝ²} (hy : 1 ≤ ‖y‖) (j : Fin 2) :
    |angularCoefficient y j| ≤ 2 := by
  have h (i : Fin 2) : |2*y i/‖y‖^2| ≤ 2 := by
    have hc : |y i| ≤ ‖y‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y i
    rw [abs_div,abs_of_nonneg (sq_nonneg ‖y‖),abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    apply (div_le_iff₀ (by positivity : 0 < ‖y‖^2)).mpr
    nlinarith only [hc,mul_le_mul_of_nonneg_right hy (norm_nonneg y)]
  fin_cases j
  · change |-(2*y 1/‖y‖^2)| ≤ 2
    simpa only [abs_neg] using h 1
  · exact h 0

theorem planarPhaseDensity_normal (w : ℝ → ℝ) (q : ℝ² → ℂ) (y : ℝ²) :
    planarPhaseDensity w q y =
      normalPhase (w ‖y‖) (angularCoefficient y)
        (fun j ↦ fderiv ℝ q y (EuclideanSpace.single j 1)) (q y) := by
  let J := (!₂[-y 1,y 0] : ℝ²)
  have he : J = (-y 1) • EuclideanSpace.single 0 1 + y 0 • EuclideanSpace.single 1 1 := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [J,EuclideanSpace.single]
  unfold planarPhaseDensity planarGradSq normalPhase angularCoefficient
  rw [show (!₂[-y 1,y 0] : ℝ²) = J by rfl,he,map_add,map_smul,map_smul]
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Complex.add_re,Complex.real_smul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

theorem abs_normalPhase_le {ρ C : ℝ} (hρ : 0 ≤ ρ) (hr : ρ ≤ 1) (hC : 0 ≤ C)
    {D : Fin 2 → ℝ} (hD : ∀ j, |D j| ≤ C) (A : Fin 2 → ℂ) (z : ℂ) :
    |normalPhase ρ D A z| ≤ (2+2*C)*normalPhaseEnergy A z := by
  let G := ‖A 0‖^2+‖A 1‖^2
  let M := z.im^2
  have hr₂ : ρ^2 ≤ 1 := pow_le_one₀ hρ hr
  have hD₁ (j : Fin 2) : 2 * |D j*((A j).re*z.im)| ≤ C*(‖A j‖^2+M) := by
    rw [abs_mul,mul_left_comm (2:ℝ)]
    exact mul_le_mul (hD j) (abs_re_mul_im_le _ _) (by positivity) hC
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hM : 0 ≤ M := sq_nonneg _
  have he : normalPhase ρ D A z = ρ^2*(G + 2*ρ^2*M
      - (2*(D 0*((A 0).re*z.im)) + 2*(D 1*((A 1).re*z.im)))) := by
    unfold normalPhase G M
    ring
  rw [he,abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_of_le_one_left (abs_nonneg _) hr₂).trans ?_
  refine ((abs_sub _ _).trans (add_le_add le_rfl (abs_add_le _ _))).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ G+2*ρ^2*M),abs_mul (2:ℝ),abs_mul (2:ℝ),abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h := mul_le_mul_of_nonneg_right hr₂ hM
  change _ ≤ (2+2*C)*(G+M)
  dsimp only [G] at *
  nlinarith only [h,hD₁ 0,hD₁ 1,mul_nonneg hC hG,hG,hM]

theorem abs_normalPhase_coeff {ρ v δ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 2)
    (hv : 0 ≤ v) (hv' : v ≤ 1) (hδ : 0 ≤ δ)
    (hρv : |ρ^2-v^2| ≤ 3*δ) {D E : Fin 2 → ℝ}
    (hE : ∀ j, |E j| ≤ 2) (hD : ∀ j, |D j-E j| ≤ δ)
    (A : Fin 2 → ℂ) (z : ℂ) :
    |normalPhase ρ D A z-normalPhase v E A z| ≤ 64*δ*normalPhaseEnergy A z := by
  let G := ‖A 0‖^2+‖A 1‖^2
  let M := z.im^2
  let a (j : Fin 2) := (A j).re*z.im
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hM : 0 ≤ M := sq_nonneg _
  have hρ₂ : ρ^2 ≤ 4 := (pow_le_pow_left₀ hρ hρ' 2).trans_eq (by norm_num)
  have hv₂ : v^2 ≤ 1 := pow_le_one₀ hv hv'
  have hP (j : Fin 2) : |ρ^2*D j-v^2*E j| ≤ 10*δ := by
    rw [show ρ^2*D j-v^2*E j = (ρ^2-v^2)*E j + ρ^2*(D j-E j) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg ρ)]
    have h₁ := mul_le_mul hρv (hE j) (abs_nonneg _) (by positivity)
    have h₂ := mul_le_mul hρ₂ (hD j) (abs_nonneg _) (by norm_num)
    linarith only [h₁,h₂]
  have hV : |ρ^4-v^4| ≤ 15*δ := by
    rw [show ρ^4-v^4 = (ρ^2-v^2)*(ρ^2+v^2) by ring,abs_mul,
      abs_of_nonneg (show 0 ≤ ρ^2+v^2 by positivity)]
    have hb := mul_le_mul hρv (show ρ^2+v^2 ≤ 5 by linarith [hρ₂,hv₂])
      (show 0 ≤ ρ^2+v^2 by positivity) (show 0 ≤ 3*δ by positivity)
    exact hb.trans_eq (by ring)
  have he : normalPhase ρ D A z-normalPhase v E A z =
      ((ρ^2-v^2)*G - (2*((ρ^2*D 0-v^2*E 0)*a 0)+2*((ρ^2*D 1-v^2*E 1)*a 1))) +
        2*((ρ^4-v^4)*M) := by
    unfold normalPhase G M a
    ring
  rw [he]
  refine ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add le_rfl (abs_add_le _ _))) le_rfl)).trans ?_
  simp only [abs_mul,abs_of_nonneg hG,abs_of_nonneg hM,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have ha (j : Fin 2) : 2*(|ρ^2*D j-v^2*E j| * |a j|) ≤ 10*δ*(‖A j‖^2+M) := by
    rw [mul_left_comm (2:ℝ)]
    exact mul_le_mul (hP j) (abs_re_mul_im_le _ _) (by positivity) (by positivity)
  have hG' := mul_le_mul_of_nonneg_right hρv hG
  have hM' := mul_le_mul_of_nonneg_right hV hM
  change _ ≤ 64*δ*(G+M)
  dsimp only [G] at *
  nlinarith only [hG',hM',ha 0,ha 1,mul_nonneg hδ hG,mul_nonneg hδ hM]

theorem abs_normalPhase_jet {ρ δ L : ℝ} (hρ : 0 ≤ ρ) (hr : ρ ≤ 2)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hL : 0 ≤ L) {D : Fin 2 → ℝ}
    (hD : ∀ j, |D j| ≤ 3) {A B : Fin 2 → ℂ} {z u : ℂ}
    (hB : ∀ j, ‖B j‖ ≤ L) (hu : ‖u‖ ≤ L)
    (hAB : ∀ j, ‖A j-B j‖ ≤ δ*L) (hzu : ‖z-u‖ ≤ δ*L) :
    |normalPhase ρ D A z-normalPhase ρ D B u| ≤ 300*δ*L^2 := by
  have hr₂ : ρ^2 ≤ 4 := (pow_le_pow_left₀ hρ hr 2).trans_eq (by norm_num)
  have heA (j : Fin 2) : |‖A j‖^2-‖B j‖^2| ≤ 3*δ*L^2 :=
    perturbed_norm_sq hδ hδ' hL (hB j) (hAB j)
  have hz : ‖z‖ ≤ 2*L := by
    have H := norm_add_le (z-u) u
    rw [sub_add_cancel] at H
    linarith only [H,hzu,hu,mul_le_of_le_one_left hL hδ']
  have hzi : |z.im-u.im| ≤ δ*L :=
    (by simpa only [Complex.sub_im] using Complex.abs_im_le_norm (z-u) : |z.im-u.im| ≤ ‖z-u‖).trans hzu
  have hui : |u.im| ≤ L := (Complex.abs_im_le_norm _).trans hu
  have hzir : |z.im| ≤ 2*L := (Complex.abs_im_le_norm _).trans hz
  have heM : |z.im^2-u.im^2| ≤ 3*δ*L^2 := by
    rw [show z.im^2-u.im^2 = (z.im-u.im)*(z.im+u.im) by ring,abs_mul]
    have hs : |z.im+u.im| ≤ 3*L := (abs_add_le _ _).trans (by linarith only [hui,hzir])
    exact (mul_le_mul hzi hs (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hABr (j : Fin 2) : |(A j).re-(B j).re| ≤ δ*L :=
    (by simpa only [Complex.sub_re] using Complex.abs_re_le_norm (A j-B j) :
      |(A j).re-(B j).re| ≤ ‖A j-B j‖).trans (hAB j)
  have hBr (j : Fin 2) : |(B j).re| ≤ L := (Complex.abs_re_le_norm _).trans (hB j)
  have hC (j : Fin 2) : |(A j).re*z.im-(B j).re*u.im| ≤ 3*δ*L^2 := by
    rw [show (A j).re*z.im-(B j).re*u.im =
      ((A j).re-(B j).re)*z.im+(B j).re*(z.im-u.im) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul (hABr j) hzir (abs_nonneg _) (by positivity))
      (mul_le_mul (hBr j) hzi (abs_nonneg _) hL)).trans_eq (by ring)
  let dA (j : Fin 2) := ‖A j‖^2-‖B j‖^2
  let dC (j : Fin 2) := (A j).re*z.im-(B j).re*u.im
  let dM := z.im^2-u.im^2
  have he : normalPhase ρ D A z-normalPhase ρ D B u =
      ρ^2 * ((dA 0+dA 1) - (2*(D 0*dC 0)+2*(D 1*dC 1)) + (2*ρ^2)*dM) := by
    dsimp [normalPhase,dA,dC,dM]
    ring
  rw [he,abs_mul,abs_of_nonneg (sq_nonneg ρ)]
  have hb : |(dA 0+dA 1) - (2*(D 0*dC 0)+2*(D 1*dC 1)) + (2*ρ^2)*dM| ≤ 66*δ*L^2 := by
    refine ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add (abs_add_le _ _) (abs_add_le _ _))) le_rfl)).trans ?_
    simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_nonneg (sq_nonneg ρ)]
    have hce (j : Fin 2) : |D j| * |dC j| ≤ 3*(3*δ*L^2) :=
      mul_le_mul (hD j) (hC j) (abs_nonneg _) (by norm_num)
    have hme : ρ^2 * |dM| ≤ 4*(3*δ*L^2) :=
      mul_le_mul hr₂ heM (abs_nonneg _) (by norm_num)
    change |dA 0|+|dA 1|+(2*(|D 0| * |dC 0|)+2*(|D 1| * |dC 1|))+2*ρ^2 * |dM| ≤ _
    have H₀ : |dA 0| ≤ 3*δ*L^2 := heA 0
    have H₁ : |dA 1| ≤ 3*δ*L^2 := heA 1
    nlinarith only [H₀,H₁,hce 0,hce 1,hme]
  exact (mul_le_mul hr₂ hb (by positivity) (by norm_num)).trans (by nlinarith [mul_nonneg hδ (sq_nonneg L)])

end GPFilament.Regional

end
