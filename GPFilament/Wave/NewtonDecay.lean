/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Wave.Newton
import GPFilament.Wave.Commute
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import all GPFilament.Wave.Newton
import all GPFilament.Wave.KirchhoffFormula
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Decay and exterior spherical means of Newtonian potentials -/

@[expose] public section

open MeasureTheory Set Metric Function
open scoped ContDiff Laplacian

noncomputable section

namespace GPFilament.Wave

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private def decayWeight (n : ℕ) (x : ℝ³) : ℝ := (bracket x ^ n)⁻¹

private theorem decayWeight_pos (n : ℕ) (x : ℝ³) : 0 < decayWeight n x :=
  inv_pos.mpr (pow_pos (bracket_pos x) _)

private theorem decayWeight_shift (n : ℕ) (x y : ℝ³) {R : ℝ} (hy : ‖y‖ ≤ R) :
    decayWeight n (x+y) ≤ (2+R)^n * decayWeight n x := by
  have hn := norm_nonneg y |>.trans hy
  have hb : bracket x ≤ (2+R)*bracket (x+y) := by
    have hx : ‖x‖ ≤ ‖x+y‖+R := by
      simpa using (norm_sub_le (x+y) y).trans (add_le_add_right hy _)
    nlinarith [bracket_le_one_add_norm x,norm_le_bracket (x+y),one_le_bracket (x+y),
      mul_nonneg hn (sub_nonneg.mpr (one_le_bracket (x+y)))]
  unfold decayWeight
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos (bracket_pos x) _)).2
  rw [inv_mul_eq_div,div_le_iff₀ (pow_pos (bracket_pos (x+y)) _),← mul_pow]
  exact pow_le_pow_left₀ (bracket_pos x).le hb _

private theorem integral_direction_zero {η : ℝ³ → ℝ} (hη : ContDiff ℝ ∞ η)
    (hs : HasCompactSupport η) (v : ℝ³) : (∫ x, fderiv ℝ η x v) = 0 := by
  have hI := ((smooth_direction hη v).continuous).integrable_of_hasCompactSupport (μ := volume) (directional_compact hs v)
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := v)
    (f := η) (g := fun _ ↦ (1:ℝ))
    (by simpa using hI)
    (by simp)
    (by simpa using hη.continuous.integrable_of_hasCompactSupport hs)
    (fun x _ ↦ hη.differentiable (by simp) x)
    (fun x _ ↦ differentiableAt_const _)
  simpa using he.symm

private theorem potential_far {η : ℝ³ → ℝ} (hη : Continuous η) (hs : HasCompactSupport η)
    {R : ℝ} (hR : 1 ≤ R) (hB : tsupport η ⊆ closedBall (0 : ℝ³) R) {x : ℝ³}
    (hx : 2*R < ‖x‖) :
    ‖newtonPotential η x‖ ≤ (4*Real.pi)⁻¹ * (2 * ∫ y, ‖η y‖) / ‖x‖ ∧
    ((∫ y, η y) = 0 →
      ‖newtonPotential η x‖ ≤ (4*Real.pi)⁻¹ * (2*R * ∫ y, ‖η y‖) / ‖x‖^2) := by
  have hκ : 0 ≤ (4*Real.pi)⁻¹ := by positivity
  have hx₀ : 0 < ‖x‖ := by linarith
  have hdist (y : ℝ³) (hy : y ∈ tsupport η) : ‖x‖/2 ≤ ‖x-y‖ := by
    have hh := mem_closedBall_zero_iff.mp (hB hy)
    linarith [norm_sub_norm_le x y]
  have hw (y : ℝ³) (hy : y ∈ tsupport η) : ‖x-y‖⁻¹ ≤ 2 / ‖x‖ := by
    calc
      _ ≤ (‖x‖/2)⁻¹ := inv_anti₀ (by positivity) (hdist y hy)
      _ = _ := by ring
  have hJ := hη.norm.integrable_of_hasCompactSupport (μ := volume) hs.norm
  have hI := potential_integrable hη hs x
  have hn (y : ℝ³) (hy : y ∈ tsupport η) :
      ‖‖x-y‖⁻¹ - ‖x‖⁻¹‖ ≤ 2*R/‖x‖^2 := by
    have hd := hdist y hy
    have hd₀ : 0 < ‖x-y‖ := (half_pos hx₀).trans_le hd
    have hdy := mem_closedBall_zero_iff.mp (hB hy)
    rw [inv_sub_inv hd₀.ne' hx₀.ne',norm_div,Real.norm_of_nonneg (mul_nonneg hd₀.le hx₀.le)]
    have hnum : ‖‖x‖-‖x-y‖‖ ≤ R := by
      exact (show ‖‖x‖-‖x-y‖‖ ≤ ‖y‖ from by simpa only [Real.norm_eq_abs, sub_sub_cancel] using (abs_norm_sub_norm_le x (x-y))).trans hdy
    apply (div_le_div_of_nonneg_right hnum (by positivity)).trans
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd hx₀.le) (show 0 ≤ 2*R by positivity)]
  have hext (w : ℝ³ → ℝ) {C : ℝ} (hC : 0 ≤ C) (h : ∀ y ∈ tsupport η, ‖w y‖ ≤ C) :
      ∀ y, ‖η y * w y‖ ≤ C * ‖η y‖ := by
    intro y
    by_cases hy : y ∈ tsupport η
    · rw [norm_mul,mul_comm C]
      exact mul_le_mul_of_nonneg_left (h y hy) (norm_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul,norm_zero,mul_zero]
  have hf (w : ℝ³ → ℝ) {C : ℝ} (hC : 0 ≤ C) (h : ∀ y ∈ tsupport η, ‖w y‖ ≤ C) :
      ‖∫ y, η y * w y‖ ≤ C * ∫ y, ‖η y‖ := by
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le (hJ.const_mul C) (.of_forall (hext w hC h))
  unfold newtonPotential
  simp only [norm_mul, Real.norm_of_nonneg hκ, div_eq_mul_inv]
  constructor
  · have hb := hf (fun y ↦ ‖x-y‖⁻¹) (C := 2 / ‖x‖) (by positivity)
      (fun y hy ↦ by rw [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]; exact hw y hy)
    exact (mul_le_mul_of_nonneg_left hb hκ).trans_eq (by ring)
  · intro hzero
    have hh : (∫ y, η y * ‖x-y‖⁻¹) = ∫ y, η y * (‖x-y‖⁻¹-‖x‖⁻¹) := by
      simp only [mul_sub]
      rw [integral_sub (by simpa [div_eq_mul_inv] using hI)
        ((hη.integrable_of_hasCompactSupport (μ := volume) hs).mul_const _),integral_mul_const,hzero,zero_mul,sub_zero]
    rw [hh]
    have hb := hf (fun y ↦ ‖x-y‖⁻¹-‖x‖⁻¹) (C := 2*R / ‖x‖^2) (by positivity) hn
    exact (mul_le_mul_of_nonneg_left hb hκ).trans_eq (by ring)

private theorem potential_decay {η : ℝ³ → ℝ} (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η)
    (n : ℕ) (hn : n = 1 ∨ (n = 2 ∧ (∫ y, η y) = 0)) :
    ∃ C ≥ 0, ∀ x, ‖newtonPotential η x‖ ≤ C * decayWeight n x := by
  obtain ⟨R₀,hR₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ³)).mp hs.isCompact.isBounded
  let R := max R₀ 1
  have hR : 1 ≤ R := le_max_right _ _
  have hsR := hR₀.trans (closedBall_subset_closedBall (le_max_left R₀ (1:ℝ)))
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : ℝ³) (2*R)).exists_bound_of_continuousOn
    (potential_smooth_deriv hη hs).1.continuous.continuousOn
  let C₀ := (4*Real.pi)⁻¹ * (2*R * ∫ y, ‖η y‖)
  have hC₀ : 0 ≤ C₀ := by
    dsimp [C₀]
    exact mul_nonneg (by positivity) (mul_nonneg (by linarith) (integral_nonneg (fun _ ↦ abs_nonneg _)))
  let C := (max M 0) * (1+2*R)^n + C₀*2^n
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,fun x ↦ ?_⟩
  have hpos := decayWeight_pos n x
  have hbr := bracket_pos x
  by_cases hx : ‖x‖ ≤ 2*R
  · have hb : bracket x ≤ 1+2*R := (bracket_le_one_add_norm x).trans (add_le_add_right hx _)
    have hMC : max M 0 * bracket x^n ≤ C := by
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbr.le hb n) (le_max_right _ _)).trans ?_
      dsimp [C]
      exact le_add_of_nonneg_right (by positivity)
    exact (hM x (mem_closedBall_zero_iff.mpr hx)).trans ((le_max_left _ _).trans (by
      unfold decayWeight
      rw [← div_eq_mul_inv,le_div_iff₀ (pow_pos hbr _)]
      exact hMC))
  · have hx' : 2*R < ‖x‖ := lt_of_not_ge hx
    have hxb : bracket x ≤ 2*‖x‖ := (bracket_le_one_add_norm x).trans (by linarith)
    have hfar := potential_far hη.continuous hs hR hsR hx'
    have hfar' : ‖newtonPotential η x‖ ≤ C₀/‖x‖^n := by
      rcases hn with rfl | ⟨rfl,hzero⟩
      · rw [pow_one]
        refine hfar.1.trans (div_le_div_of_nonneg_right ?_ (norm_nonneg _))
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right (by linarith) (integral_nonneg fun _ ↦ abs_nonneg _)
      · exact hfar.2 hzero
    refine hfar'.trans ?_
    unfold decayWeight
    have hx₀ : 0 < ‖x‖ := by linarith
    rw [← div_eq_mul_inv,div_le_div_iff₀ (pow_pos hx₀ _) (pow_pos hbr _)]
    calc
      _ ≤ C₀ * (2*‖x‖)^n := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbr.le hxb n) hC₀
      _ = C₀*2^n*‖x‖^n := by rw [mul_pow,mul_assoc C₀]
      _ ≤ C*‖x‖^n := mul_le_mul_of_nonneg_right
        (show C₀*2^n ≤ C from le_add_of_nonneg_left (by positivity)) (by positivity)

private def radialPotential (η : ℝ³ → ℝ) (p : ℝ³ × ℝ) : ℝ :=
  p.2 * sphericalMean (fun z ↦ newtonPotential η (p.1+z)) p.2

private theorem radialPotential_smooth {η : ℝ³ → ℝ} (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η) :
    ContDiff ℝ ∞ (radialPotential η) := by
  let G (p : ℝ³ × ℝ) (z : ℝ³) := newtonPotential η (p.1+p.2•z)
  have hG : ContDiff ℝ ∞ (uncurry G) :=
    (potential_smooth_deriv hη hs).1.comp (by fun_prop)
  exact contDiff_snd.mul (integral_sphere_param hG)

private theorem radialPotential_exterior {η : ℝ³ → ℝ} (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η)
    {R : ℝ} (hR : 1 ≤ R) (hB : tsupport η ⊆ closedBall (0 : ℝ³) R) {x : ℝ³} (hx : ‖x‖ ≤ R) :
    ∀ r > 2*R, deriv (fun s ↦ radialPotential η (x,s)) r = 0 := by
  let V := newtonPotential η
  let g (z : ℝ³) := V (x+z)
  let N (r : ℝ) := radialPotential η (x,r)
  have hV := (potential_smooth_deriv hη hs).1
  have hg : ContDiff ℝ ∞ g := hV.comp (contDiff_const.add contDiff_id)
  have hN : ContDiff ℝ ∞ N := (radialPotential_smooth hη hs).comp (contDiff_const.prodMk contDiff_id)
  let s := Ioi (2*R)
  have hd : EqOn (deriv (deriv N)) 0 s := by
    intro r hr
    change 2*R < r at hr
    change deriv (deriv (fun r ↦ r * sphericalMean g r)) r = 0
    rw [sphericalMean_radial hg (by linarith),translated_laplacian hV,potential_laplacian hη hs]
    have hvan (z : sphere (0 : ℝ³) 1) : η (x+r•(z:ℝ³)) = 0 := by
      apply image_eq_zero_of_notMem_tsupport (f := η)
      intro hz
      have hh := mem_closedBall_zero_iff.mp (hB hz)
      have hn : ‖r • (z:ℝ³)‖ = r := by
        rw [norm_smul,Real.norm_of_nonneg (by linarith),mem_sphere_zero_iff_norm.mp z.2,mul_one]
      have htri := norm_sub_le (x+r•(z:ℝ³)) x
      rw [add_sub_cancel_left,hn] at htri
      linarith
    simp [sphericalMean, hvan]
  obtain ⟨d,hd'⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero
    (convex_Ioi (2*R)).isPreconnected ((hN.deriv' (n := ∞)).differentiable (by simp)).differentiableOn hd
  obtain ⟨q,hq⟩ := isOpen_Ioi.exists_eq_add_of_deriv_eq (convex_Ioi (2*R)).isPreconnected
    (hN.differentiable (by simp)).differentiableOn
    ((by fun_prop : Differentiable ℝ (fun r : ℝ ↦ d*r))).differentiableOn
    (show EqOn (deriv N) (deriv (fun r ↦ d*r)) s from by
      intro r hr
      rw [hd' r hr]
      simp)
  obtain ⟨C,hC,hC'⟩ := potential_decay hη hs 1 (Or.inl rfl)
  let B := 2*C*Measure.real ((volume : Measure ℝ³).toSphere) univ
  have hB₀ : 0 ≤ B := by dsimp [B]; positivity
  have hNb (r : ℝ) (hr : r ∈ s) : ‖N r‖ ≤ B := by
    have hr' : 0 < r := by change 2*R < r at hr; linarith
    have hb (z : sphere (0 : ℝ³) 1) : ‖V (x+r•(z:ℝ³))‖ ≤ 2*C/r := by
      have hn : ‖r•(z:ℝ³)‖ = r := by
        rw [norm_smul,Real.norm_of_nonneg hr'.le,mem_sphere_zero_iff_norm.mp z.2,mul_one]
      have htri := norm_sub_le (x+r•(z:ℝ³)) x
      rw [add_sub_cancel_left,hn] at htri
      have hbr : r/2 ≤ bracket (x+r•(z:ℝ³)) := by
        have hnorm := norm_le_bracket (x+r•(z:ℝ³))
        change 2*R < r at hr
        linarith
      refine (hC' _).trans ?_
      unfold decayWeight
      rw [pow_one]
      exact (mul_le_mul_of_nonneg_left (inv_anti₀ (half_pos hr') hbr) hC).trans_eq (by ring)
    have hmean := norm_integral_le_of_norm_le_const (μ := (volume : Measure ℝ³).toSphere)
      (.of_forall hb)
    change ‖r * (∫ z : sphere (0 : ℝ³) 1, V (x+r•(z:ℝ³)) ∂(volume : Measure ℝ³).toSphere)‖ ≤ _
    rw [norm_mul,Real.norm_of_nonneg hr'.le]
    exact (mul_le_mul_of_nonneg_left hmean hr'.le).trans_eq (by dsimp [B]; field_simp)
  have hd₀ : d = 0 := by
    by_contra hn
    let r := max (2*R+1) ((B+|q|+1)/|d|)
    have hr : r ∈ s := lt_of_lt_of_le (by linarith : 2*R < 2*R+1) (le_max_left _ _)
    have hr₀ : 0 ≤ r := by change 2*R < r at hr; linarith
    have hq' := hNb r hr
    rw [hq hr] at hq'
    change ‖d*r+q‖ ≤ B at hq'
    have hbound := norm_sub_le (d*r+q) q
    rw [add_sub_cancel_right,norm_mul,Real.norm_of_nonneg hr₀,Real.norm_eq_abs d,Real.norm_eq_abs q] at hbound
    have hlo := le_max_right (2*R+1) ((B+|q|+1)/|d|)
    have hlo' := (div_le_iff₀ (abs_pos.mpr hn)).mp hlo
    nlinarith
  exact fun r hr ↦ (hd' r hr).trans hd₀


end GPFilament.Wave

end
