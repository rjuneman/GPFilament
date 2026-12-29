/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.EnergyPartsNorm
import GPFilament.Linear.RegionalComparison
import GPFilament.Linear.Moving

/-! # The moving form controlled by its gradient and mass terms -/

@[expose] public noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace

namespace GPFilament.EnergyParts

open Regional

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e" => fun i : Fin 3 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ³)

theorem small_scales : ∃ ε₀ > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
    0 < ε^2 * |Real.log ε| ∧ ε^2 * |Real.log ε| ≤ 1 ∧ ε^(3/4:ℝ) ≤ 1/2 ∧ ε^(7/8:ℝ) ≤ 1/4 := by
  obtain ⟨ε₁,hε₁,h⟩ := eventually_log_small (M := 1) (η := 1) (p := 2) (q := 0)
    zero_lt_one (by norm_num)
  refine ⟨min ε₁ (min (Real.exp (-1)) (1/16)),lt_min hε₁ (lt_min (Real.exp_pos _) (by norm_num)),?_⟩
  intro ε hε hle
  have hεe := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hlog : Real.log ε ≤ -1 := (Real.log_le_iff_le_exp hε).2 hεe
  have hεb : ε ≤ 1/16 := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsqrt : ε ^ (1/2:ℝ) ≤ 1/4 := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_sqrt hεb).trans_eq (by norm_num)
  have hc := h hε (hle.trans (min_le_left _ _))
  rw [Real.rpow_zero,one_mul,one_mul,show ε ^ (2:ℝ) = ε^2 by norm_num] at hc
  refine ⟨mul_pos (sq_pos_of_pos hε) (abs_pos.mpr (by linarith)),by nlinarith [sq_nonneg ε],?_,?_⟩
  · exact ((Real.rpow_le_rpow_of_exponent_ge hε (by linarith) (by norm_num : (1/2:ℝ) ≤ 3/4)).trans hsqrt).trans (by norm_num)
  · exact (Real.rpow_le_rpow_of_exponent_ge hε (by linarith) (by norm_num : (1/2:ℝ) ≤ 7/8)).trans hsqrt

theorem norm_V_le_two {w : ℝ → ℝ} (hw : IsVortexProfile w) {K : ℝ} {B : FilamentData} {t : ℝ}
    (H : IsStaticBackground w K B t) (hε₃ : B.ε^(3/4:ℝ) ≤ 1/2) (hε₇ : B.ε^(7/8:ℝ) ≤ 1/4)
    (x : ℝ³) : ‖B.V x t‖ ≤ 2 := by
  by_cases hx : B.R ≤ B.dist t x
  · exact (H.outside x hx).1.2
  have hR : B.dist t x < radius B := by rw [(scales H).2.2.2.2.1]; linarith [(scales H).2.2.2.1]
  obtain ⟨s,_,y,hy,rfl⟩ := exists_coords H hR
  rw [norm_V_point H s hy]
  by_cases hr : B.r₁ ≤ ‖y‖
  · have hn := (modulus_bounds H hw hε₃ s hy hr).2
    have hw₁ := hw.lt_one ((scales H).2.2.1.trans_le hr)
    linarith
  · have hcore := (H.core s y (mem_closedBall_zero_iff.mpr (by linarith [(scales H).2.2.1]))).1
    have hW : ‖GLSolvability.vortex w y‖ ≤ 1 := by
      rw [← vortex_eq w,hw.norm_vortex y]
      by_cases hy₀ : ‖y‖ = 0
      · rw [hy₀,hw.apply_zero]; norm_num
      · exact (hw.lt_one ((norm_nonneg y).lt_of_ne (Ne.symm hy₀))).le
    have hv := (norm_sub_le (B.v s y t - GLSolvability.vortex w y) (-GLSolvability.vortex w y))
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at hv
    linarith

private theorem gradient_comparison (A : ℝ³ →L[ℝ] ℂ) :
    ‖A‖^2 ≤ 3 * (∑ i, ‖A (e i)‖^2) ∧ (∑ i, ‖A (e i)‖^2) ≤ 3 * ‖A‖^2 := by
  have h := Regional.norm_le_frame (EuclideanSpace.basisFun (Fin 3) ℝ) A
  simp only [EuclideanSpace.basisFun_apply] at h
  have hpow := pow_le_pow_left₀ (norm_nonneg _) h 2
  constructor
  · refine hpow.trans ?_
    simp only [Fin.sum_univ_three]
    nlinarith [sq_nonneg (‖A (e 0)‖-‖A (e 1)‖),sq_nonneg (‖A (e 0)‖-‖A (e 2)‖),
      sq_nonneg (‖A (e 1)‖-‖A (e 2)‖)]
  · calc
      _ ≤ ∑ _i : Fin 3, ‖A‖^2 := by
        apply Finset.sum_le_sum
        intro i _
        apply pow_le_pow_left₀ (norm_nonneg _)
        simpa only [PiLp.norm_single,norm_one,mul_one] using A.le_opNorm (e i)
      _ = _ := by simp

private theorem diagonal_density {w : ℝ → ℝ} (hw : IsVortexProfile w) {K : ℝ} {B : FilamentData} {t : ℝ}
    (H : IsStaticBackground w K B t) (hc : 0 ≤ B.c) (hθ : ∀ x, B.c * |B.θ x t| ≤ K)
    (hε₃ : B.ε^(3/4:ℝ) ≤ 1/2) (hε₇ : B.ε^(7/8:ℝ) ≤ 1/4) (h : ℝ³ → ℂ) (x : ℝ³) :
    let b := movingDensity B.c (B.V · t) (B.Y · t) (B.θ · t) h h x
    ‖fderiv ℝ h x‖^2 ≤ 6*(b+(13+ |K|)*‖h x‖^2) ∧
      b ≤ 4*‖fderiv ℝ h x‖^2+(13+ |K|)*‖h x‖^2 := by
  let A := fderiv ℝ h x
  let a := ‖A‖
  let d := ‖h x‖
  let v := ‖B.V x t‖
  let G := ∑ i, ‖A (e i)‖^2
  have hv : v ≤ 2 := norm_V_le_two hw H hε₃ hε₇ x
  have hv₂ : v^2 ≤ 4 := by nlinarith only [hv,norm_nonneg (B.V x t)]
  have hp : |⟪B.V x t,h x⟫_ℝ| ≤ v*d := abs_real_inner_le_norm _ _
  have hp₂ := pow_le_pow_left₀ (abs_nonneg _) hp 2
  rw [sq_abs,mul_pow] at hp₂
  have hp' : ⟪B.V x t,h x⟫_ℝ ^ 2 ≤ 4*d^2 :=
    hp₂.trans (mul_le_mul_of_nonneg_right hv₂ (sq_nonneg _))
  have hθ' : |B.c * B.θ x t| ≤ |K| := by
    rw [abs_mul,abs_of_nonneg hc]
    exact (hθ x).trans (le_abs_self _)
  have hY := (H.velocity x).trans hε₇
  have htr : |B.c * ⟪Complex.I*h x,A (B.Y x t)⟫_ℝ| ≤ (1/4)*d*a := by
    rw [abs_mul,abs_of_nonneg hc]
    have hn := A.le_opNorm (B.Y x t)
    have hi := abs_real_inner_le_norm (Complex.I*h x) (A (B.Y x t))
    rw [norm_mul,Complex.norm_I,one_mul] at hi
    calc
      _ ≤ B.c * (d*(a*‖B.Y x t‖)) :=
        mul_le_mul_of_nonneg_left (hi.trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _))) hc
      _ = (B.c * ‖B.Y x t‖)*(d*a) := by ring
      _ ≤ (1/4)*(d*a) := mul_le_mul_of_nonneg_right hY (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = _ := by ring
  have hθlow := mul_le_mul_of_nonneg_right (neg_le_of_abs_le hθ') (sq_nonneg d)
  have hθup := mul_le_mul_of_nonneg_right (le_of_abs_le hθ') (sq_nonneg d)
  have htrlo := neg_le_of_abs_le htr
  have htrhi := le_of_abs_le htr
  have hpotlo : -(d^2) ≤ (v^2-1)*d^2 := by
    nlinarith only [mul_nonneg (sq_nonneg v) (sq_nonneg d)]
  have hpotup : (v^2-1)*d^2 ≤ 3*d^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hv₂ (sq_nonneg d)]
  obtain ⟨haG,hGa⟩ := gradient_comparison A
  change a^2 ≤ 6*(movingDensity B.c (B.V · t) (B.Y · t) (B.θ · t) h h x+(13+ |K|)*d^2) ∧
    movingDensity B.c (B.V · t) (B.Y · t) (B.θ · t) h h x ≤ 4*a^2+(13+ |K|)*d^2
  have heq : movingDensity B.c (B.V · t) (B.Y · t) (B.θ · t) h h x =
      G+(v^2-1)*d^2+2*⟪B.V x t,h x⟫_ℝ^2-B.c*⟪Complex.I*h x,A (B.Y x t)⟫_ℝ+B.c*B.θ x t*d^2 := by
    simp only [movingDensity,real_inner_self_eq_norm_sq,G,A,v,d]
    ring
  rw [heq]
  change a^2 ≤ 3*G at haG
  change G ≤ 3*a^2 at hGa
  constructor <;> nlinarith only [haG,hGa,htrlo,htrhi,hθlow,hθup,hpotlo,hpotup,hp',sq_nonneg (a-d),
    sq_nonneg ⟪B.V x t,h x⟫_ℝ]

theorem diagonal_bounds {w : ℝ → ℝ} (hw : IsVortexProfile w) {K : ℝ} {B : FilamentData} {t : ℝ}
    (H : IsStaticBackground w K B t) (hc : 0 ≤ B.c) (hθ : ∀ x, B.c * |B.θ x t| ≤ K)
    (hε₃ : B.ε^(3/4:ℝ) ≤ 1/2) (hε₇ : B.ε^(7/8:ℝ) ≤ 1/4)
    {h : ℝ³ → ℂ} (hh : IsSobolevSmooth h) :
    let b := movingForm B.c (B.V · t) (B.Y · t) (B.θ · t) h h
    derivativeEnergy h ≤ 6*(b+(13+ |K|)*mass h) ∧ b ≤ 4*derivativeEnergy h+(13+ |K|)*mass h := by
  have hi := (movingForm_eq_operator (c := B.c) H.scales.2.2.1 H.data (time_mem H) hh hh).1
  have hd := derivative_integrable hh
  have hm := mass_integrable hh
  have h₁ := integral_mono hd ((hi.add (hm.const_mul (13+ |K|))).const_mul 6)
    (fun x ↦ (diagonal_density hw H hc hθ hε₃ hε₇ h x).1)
  have h₂ := integral_mono hi ((hd.const_mul 4).add (hm.const_mul (13+ |K|)))
    (fun x ↦ (diagonal_density hw H hc hθ hε₃ hε₇ h x).2)
  simp only [Pi.add_apply] at h₁ h₂
  rw [integral_const_mul,integral_add hi (hm.const_mul (13+ |K|)),integral_const_mul] at h₁
  rw [integral_add (hd.const_mul 4) (hm.const_mul (13+ |K|)),integral_const_mul,integral_const_mul] at h₂
  exact ⟨h₁,h₂⟩

end GPFilament.EnergyParts
