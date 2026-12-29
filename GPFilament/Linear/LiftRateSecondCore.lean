/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateAreaSecond
public import GPFilament.Linear.LiftRateConnectionDensity
import GPFilament.Linear.LiftRateConnectionCoreBound
import GPFilament.Linear.LiftRateCoreBounds
import GPFilament.Linear.LiftStaticTimeJet

/-! # The second material derivative on the fixed core -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.LiftRate

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem second_material_lift_core_identity {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L)
    (s : ℝ) {y : ℝ²} (hy : y ∈ ball 0 B.R) :
    let b (r : ℝ) := fieldDivergence (B.Y · r) (B.point r s y) / 2
    ∀ {b₁ : ℝ}, HasDerivWithinAt b b₁ (Icc 0 B.T) t →
      movingDeriv B.T B.Y B.θ (timeLift B a) (B.point t s y) t =
        Complex.exp (Complex.I * B.Θ s y t) * (dephasedRate₂ B a s y t +
          (2*b t : ℝ) * dephasedRate B a s y t + ((b t)^2+b₁ : ℝ) * dephasedLift B a s y t) := by
  intro b b₁ hb
  let S := Icc 0 B.T
  let f := dephasedLift B a s y
  let g := dephasedRate B a s y
  let J := dephasedRate₂ B a s y t
  let Z (r : ℝ) := g r + (b r : ℂ)*f r
  have Ht := H t ht
  have hT := Ht.toIsMovingTube.positive.2.1
  have hZ (r : ℝ) (hr : r ∈ S) :
      timeLift B a (B.point r s y) r = Complex.exp (Complex.I * B.Θ s y r) * Z r := by
    have hf := (dephasedLift_derivatives (H r hr) a s hy).1
    have h := LiftStatic.movingDeriv_lift_eq (H r hr) ha hp s hy hf.differentiableWithinAt
    change _ = Complex.exp (Complex.I * B.Θ s y r) *
      (derivWithin f S r + (b r : ℂ)*f r) at h
    rw [hf.derivWithin (uniqueDiffOn_Icc hT r hr)] at h
    exact h
  have H₀ := (dephasedLift_derivatives Ht a s hy).1
  have H₁ : HasDerivWithinAt g J S t := (dephasedLift_derivatives Ht a s hy).2
  have hb' := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t hb
  have H₂ := H₁.add (hb'.mul H₀)
  change HasDerivWithinAt Z _ S t at H₂
  rw [LiftStatic.movingDeriv_tube_rotated Ht (timeLift_slab Ht ha hp).1 s hy
    H₂.differentiableWithinAt hZ,H₂.derivWithin (uniqueDiffOn_Icc hT t ht)]
  simp only [Z,Function.comp_apply,Complex.ofRealCLM_apply,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_ofNat,Complex.ofReal_pow]
  change Complex.exp (Complex.I * B.Θ s y t) * _ =
    Complex.exp (Complex.I * B.Θ s y t) * (J + 2*(b t : ℂ)*g t + ((b t : ℂ)^2+(b₁ : ℂ))*f t)
  ring

/-- The core contributes only order `c` to the twice-differentiated source. -/
theorem second_material_lift_core_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) :
    ∃ C ≥ 0, ∀ {P B μ}
      (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (_ht : t ∈ Icc 0 B.T)
      {a : ℝ → ℝ²}, ContDiff ℝ ∞ a → Periodic a B.L → B.d ≤ 1 → B.ε ≤ 1 →
      K * B.ε * |Real.log B.ε| ≤ 1 → ∀ s (y : ℝ²), ‖y‖ ≤ 2*B.r₁ →
        ‖Complex.I * (B.c : ℂ) * movingDeriv B.T B.Y B.θ (timeLift B a) (B.point t s y) t‖ ≤
          C * B.c * ‖a s‖ := by
  obtain ⟨A,hA,hAB⟩ := coreTranslation_time_bounds hw
  let k := max 0 K
  let M := k*(40*k^7+32*k^5+35*k^3)+9*k^2/2
  let C := 2*A*(1+3*k+(3*k/2)^2+M)
  refine ⟨C,by unfold C M; positivity,?_⟩
  intro P B μ H t ht a ha hp hd he hsmall s y hy
  have Ht := H t ht
  have hK := zero_lt_one.trans_le (gram_background_K Ht)
  have hk : k = K := max_eq_right hK.le
  have hyR : y ∈ ball 0 B.R := mem_ball_zero_iff.mpr (hy.trans_lt (by
    linarith only [Ht.scales.2.2.2.2.2.1,Ht.scales.2.2.2.2.2.2.2.1]))
  obtain ⟨b₁,hb₁,hb₁B⟩ := material_divergence_rate H ht hd s hyR
  let b := fieldDivergence (B.Y · t) (B.point t s y) / 2
  let n := 2*‖a s‖*A
  have hc : 0 ≤ B.c := by unfold FilamentData.c; positivity
  have hJ (i : Fin 2) := hAB Ht he hsmall s i y hy
  have h₀ : ‖dephasedLift B a s y t‖ ≤ n := weighted_sum_norm (a s) _ (fun i ↦ (hJ i).1)
  have h₁ : ‖dephasedRate B a s y t‖ ≤ n := weighted_sum_norm (a s) _ (fun i ↦ (hJ i).2.1)
  have h₂ : ‖dephasedRate₂ B a s y t‖ ≤ n := weighted_sum_norm (a s) _ (fun i ↦ (hJ i).2.2.1)
  have hb : |b| ≤ 3*K/2 := by
    unfold b
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact div_le_div_of_nonneg_right (LiftStatic.lift_divergence_le Ht _) (by norm_num)
  have hb' : |2*b| ≤ 3*K := by
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact (mul_le_mul_of_nonneg_left hb (by norm_num)).trans_eq (by ring)
  have hM : |b^2+b₁| ≤ (3*K/2)^2+M := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [← abs_pow] at h
    exact (abs_add_le ..).trans (add_le_add h (by simpa only [M,hk] using hb₁B))
  have hid := second_material_lift_core_identity H ht ha hp s hyR hb₁
  change _ = Complex.exp (Complex.I * B.Θ s y t) * (dephasedRate₂ B a s y t +
    (2*b : ℝ) * dephasedRate B a s y t + (b^2+b₁ : ℝ) * dephasedLift B a s y t) at hid
  rw [hid,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc,norm_mul,
    Complex.norm_exp]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    zero_mul,mul_zero,sub_zero,Real.exp_zero,one_mul]
  have hterm₁ : ‖(2*b : ℝ) * dephasedRate B a s y t‖ ≤ 3*K*n := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul hb' h₁ (norm_nonneg _) (by positivity)
  have hterm₂ : ‖(b^2+b₁ : ℝ) * dephasedLift B a s y t‖ ≤ ((3*K/2)^2+M)*n := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul hM h₀ (norm_nonneg _) ((abs_nonneg _).trans hM)
  have hsum := ((norm_add_le ..).trans (add_le_add
    ((norm_add_le ..).trans (add_le_add h₂ hterm₁)) hterm₂))
  exact (mul_le_mul_of_nonneg_left hsum hc).trans_eq (by dsimp only [n,C]; rw [hk]; ring)

end GPFilament.LiftRate

end
