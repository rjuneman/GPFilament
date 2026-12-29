/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateRemainderFields
import GPFilament.Linear.LiftGramJets
import GPFilament.Linear.LiftEnergyTangentBounds
import GPFilament.Linear.PhaseFormJets
import GPFilament.Linear.RegionalGeometry

/-! # The tangential derivative and mass density of the material remainder -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Function Filter
open scoped ContDiff Topology

namespace GPFilament.LiftRate

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The factor on the exterior remainder, extended continuously over the core. -/
def remainderWeight (B : FilamentData) (y : ℝ²) : ℝ :=
  B.ε*(1+|Real.log (B.ε*max 1 ‖y‖)|)

theorem remainderWeight_continuous {B : FilamentData} (he : 0 < B.ε) : Continuous (remainderWeight B) := by
  have h : Continuous (fun y : ℝ² ↦ B.ε*max 1 ‖y‖) := (continuous_const.max continuous_norm).const_mul _
  exact (continuous_const.add (h.log (fun y ↦ (mul_pos he (zero_lt_one.trans_le (le_max_left 1 ‖y‖))).ne')).abs).const_mul _

theorem remainderWeight_nonneg {B : FilamentData} (he : 0 ≤ B.ε) (y : ℝ²) : 0 ≤ remainderWeight B y := by
  unfold remainderWeight
  positivity

theorem epsilon_log_le_remainderWeight {B : FilamentData} (he : 0 < B.ε) {K : ℝ} (hK : 1 ≤ K)
    {y : ℝ²} (hr : ‖y‖ ≤ 2*K) :
    B.ε*|Real.log B.ε| ≤ (1+Real.log (2*K))*remainderWeight B y := by
  let r := max 1 ‖y‖
  have hr₁ : 1 ≤ r := le_max_left _ _
  have hr₀ := zero_lt_one.trans_le hr₁
  have hR : r ≤ 2*K := max_le (by linarith) hr
  have hlog := Real.log_le_log hr₀ hR
  have hlog₀ := Real.log_nonneg hr₁
  have hh : Real.log B.ε = Real.log (B.ε*r) - Real.log r := by rw [Real.log_mul he.ne' hr₀.ne']; ring
  have hh' := abs_sub (Real.log (B.ε*r)) (Real.log r)
  rw [← hh,abs_of_nonneg hlog₀] at hh'
  unfold remainderWeight
  change B.ε*|Real.log B.ε| ≤ (1+Real.log (2*K))*(B.ε*(1+|Real.log (B.ε*r)|))
  have h := mul_nonneg (hlog₀.trans hlog) (abs_nonneg (Real.log (B.ε*r)))
  exact (mul_le_mul_of_nonneg_left (show |Real.log B.ε| ≤
    (1+Real.log (2*K))*(1+|Real.log (B.ε*r)|) by linarith only [h,hh',hlog]) he.le).trans_eq (by ring)

theorem remainder_outer_V {w K P B μ t} (hw : IsVortexProfile w) (H : IsLiftBackground w K P B μ t)
    (hd : B.d ≤ 1) (hm : B.ε^(3/4:ℝ) ≤ 1/2) (s : ℝ) {y : ℝ²} (hr : B.r₁ ≤ ‖y‖) (hy : y ∈ ball 0 B.R) :
    B.V (B.point t s y) t ≠ 0 ∧ ‖B.V (B.point t s y) t‖ ≤ 2 := by
  have hS := H.toIsRateBackground.toIsStaticBackground
  have hrB := (gram_scaled_radius H hd (mem_ball_zero_iff.mp hy).le).2
  have h := Regional.modulus_bounds hS hw hm s hrB hr
  rw [← Regional.norm_V_point hS s hrB] at h
  have hpos := hw.pos (zero_lt_one.trans_le (H.scales.2.2.2.2.2.1.trans hr))
  have hlt := hw.lt_one (zero_lt_one.trans_le (H.scales.2.2.2.2.2.1.trans hr))
  exact ⟨norm_ne_zero_iff.mp (by linarith only [hpos,h.1]),by linarith only [hlt,h.2]⟩

set_option maxHeartbeats 850000 in
theorem remainder_pointwise_tangential {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ)
    (d : ℝ) (hd₀ : 0 < d) (hd₁ : d ≤ 1) :
    ∃ C ≥ 0, ∀ {B μ} (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ}
      (_ht : t ∈ Icc 0 B.T), B.d = d → B.ε ≤ 1 → 1 ≤ |Real.log B.ε| →
      K*B.ε*|Real.log B.ε| ≤ 1 → B.ε^(3/4:ℝ) ≤ 1/2 →
      ∀ {a : ℝ → ℝ²}, ContDiff ℝ ∞ a → Periodic a B.L → ∀ s (y : ℝ²), y ∈ ball 0 B.R →
        let ζ := materialRemainder B a t
        let Q := quotient (B.V · t) ζ
        let F := C*B.ε*remainderWeight B y*(‖a s‖+‖deriv a s‖)
        ‖ζ (B.point t s y)‖ ≤ C*remainderWeight B y*‖a s‖ ∧
          (‖y‖ ≤ 2*B.r₁ → ‖fderiv ℝ ζ (B.point t s y) (B.tangent t s)‖ ≤ F) ∧
          (B.r₁ < ‖y‖ → ‖fderiv ℝ Q (B.point t s y) (B.tangent t s)‖ ≤ F) := by
  obtain ⟨A,hA,hCore⟩ := raw_remainder_core_jet hw K
  obtain ⟨D,hD,hExt⟩ := exterior_remainder_sum_jet hw K P d hd₀ hd₁
  let k := max 1 K
  let C₀ := A*(1+Real.log (2*k))
  let C := (1+2*k*(1+2*k^2))*C₀+(2+2*k*(1+k))*D
  have hk : 1 ≤ k := le_max_left _ _
  have hk₀ : 0 ≤ k := zero_le_one.trans hk
  have hC₀ : 0 ≤ C₀ := by unfold C₀; positivity [Real.log_nonneg (show 1 ≤ 2*k by linarith)]
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro B μ H t ht hd he hlog hsmall hm a ha hp s y hy ζ Q F
  have Ht := H t ht
  have hK := gram_background_K Ht
  have hK₀ := zero_le_one.trans hK
  have he₀ := Ht.scales.2.2.2.1
  have hkK : k = K := max_eq_right hK
  have hd' := hd.trans_le hd₁
  have hrB := mem_ball_zero_iff.mp hy
  have hrK (hr : ‖y‖ ≤ 2*B.r₁) : ‖y‖ ≤ 2*k := by
    rw [hkK]
    linarith only [hr,Ht.scales.2.2.2.2.2.2.1]
  have hCore' (hr : ‖y‖ ≤ 2*B.r₁) := hCore H ht hd' he hlog hsmall ha hp s y hr
  have hweight := remainderWeight_nonneg he₀.le y
  have hζ := (materialRemainder_sobolev Ht ha hp).1
  have hcM : C₀ ≤ C := by
    unfold C
    nlinarith only [mul_nonneg (show 0 ≤ 2*k*(1+2*k^2) by positivity) hC₀,
      mul_nonneg (show 0 ≤ 2+2*k*(1+k) by positivity) hD]
  have hcD : 2*D ≤ C := by
    unfold C
    nlinarith only [mul_nonneg (show 0 ≤ 1+2*k*(1+2*k^2) by positivity) hC₀,
      mul_nonneg (show 0 ≤ 2*k*(1+k) by positivity) hD]
  have h₀ (hr : ‖y‖ ≤ 2*B.r₁) : A*(B.ε*|Real.log B.ε|) ≤ C₀*remainderWeight B y := by
    exact (mul_le_mul_of_nonneg_left (epsilon_log_le_remainderWeight he₀ hk (hrK hr)) hA).trans_eq (by unfold C₀; ring)
  refine ⟨?_,?_,?_⟩
  · by_cases hr : ‖y‖ ≤ 2*B.r₁
    · exact (hCore' hr).normal.value.trans (mul_le_mul_of_nonneg_right
        ((h₀ hr).trans (mul_le_mul_of_nonneg_right hcM hweight)) (norm_nonneg _))
    · have h' : B.r₁ ≤ ‖y‖ := by linarith only [lt_of_not_ge hr,Ht.scales.2.2.2.2.2.1]
      have e := (hExt H ht hd he ha s y h' hy).1.normal.value
      have heq : max 1 ‖y‖ = ‖y‖ := max_eq_right (Ht.scales.2.2.2.2.2.1.trans h')
      change ‖materialRemainder B a t (B.point t s y)‖ ≤ _
      rw [exterior_materialRemainder_eq hw Ht hd' ha hp s h' hy,norm_mul]
      have hN := mul_le_mul (remainder_outer_V hw Ht hd' hm s h' hy).2 e (norm_nonneg _) (by norm_num)
      refine hN.trans ?_
      have hh := mul_le_mul_of_nonneg_right hcD (mul_nonneg hweight (norm_nonneg (a s)))
      unfold remainderWeight at hh ⊢
      rw [heq] at hh ⊢
      exact (le_of_eq (by ring)).trans (hh.trans_eq (by ring))
  · intro hr
    have h := hCore' hr
    have hS := h.axial.gradient
    rw [← norm_deriv_eq_norm_fderiv] at hS
    refine (lift_tangent_le Ht s hrB.le (hζ.differentiable (by simp) _) hS h.normal.gradient).trans ?_
    have h1 := mul_le_mul_of_nonneg_right (h₀ hr) (show 0 ≤ ‖a s‖+‖deriv a s‖ by positivity)
    have h2 := mul_le_mul_of_nonneg_right (h₀ hr) (norm_nonneg (a s))
    have h3 := mul_le_mul (hrK hr) h2 (by positivity) (show 0 ≤ 2*k by positivity)
    have h4 := add_le_add h1 (mul_le_mul_of_nonneg_left h3 hK₀)
    rw [← mul_assoc K] at h4
    refine (mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2*K*B.ε by positivity)).trans ?_
    have hc : 2*k*(1+2*k^2)*C₀ ≤ C := by
      unfold C
      nlinarith only [hC₀,mul_nonneg (show 0 ≤ 2+2*k*(1+k) by positivity) hD]
    have h5 := mul_le_mul_of_nonneg_right hc
      (show 0 ≤ B.ε*remainderWeight B y*(‖a s‖+‖deriv a s‖) by positivity)
    have h6 := mul_nonneg (show 0 ≤ 4*k^3*C₀*B.ε*remainderWeight B y by positivity) (norm_nonneg (deriv a s))
    rw [hkK] at h5 h6
    dsimp only [F]
    rw [hkK]
    linarith only [h5,h6]
  · intro hr
    have h := (hExt H ht hd he ha s y hr.le hy).1
    have hN := (h.normal.const_mul (-Complex.I)).congr (show (fun z ↦ -Complex.I*remainderFactor w B μ a t s z) =ᶠ[𝓝 y]
        fun z ↦ Q (B.point t s z) by
      filter_upwards [isOpen_ball.mem_nhds hy,(isOpen_lt continuous_const continuous_norm).mem_nhds hr]
        with z hz hz' using (materialRemainder_quotient_eq hw Ht hd' ha hp s hz'.le hz).symm)
    have hA := (h.axial.const_mul (-Complex.I)).congr
      (Eventually.of_forall fun u ↦ (materialRemainder_quotient_eq hw Ht hd' ha hp u hr.le hy).symm)
    have hQ := (PhaseForm.smoothAt_quotient (Regional.slice_smooth Ht.toIsRateBackground.toIsStaticBackground) hζ
      (remainder_outer_V hw Ht hd' hm s hr.le hy).1).differentiableAt (by simp)
    have hS := hA.gradient
    have hY := hN.gradient
    rw [← norm_deriv_eq_norm_fderiv] at hS
    simp only [norm_neg,Complex.norm_I,one_mul] at hS hY
    refine (lift_tangent_le Ht s hrB.le hQ hS hY).trans ?_
    have hr₀ := zero_lt_one.trans_le (Ht.scales.2.2.2.2.2.1.trans hr.le)
    have hh : K*‖y‖*(D*B.ε/‖y‖*‖a s‖) = K*D*B.ε*‖a s‖ := by field_simp [hr₀.ne']
    rw [hh]
    have heq : max 1 ‖y‖ = ‖y‖ := max_eq_right (Ht.scales.2.2.2.2.2.1.trans hr.le)
    have heW : B.ε ≤ remainderWeight B y := by
      unfold remainderWeight
      nlinarith only [mul_nonneg he₀.le (abs_nonneg (Real.log (B.ε*max 1 ‖y‖)))]
    have h₁ := mul_le_mul_of_nonneg_right heW (show 0 ≤ K*D*‖a s‖ by positivity)
    have h₂ := mul_nonneg (show 0 ≤ K*D*remainderWeight B y by positivity) (norm_nonneg (deriv a s))
    have h₃ : K*D*B.ε*‖a s‖ ≤ K*D*remainderWeight B y*(‖a s‖+‖deriv a s‖) := by linarith only [h₁,h₂]
    have h₄ := mul_le_mul_of_nonneg_left (add_le_add_right h₃
      (D*B.ε*(1+|Real.log (B.ε*‖y‖)|)*(‖a s‖+‖deriv a s‖))) (show 0 ≤ 2*K*B.ε by positivity)
    refine h₄.trans ?_
    have hEq : B.ε*(1+|Real.log (B.ε*‖y‖)|) = remainderWeight B y := by rw [remainderWeight,heq]
    have hC' : 2*K*(1+K)*D ≤ C := by
      rw [← hkK]
      unfold C
      nlinarith only [mul_nonneg (show 0 ≤ 1+2*k*(1+2*k^2) by positivity) hC₀,hD]
    have h5 := mul_le_mul_of_nonneg_right hC' (show 0 ≤ B.ε*remainderWeight B y*(‖a s‖+‖deriv a s‖) by positivity)
    rw [show D*B.ε*(1+|Real.log (B.ε*‖y‖)|) = D*remainderWeight B y from by rw [← hEq]; ring]
    dsimp only [F]
    linarith only [h5]

end GPFilament.LiftRate

end
