/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftGramExterior
public import GPFilament.Linear.LiftGramArea
import GPFilament.Linear.LiftGramVortex
import GPFilament.Linear.LiftTube

/-! # Comparison of the exterior Gram density with the planar vortex -/

@[expose] public noncomputable section

open Set Metric
open scoped InnerProductSpace ContDiff

namespace GPFilament.LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The leading Gram density of the two vortex translations. -/
def gramVortexDensity (w : ℝ → ℝ) (y : ℝ²) : ℝ :=
  ⟪Complex.I * fderiv ℝ (GLSolvability.vortex w) y (EuclideanSpace.single 0 1),
    fderiv ℝ (GLSolvability.vortex w) y (EuclideanSpace.single 1 1)⟫_ℝ

theorem gram_vortex_det {w : ℝ → ℝ} (hw : IsVortexProfile w) {y : ℝ²} (hy : y ≠ 0) :
    gramVortexDensity w y = gramRadial w 0 y * gramAngular w 1 y -
      gramAngular w 0 y * gramRadial w 1 y := by
  unfold gramVortexDensity
  rw [← vortex_eq,residual_vortex_fderiv hw hy,residual_vortex_fderiv hw hy,
    mul_comm _ (residualUnit y),mul_comm _ (residualUnit y),lift_pairing_mul,
    lift_residual_unit_sq hy,one_mul,lift_pairing_eq_det,
    residualAmplitude_fderiv hw hy,residualAmplitude_fderiv hw hy]
  simp only [gramRadial,gramAngular,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,
    zero_add,add_zero,sub_zero,one_mul]

theorem gram_cutoff_sq_error {K : ℝ} {B : FilamentData} (H : IsMovingTube K B) (y : ℝ²) :
    |matchingCutoff (B.R / 4) y ^ 2 - 1| ≤ (32 / 7 / B.R) * ‖y‖ := by
  have hR := LiftGeometry.radius_pos H
  have hχ := gram_cutoff_abs_le B y
  have hχ' : matchingCutoff (B.R / 4) y ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) hχ
  by_cases h : ‖y‖ ≤ 7 / 8 * (B.R / 4)
  · rw [Matching.cutoff_one (by positivity) h]
    simp
    positivity
  · have hh : 1 ≤ (32 / 7 / B.R) * ‖y‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hR]
      linarith [le_of_not_ge h]
    rw [abs_of_nonpos (sub_nonpos.mpr hχ')]
    exact (by linarith [sq_nonneg (matchingCutoff (B.R / 4) y)] :
      -(matchingCutoff (B.R / 4) y ^ 2 - 1) ≤ 1).trans hh

theorem gram_modulus_exp_error {w K P B μ t} (hw : IsVortexProfile w)
    (H : IsLiftBackground w K P B μ t) (hd : B.d ≤ 1) (he₁ : B.ε ≤ 1)
    (s : ℝ) {y : ℝ²} (hr : B.r₁ ≤ ‖y‖) (hy : ‖y‖ ≤ B.R) :
    Real.exp (2 * (μ s y t).re) ≤ 4 ∧
      |Real.exp (2 * (μ s y t).re) - 1| ≤ 3 * Real.sqrt B.ε := by
  have he := H.toIsMovingTube.positive.2.2.1
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hr₁ := H.scales.2.2.2.2.2.1
  have hr₀ := zero_lt_one.trans_le (hr₁.trans hr)
  have hyS := mem_ball_zero_iff.mpr (gram_scaled_radius H hd hy).2
  have hv := (H.tubeField t ht s y hyS).2 (by linarith)
  have hw₀ := hw.pos hr₀
  have hh := H.modulus s y hyS hr
  rw [hv,norm_mul,← vortex_eq,hw.norm_vortex,Complex.norm_exp,mul_comm (w ‖y‖),
    mul_div_cancel_right₀ _ hw₀.ne'] at hh
  have hδ : B.ε ^ (3 / 4 : ℝ) ≤ 1 := Real.rpow_le_one he.le he₁ (by norm_num)
  have hδ' : B.ε ^ (3 / 4 : ℝ) ≤ Real.sqrt B.ε := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge he he₁ (by norm_num)
  let E := Real.exp (μ s y t).re
  have hE : E ≤ 2 := by linarith [(abs_le.mp hh).2]
  have hE₀ : 0 ≤ E := (Real.exp_pos _).le
  have heq : Real.exp (2 * (μ s y t).re) = E ^ 2 := by
    rw [← Real.exp_natCast_mul]
    norm_num [E]
  rw [heq]
  refine ⟨by nlinarith [mul_nonneg hE₀ (sub_nonneg.mpr hE)],?_⟩
  rw [show E ^ 2 - 1 = (E - 1) * (E + 1) by ring,abs_mul,abs_of_nonneg (by positivity : 0 ≤ E + 1)]
  exact (mul_le_mul (hh.trans hδ') (by linarith : E + 1 ≤ 3) (by positivity) (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _)

set_option maxHeartbeats 1000000 in
theorem gram_exterior_value_error {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ C ≥ 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ},
      IsLiftBackground w K P B μ t → B.d ≤ 1 → B.ε ≤ 1 →
      ∀ s (y : ℝ²), B.r₁ ≤ ‖y‖ → y ∈ ball 0 B.R →
        |gramDensity B 0 1 s t y - speed B.γ t * gramVortexDensity w y| ≤
          C * (Real.sqrt B.ε + B.R⁻¹) / ‖y‖ ^ 3 := by
  obtain ⟨A,hA,hAw⟩ := gram_vortex_jet_bounds hw
  let L := max K 0 * (4 * (P.factorial : ℝ) * Real.exp 1) + 21
  let M := 2 * max K 0 * ((2 : ℝ) ^ P * (P.factorial : ℝ) * Real.exp (1 / 2)) + 4
  let N := 16 * max K 0
  let D := 2 * M * (1 + L + N) + 2 * A * (M + 6 * max K 0)
  let C := (6 * max K 0 * D + 2 * A * (max K 0 ^ 2 + (9 / 2) * max K 0)) +
    2 * A * max K 0 * (32 / 7)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro B μ t H hd he₁ s y hr hy
  let r := ‖y‖
  let p (j : Fin 2) := gramRadial w j y
  let q (j : Fin 2) := gramAngular w j y
  let a (j : Fin 2) := (gramExteriorJet w B μ j s t y).re
  let b (j : Fin 2) := (gramExteriorJet w B μ j s t y).im
  let E := Real.exp (2 * (μ s y t).re)
  let χ := matchingCutoff (B.R / 4) y ^ 2
  let g := B.area t s y * χ * E
  let f := a 0 * b 1 - b 0 * a 1
  let f₀ := p 0 * q 1 - q 0 * p 1
  have hr₁ : 1 ≤ r := H.scales.2.2.2.2.2.1.trans hr
  have hr₀ := zero_lt_one.trans_le hr₁
  have he := H.toIsMovingTube.positive.2.2.1
  have hK := (zero_lt_one.trans_le (gram_background_K H)).le
  have hKmax : max K 0 = K := max_eq_left hK
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hR := LiftGeometry.radius_pos H.toIsMovingTube
  have hy' := (mem_ball_zero_iff.mp hy).le
  have hw₁ : |w r| ≤ 1 := by rw [abs_of_pos (hw.pos hr₀)]; exact (hw.lt_one hr₀).le
  have hdiv (D : ℝ) (hD : 0 ≤ D) : D / r ^ 2 ≤ D / r :=
    div_le_div_of_nonneg_left hD hr₀ (by nlinarith only [mul_le_mul_of_nonneg_right hr₁ hr₀.le])
  have hw_mul {v H₀ : ℝ} (hv : |v| ≤ H₀) : |w r * v| ≤ H₀ := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hw₁ (abs_nonneg _)).trans (by simpa using hv)
  have hμ : ‖fderiv ℝ (fun z ↦ μ s z t) y‖ ≤ L / r ^ 2 := by
    simpa only [tubeJet,iteratedDerivWithin_zero,iteratedDeriv_zero,norm_iteratedFDeriv_one,L,hKmax] using
      gram_modulus_normal_jet H hd he₁ (k := 0) (q := 0) (by decide) (by decide) s hr hy'
  have hμs : ‖fderiv ℝ (fun z ↦ μ s z t) y‖ ≤ M * Real.sqrt B.ε / r ^ 2 := by
    simpa only [tubeJet,iteratedDerivWithin_zero,iteratedDeriv_zero,norm_iteratedFDeriv_one,M,hKmax] using
      gram_modulus_normal_small H hd he₁ s hr hy'
  have hΘ : ‖fderiv ℝ (fun z ↦ B.Θ s z t) y‖ ≤ N / r := by
    simpa only [tubeJet,iteratedDerivWithin_zero,iteratedDeriv_zero,norm_iteratedFDeriv_one,N,hKmax] using
      gram_phase_jet H hd (k := 0) (q := 0) (by decide) (by decide) s hr hy'
  have hΘs : ‖fderiv ℝ (fun z ↦ B.Θ s z t) y‖ ≤ 6 * K * Real.sqrt B.ε := by
    simpa only [tubeJet,iteratedDerivWithin_zero,iteratedDeriv_zero,norm_iteratedFDeriv_one] using
      gram_phase_jet_small H hd he₁ s hr hy'
  have hcol (j : Fin 2) :
      |b j| ≤ (1 + L + N) / r ∧ |a j - p j| ≤ M * Real.sqrt B.ε / r ^ 2 ∧
        |b j - q j| ≤ (M + 6 * K) * Real.sqrt B.ε := by
    let u := EuclideanSpace.single j (1 : ℝ)
    have hu : ‖u‖ = 1 := by simp [u]
    have hν := (fderiv ℝ (fun z ↦ μ s z t) y).le_opNorm u
    have hθ := (fderiv ℝ (fun z ↦ B.Θ s z t) y).le_opNorm u
    rw [hu,mul_one] at hν hθ
    have hri : M * Real.sqrt B.ε / r ^ 2 ≤ M * Real.sqrt B.ε :=
      div_le_self (by positivity) (one_le_pow₀ hr₁)
    simp only [a,b,p,q,gram_exterior_jet_im,gram_exterior_jet_re,add_sub_cancel_left]
    refine ⟨?_,?_,?_⟩
    · exact ((abs_add_le _ _).trans (add_le_add (hAw j y hr₁).2 (hw_mul
        ((abs_add_le _ _).trans (add_le_add ((Complex.abs_im_le_norm _).trans (hν.trans (hμ.trans (hdiv L hL))))
          (by simpa only [Real.norm_eq_abs] using hθ.trans hΘ)))))).trans_eq (by ring)
    · exact hw_mul ((Complex.abs_re_le_norm _).trans (hν.trans hμs))
    · exact (hw_mul ((abs_add_le _ _).trans (add_le_add
        ((Complex.abs_im_le_norm _).trans (hν.trans (hμs.trans hri)))
        (by simpa only [Real.norm_eq_abs] using hθ.trans hΘs)))).trans_eq (by ring)
  have hf : |f - f₀| ≤ D * Real.sqrt B.ε / r ^ 3 := by
    refine (gram_det_sub_bound (fun k ↦ (hcol k).1) (fun k ↦ (hAw k y hr₁).1)
      (fun k ↦ (hcol k).2.1) (fun k ↦ (hcol k).2.2)).trans_eq ?_
    simp only [D,hKmax]
    dsimp only [r]
    have hne : ‖y‖ ≠ 0 := hr₀.ne'
    field_simp [hne]
  have hf₀ : |f₀| ≤ 2 * A / r ^ 4 := by
    have hh := gram_det_bound (g := 1) (G := 1) (by norm_num)
      (fun k ↦ (hAw k y hr₁).1) (fun k ↦ (hAw k y hr₁).2)
    simp only [one_mul,mul_one] at hh
    exact hh.trans_eq (by dsimp only [r]; have hne : ‖y‖ ≠ 0 := hr₀.ne'; field_simp [hne])
  have harea := gram_area_value H s hy'
  obtain ⟨hE,hE'⟩ := gram_modulus_exp_error hw H hd he₁ s hr hy'
  have hE₀ : 0 ≤ E := (Real.exp_pos _).le
  have hχ₀ : 0 ≤ χ := sq_nonneg _
  have hχ₁ : χ ≤ 1 := by
    unfold χ
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (gram_cutoff_abs_le B y)
  have hg : |g| ≤ 6 * K := by
    unfold g
    simp only [abs_mul,abs_of_nonneg hχ₀,abs_of_nonneg hE₀]
    exact (mul_le_mul (mul_le_mul harea.1 hχ₁ hχ₀ (by positivity)) hE hE₀
      (by positivity)).trans_eq (by ring)
  have hg' : |g - speed B.γ t| ≤ (K ^ 2 * B.ε * r) +
      ((9 / 2) * K * Real.sqrt B.ε) + (32 / 7 / B.R) * K * r := by
    have heq'' : g - speed B.γ t =
        B.area t s y * χ * (E - 1) +
        (χ * (B.area t s y - speed B.γ t) + speed B.γ t * (χ - 1)) := by unfold g; ring
    -- The geometric Jacobian has a separate inverse-radius contribution.
    rw [heq'']
    have h₁ : |B.area t s y * χ * (E - 1)| ≤ (3 / 2 * K * 1) * (3 * Real.sqrt B.ε) := by
      simp only [abs_mul,abs_of_nonneg hχ₀]
      exact mul_le_mul (mul_le_mul harea.1 hχ₁ hχ₀ (by positivity)) hE' (abs_nonneg _) (by positivity)
    have h₂ : |χ * (B.area t s y - speed B.γ t)| ≤ 1 * (K ^ 2 * B.ε * r) := by
      simp only [abs_mul,abs_of_nonneg hχ₀]
      exact mul_le_mul hχ₁ harea.2 (abs_nonneg _) zero_le_one
    have h₃ : |speed B.γ t * (χ - 1)| ≤ K * ((32 / 7 / B.R) * r) := by
      simp only [abs_mul,abs_of_nonneg (gram_speed_pos H).le]
      exact mul_le_mul H.speed_mem.2 (gram_cutoff_sq_error H.toIsMovingTube y) (abs_nonneg _) hK
    exact ((abs_add_le _ _).trans (add_le_add h₁ ((abs_add_le _ _).trans (add_le_add h₂ h₃)))).trans_eq (by ring)
  have hmain := gram_density_exterior hw H ht 0 1 s hr hy
  rw [lift_pairing_eq_det] at hmain
  change gramDensity B 0 1 s t y = g * f at hmain
  have hbase : gramVortexDensity w y = f₀ :=
    gram_vortex_det hw (norm_pos_iff.mp hr₀)
  rw [hmain,hbase,show g*f - speed B.γ t*f₀ = g * (f - f₀) + (g - speed B.γ t) * f₀ by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul g (f - f₀),abs_mul (g - speed B.γ t) f₀]
  have hes : B.ε ≤ Real.sqrt B.ε := by
    calc
      B.ε = Real.sqrt B.ε * Real.sqrt B.ε := (Real.mul_self_sqrt he.le).symm
      _ ≤ _ := mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr he₁)
  have hl : (9 / 2 : ℝ) * K * Real.sqrt B.ε ≤ (9 / 2) * K * Real.sqrt B.ε * r :=
    le_mul_of_one_le_right (by positivity) hr₁
  have hgg : |g - speed B.γ t| ≤
      ((K ^ 2 + (9 / 2) * K) * Real.sqrt B.ε + (32 / 7 / B.R) * K) * r := by
    have hh : K ^ 2 * B.ε * r ≤ K ^ 2 * Real.sqrt B.ε * r :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hes (sq_nonneg K)) hr₀.le
    exact hg'.trans ((add_le_add (add_le_add hh hl) (le_refl _)).trans_eq (by ring))
  calc
    _ ≤ (6 * K) * (D * Real.sqrt B.ε / r ^ 3) +
        (((K ^ 2 + (9 / 2) * K) * Real.sqrt B.ε + (32 / 7 / B.R) * K) * r) *
          (2 * A / r ^ 4) :=
      add_le_add (mul_le_mul hg hf (abs_nonneg _) (by positivity))
        (mul_le_mul hgg hf₀ (abs_nonneg _) (by positivity))
    _ = ((6 * K * D + 2 * A * (K ^ 2 + (9 / 2) * K)) * Real.sqrt B.ε +
        (2 * A * K * (32 / 7)) * B.R⁻¹) / r ^ 3 := by field_simp [hr₀.ne']; ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      dsimp [C]
      rw [hKmax]
      nlinarith only [mul_nonneg (show 0 ≤ 2 * A * K * (32 / 7) by positivity) (Real.sqrt_nonneg B.ε),
        mul_nonneg (show 0 ≤ 6 * K * D + 2 * A * (K ^ 2 + (9 / 2) * K) by positivity) (inv_nonneg.mpr hR.le)]

end GPFilament.LiftSize

end
