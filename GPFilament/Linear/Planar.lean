/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.PlanarCore
public import GPFilament.Linear.PlanarCutoff
public import GPFilament.Linear.PlanarAmplitude

/-! # Uniform coercivity of the planar form on discs -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace GPFilament

open PlanarCoercivity

private theorem cut_bounds {R D : ℝ} {α β : ℝ → ℝ} {η : ℝ → ℝ} {k : ℕ}
    (hη : ∀ r, |η r| ≤ 1) (h₁ : ∀ r ∈ Ioc 0 R, |α r - β r| ≤ D * r)
    (h₂ : k ≠ 1 → ∀ r ∈ Ioc 0 R, |α r| ≤ D * r) :
    (∀ r ∈ Ioc 0 R, |η r * α r - η r * β r| ≤ D * r) ∧
      (k ≠ 1 → ∀ r ∈ Ioc 0 R, |η r * α r| ≤ D * r) := by
  constructor
  · intro r hr
    rw [← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hη r)).trans (h₁ r hr)
  · intro hk r hr
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hη r)).trans (h₂ hk r hr)

private theorem exterior_zero {w : ℝ → ℝ} (hw : IsVortexProfile w) {P R : ℝ}
    (hP : 0 < P) (hPR : P ≤ R) (hw₈ : ∀ r ≥ P, 8 ≤ w r ^ 2 * r ^ 2) {k : ℕ} (hk : 1 ≤ k)
    {α β : ℝ → ℝ} (hα : ContDiff ℝ 1 α) (hβ : ContDiff ℝ 1 β)
    (hzero : ∀ r ≤ P, α r = 0 ∧ β r = 0) (hD : IntervalIntegrable (blockDensity w k α β) volume 0 R)
    (hE : IntervalIntegrable (blockEnergy w k α β) volume 0 R) :
    (∫ r in (0 : ℝ)..R, blockEnergy w k α β r) ≤ 14 * discBlock w k α β R := by
  have hsub : uIcc 0 P ⊆ uIcc 0 R := by
    rw [uIcc_of_le hP.le,uIcc_of_le (hP.le.trans hPR)]
    exact Icc_subset_Icc_right hPR
  have hsub' : uIcc P R ⊆ uIcc 0 R := by
    rw [uIcc_of_le hPR,uIcc_of_le (hP.le.trans hPR)]
    exact Icc_subset_Icc_left hP.le
  have hflux : flux w α β P = 0 := by simp [flux,mass,(hzero P le_rfl).1,(hzero P le_rfl).2]
  have hd0 (r : ℝ) (hr : r < P) : deriv α r = 0 ∧ deriv β r = 0 := by
    have ha : α =ᶠ[𝓝 r] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds hr] with s hs using (hzero s hs.le).1
    have hb : β =ᶠ[𝓝 r] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds hr] with s hs using (hzero s hs.le).2
    simp [ha.deriv_eq,hb.deriv_eq]
  have hD₀ : (∫ r in (0 : ℝ)..P, blockDensity w k α β r) = 0 := by
    calc
      _ = ∫ _ in (0 : ℝ)..P, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le hP.le
        intro r hr
        simp [blockDensity,(hzero r hr.2.le).1,(hzero r hr.2.le).2,(hd0 r hr.2).1,(hd0 r hr.2).2]
      _ = 0 := intervalIntegral.integral_zero
  have hE₀ : (∫ r in (0 : ℝ)..P, blockEnergy w k α β r) = 0 := by
    calc
      _ = ∫ _ in (0 : ℝ)..P, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le hP.le
        intro r hr
        simp [blockEnergy,(hzero r hr.2.le).1,(hzero r hr.2.le).2,(hd0 r hr.2).1,(hd0 r hr.2).2]
      _ = 0 := intervalIntegral.integral_zero
  have h := exterior_bound hw hP hPR hw₈ hk hα hβ (hE.mono_set hsub')
  unfold discBlock
  rw [← intervalIntegral.integral_add_adjacent_intervals (hE.mono_set hsub) (hE.mono_set hsub'),
    ← intervalIntegral.integral_add_adjacent_intervals (hD.mono_set hsub) (hD.mono_set hsub'),hD₀,hE₀,zero_add,zero_add]
  rw [hflux,add_zero] at h
  simpa only [flux,mass] using h

set_option maxHeartbeats 1300000 in
/-- L1: the form on large discs controls the energy, with constants that depend neither on the radius nor on the mode. On mode one the translation field is
measured by `χ`. -/
theorem planar_coercivity {w χ : ℝ → ℝ} (hw : IsVortexProfile w) (hχ : Continuous χ) (hχ₀ : ∀ r, 0 ≤ χ r) (hχ₁ : 0 < χ 0) {ϱ : ℝ} (hχ₂ : ∀ r, ϱ ≤ r → χ r = 0) :
    ∃ κ > 0, ∃ C R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀, ∀ k : ℕ, 1 ≤ k → ∀ {α β : ℝ → ℝ}, ContDiff ℝ 1 α → ContDiff ℝ 1 β →
      (∃ D, ∀ r ∈ Ioc 0 R, |α r - β r| ≤ D * r) → (k ≠ 1 → ∃ D, ∀ r ∈ Ioc 0 R, |α r| ≤ D * r) →
      IntervalIntegrable (blockEnergy w k α β) volume 0 R ∧
        κ * ∫ r in (0 : ℝ)..R, blockEnergy w k α β r ≤ discBlock w k α β R + if k = 1 then C * blockMoment w χ α β R ^ 2 else 0 := by
  obtain ⟨P₀,hP₀,hw₈⟩ := exists_exteriorRadius hw
  let P := max P₀ ϱ
  have hP₁ : 1 ≤ P := hP₀.trans (le_max_left _ _)
  have hP : 0 < P := zero_lt_one.trans_le hP₁
  have hPw (r : ℝ) (hr : P ≤ r) := hw₈ r ((le_max_left P₀ ϱ).trans hr)
  have hPχ (r : ℝ) (hr : P ≤ r) := hχ₂ r ((le_max_right P₀ ϱ).trans hr)
  obtain ⟨C₁,hC₁,hDir₁⟩ := one_dirichlet hw hχ hχ₀ hχ₁ hP hPw hPχ
  obtain ⟨C₂,hC₂,hDir₂⟩ := higher_dirichlet hw
  let B := max 14 (max C₁ (C₂ + 2))
  have hB : 0 < B := (by norm_num : (0 : ℝ) < 14).trans_le (le_max_left _ _)
  obtain ⟨K,hK,hKB⟩ := exists_angle_bound
  let ρ := max P (Real.exp (1 + 4 * B * K ^ 2))
  have hPρ : P ≤ ρ := le_max_left _ _
  have hexp : 1 < Real.exp (1 + 4 * B * K ^ 2) := Real.one_lt_exp_iff.2 (by positivity)
  have hρ : 1 < ρ := hexp.trans_le (le_max_right _ _)
  have hlog : 1 + 4 * B * K ^ 2 ≤ Real.log ρ := (Real.le_log_iff_exp_le (zero_lt_one.trans hρ)).2 (le_max_right _ _)
  have hlog₀ : 0 < Real.log ρ := Real.log_pos hρ
  have hlog₁ : 1 ≤ Real.log ρ := by nlinarith [mul_nonneg hB.le (sq_nonneg K)]
  have hlog₂ : Real.log ρ ≤ Real.log ρ ^ 2 := by rw [pow_two]; exact le_mul_of_one_le_right hlog₀.le hlog₁
  let ε := 2 * K ^ 2 / (Real.log ρ) ^ 2
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hBε : B * ε ≤ 1 / 2 := by
    unfold ε
    rw [← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos hlog₀)]
    nlinarith
  refine ⟨1 / (2 * B),by positivity,1,ρ ^ 2,by positivity,?_⟩
  intro R hR k hk α β hα hβ h₁ h₂
  have hρR : ρ ≤ R := (show ρ ≤ ρ ^ 2 by rw [pow_two]; exact le_mul_of_one_le_right (zero_lt_one.trans hρ).le hρ.le).trans hR
  have hR₀ : 0 < R := (zero_lt_one.trans hρ).trans_le hρR
  obtain ⟨D,h₁,h₂⟩ := origin_bound h₁ h₂
  obtain ⟨hD,_,_⟩ := planar_kernel hw hk hR₀ hα hβ h₁ h₂
  have hE := energy_integrable hw hR₀.le hD hα.continuous hβ.continuous
  let α₁ := innerCut ρ α
  let β₁ := innerCut ρ β
  let α₂ := outerCut ρ α
  let β₂ := outerCut ρ β
  have hα₁ : ContDiff ℝ 1 α₁ := innerCut_smooth hρ hα
  have hβ₁ : ContDiff ℝ 1 β₁ := innerCut_smooth hρ hβ
  have hα₂ : ContDiff ℝ 1 α₂ := outerCut_smooth hρ hα
  have hβ₂ : ContDiff ℝ 1 β₂ := outerCut_smooth hρ hβ
  obtain ⟨h₁₁,h₁₂⟩ := cut_bounds (fun r ↦ Real.abs_cos_le_one (angle ρ r)) h₁ h₂
  obtain ⟨h₂₁,h₂₂⟩ := cut_bounds (fun r ↦ Real.abs_sin_le_one (angle ρ r)) h₁ h₂
  obtain ⟨hD₁,_,_⟩ := planar_kernel hw hk hR₀ hα₁ hβ₁ h₁₁ h₁₂
  obtain ⟨hD₂,_,_⟩ := planar_kernel hw hk hR₀ hα₂ hβ₂ h₂₁ h₂₂
  have hE₁ := energy_integrable hw hR₀.le hD₁ hα₁.continuous hβ₁.continuous
  have hE₂ := energy_integrable hw hR₀.le hD₂ hα₂.continuous hβ₂.continuous
  have herrC : Continuous (cutError ρ α β) := by
    have hφ := (angle_smooth hρ).continuous_deriv_one
    have ha := hα.continuous
    have hb := hβ.continuous
    unfold cutError mass
    fun_prop
  have herr : IntervalIntegrable (cutError ρ α β) volume 0 R := herrC.intervalIntegrable _ _
  have herr₀ : 0 ≤ ∫ r in (0 : ℝ)..R, cutError ρ α β r := by
    apply intervalIntegral.integral_nonneg hR₀.le
    intro r hr
    have hr₀ := hr.1
    unfold cutError mass
    positivity
  have hErr : (∫ r in (0 : ℝ)..R, cutError ρ α β r) ≤ ε * (∫ r in (0 : ℝ)..R, blockEnergy w k α β r) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hR₀.le herr (hE.const_mul ε) fun r hr ↦
      cut_error_bound hρ hK (hKB ρ hρ) w k α β hr.1
  have heqD : (∫ r in (0 : ℝ)..R, blockDensity w k α₁ β₁ r) + (∫ r in (0 : ℝ)..R, blockDensity w k α₂ β₂ r) =
      (∫ r in (0 : ℝ)..R, blockDensity w k α β r) + (∫ r in (0 : ℝ)..R, cutError ρ α β r) := by
    rw [← intervalIntegral.integral_add hD₁ hD₂,← intervalIntegral.integral_add hD herr]
    exact intervalIntegral.integral_congr fun r _ ↦ (cut_identities hρ w k hα hβ r).1
  have heqE : (∫ r in (0 : ℝ)..R, blockEnergy w k α₁ β₁ r) + (∫ r in (0 : ℝ)..R, blockEnergy w k α₂ β₂ r) =
      (∫ r in (0 : ℝ)..R, blockEnergy w k α β r) + (∫ r in (0 : ℝ)..R, cutError ρ α β r) := by
    rw [← intervalIntegral.integral_add hE₁ hE₂,← intervalIntegral.integral_add hE herr]
    exact intervalIntegral.integral_congr fun r _ ↦ (cut_identities hρ w k hα hβ r).2
  have hboundary := congrArg (fun v ↦ R * logDeriv w R * v) (cut_mass ρ α β R)
  change R * logDeriv w R * (mass α₁ β₁ R + mass α₂ β₂ R) = R * logDeriv w R * mass α β R at hboundary
  unfold mass at hboundary
  have hpSum : discBlock w k α₁ β₁ R + discBlock w k α₂ β₂ R =
      discBlock w k α β R + (∫ r in (0 : ℝ)..R, cutError ρ α β r) := by
    unfold discBlock
    linarith
  have hzero (r : ℝ) (hr : r ≤ ρ) : α₂ r = 0 ∧ β₂ r = 0 := by
    simp [α₂,β₂,outerCut,angle_zero hρ hr]
  have hOut := exterior_zero hw (zero_lt_one.trans hρ) hρR (fun r hr ↦ hPw r (hPρ.trans hr))
    hk hα₂ hβ₂ hzero hD₂ hE₂
  have hE₂₀ := intervalIntegral.integral_nonneg (μ := volume) hR₀.le (fun r hr ↦ blockEnergy_nonneg w k α₂ β₂ hr.1)
  have hOut₀ : 0 ≤ discBlock w k α₂ β₂ R := nonneg_of_mul_nonneg_right (hE₂₀.trans hOut) (by norm_num : (0 : ℝ) < 14)
  have hOut' := hOut.trans (mul_le_mul_of_nonneg_right (le_max_left _ _ : (14 : ℝ) ≤ B) hOut₀)
  have haR : α₁ R = 0 := by simp [α₁,innerCut,angle_end hρ hR]
  have hbR : β₁ R = 0 := by simp [β₁,innerCut,angle_end hρ hR]
  let penalty := if k = 1 then blockMoment w χ α β R ^ 2 else 0
  have hE₁₀ := intervalIntegral.integral_nonneg (μ := volume) hR₀.le (fun r hr ↦ blockEnergy_nonneg w k α₁ β₁ hr.1)
  have hIn : (∫ r in (0 : ℝ)..R, blockEnergy w k α₁ β₁ r) ≤ B * (discBlock w k α₁ β₁ R + penalty) := by
    by_cases h : k = 1
    · have hM : blockMoment w χ α₁ β₁ R = blockMoment w χ α β R := by
        unfold blockMoment
        apply intervalIntegral.integral_congr
        intro r _
        by_cases hr : r ≤ ρ
        · simp [α₁,β₁,innerCut,angle_zero hρ hr]
        · simp [hPχ r (hPρ.trans (le_of_not_ge hr))]
      subst k
      have hd := hDir₁ (hPρ.trans hρR) hα₁ hβ₁ haR hbR h₁₁
      rw [hM] at hd
      have hB₁ : C₁ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
      have hn := nonneg_of_mul_nonneg_right (hE₁₀.trans hd) hC₁
      simpa only [penalty,ite_eq_left rfl] using hd.trans (mul_le_mul_of_nonneg_right hB₁ hn)
    · have hd := hDir₂ hR₀ (show 2 ≤ k by omega) hα₁ hβ₁ haR hbR h₁₁ (h₁₂ h)
      have hB₂ : C₂ + 2 ≤ B := (le_max_right _ _).trans (le_max_right _ _)
      have hn := nonneg_of_mul_nonneg_right (hE₁₀.trans hd) (by linarith : 0 < C₂ + 2)
      simpa only [penalty,ite_eq_right h,add_zero] using hd.trans (mul_le_mul_of_nonneg_right hB₂ hn)
  have hE₀ := intervalIntegral.integral_nonneg (μ := volume) hR₀.le (fun r hr ↦ blockEnergy_nonneg w k α β hr.1)
  have hh : (∫ r in (0 : ℝ)..R, blockEnergy w k α β r) ≤
      B * (discBlock w k α β R + (∫ r in (0 : ℝ)..R, cutError ρ α β r) + penalty) := by
    calc
      _ ≤ (∫ r in (0 : ℝ)..R, blockEnergy w k α β r) + (∫ r in (0 : ℝ)..R, cutError ρ α β r) := by linarith
      _ = _ := heqE.symm
      _ ≤ B * (discBlock w k α₁ β₁ R + penalty) + B * discBlock w k α₂ β₂ R := add_le_add hIn hOut'
      _ = _ := by rw [← hpSum]; ring
  have hLift := mul_le_mul_of_nonneg_left hErr hB.le
  have hsmall := mul_le_mul_of_nonneg_right hBε hE₀
  refine ⟨hE,?_⟩
  simp only [one_mul]
  change 1 / (2 * B) * (∫ r in (0 : ℝ)..R, blockEnergy w k α β r) ≤ discBlock w k α β R + penalty
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity : 0 < 2 * B)]
  nlinarith

end GPFilament
