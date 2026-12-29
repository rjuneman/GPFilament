/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.DiscPhaseAnchor

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Function
open scoped Real ContDiff InnerProductSpace Topology Matrix

namespace GPFilament.DiscPhase

open EuclideanSpace DiscCoercivity

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem pairing_global {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ C : ℝ, ∀ R ≥ 2, ∀ {p q : ℝ → ℝ}, ContinuousOn p (Icc 1 R) → ContinuousOn q (Icc 1 R) →
      (∀ r ∈ Icc 1 R, 0 ≤ p r ∧ 0 ≤ q r) → ∀ {z : ℝ² → ℂ}, ContDiff ℝ 1 z →
      ∫ y in shell 1 R, (p ‖y‖ * |(planarQuotient w z y).re| + q ‖y‖ * |(planarQuotient w z y).im|) ≤
        C * ((∫ r in (1 : ℝ)..R, p r * √(1 + Real.log (R / r)) * r) + √(∫ r in (1 : ℝ)..R, p r ^ 2 * r ^ 3) + √(∫ r in (1 : ℝ)..R, q r ^ 2 * r))
          * √(splitEnergy w R z + shellMass w R z) := by
  obtain ⟨B,hB,hB'⟩ := zeroPhase_outer_bound hw
  obtain ⟨c,hc,hwc,_⟩ := profile_lower hw
  let A := 2*π*B
  let D := √(2*π)*√(2/c^2)
  let F := √(2*π)*√(1/c^4)
  let C := A+D+F
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  refine ⟨C,fun R hR p q hp hq hpq z hz ↦ ?_⟩
  let f := zeroPhase w z
  let v := withoutZeroPhase w z
  let ψ := planarQuotient w z
  let ψ' := planarQuotient w v
  let X := splitEnergy w R z + shellMass w R z
  let S := shell 1 R
  let K := closedBall (0:ℝ²) R \ ball 0 1
  have hR₀ : 0 < R := by linarith
  have hR₁ : 1 ≤ R := by linarith
  have hK : IsCompact K := (isCompact_closedBall _ _).diff (isOpen_ball (x := (0:ℝ²)) (ε := 1))
  have hSK : S ⊆ K := sdiff_subset_sdiff_left ball_subset_closedBall
  have hS : MeasurableSet S := measurable_shell _ _
  have hvol : volume S < (⊤ : ENNReal) := (measure_mono hSK).trans_lt hK.measure_lt_top
  have hKr (y : ℝ²) (hy : y ∈ K) : ‖y‖ ∈ Icc 1 R :=
    ⟨le_of_not_gt (fun h ↦ hy.2 (by simpa [mem_ball,dist_zero_right] using h)),
      by simpa [mem_closedBall,dist_zero_right] using hy.1⟩
  have hKn (y : ℝ²) (hy : y ∈ K) : y ≠ 0 := norm_pos_iff.mp
    (zero_lt_one.trans_le (hKr y hy).1)
  have hcψ : ContinuousOn ψ K := fun y hy ↦
    (quotient_smoothAt hw (hKn y hy) hz.contDiffAt).continuousAt.continuousWithinAt
  have hcψ' : ContinuousOn ψ' K := fun y hy ↦
    (quotient_smoothAt hw (hKn y hy) (without_smoothAt hw hz (hKn y hy))).continuousAt.continuousWithinAt
  have hcf : ContinuousOn (fun y : ℝ² ↦ f ‖y‖) K := fun y hy ↦
    ((zeroPhase_smoothAt hw hz (norm_pos_iff.mpr (hKn y hy))).continuousAt.comp
      continuous_norm.continuousAt).continuousWithinAt
  have hcp : ContinuousOn (fun y : ℝ² ↦ p ‖y‖) K := hp.comp continuous_norm.continuousOn hKr
  have hcq : ContinuousOn (fun y : ℝ² ↦ q ‖y‖) K := hq.comp continuous_norm.continuousOn hKr
  have hRin : ContinuousOn (fun y : ℝ² ↦ ‖y‖⁻¹) K := fun y hy ↦
    continuous_norm.continuousWithinAt.inv₀ (norm_ne_zero_iff.mpr (hKn y hy))
  let I₁ (y : ℝ²) := p ‖y‖ * |f ‖y‖|
  let I₂ (y : ℝ²) := (p ‖y‖*‖y‖) * (|(ψ' y).re| * ‖y‖⁻¹)
  let I₃ (y : ℝ²) := q ‖y‖ * |(ψ y).im|
  have hI₁ : ContinuousOn I₁ K := hcp.mul hcf.abs
  have hI₂ : ContinuousOn I₂ K := (hcp.mul continuous_norm.continuousOn).mul
    ((Complex.continuous_re.comp_continuousOn hcψ').abs.mul hRin)
  have hI₃ : ContinuousOn I₃ K := hcq.mul (Complex.continuous_im.comp_continuousOn hcψ).abs
  have hI : ContinuousOn (fun y : ℝ² ↦ p ‖y‖ * |(ψ y).re| + q ‖y‖ * |(ψ y).im|) K :=
    (hcp.mul (Complex.continuous_re.comp_continuousOn hcψ).abs).add hI₃
  have hEst : (∫ y in S, p ‖y‖ * |(ψ y).re| + q ‖y‖ * |(ψ y).im|) ≤
      (∫ y in S,I₁ y)+(∫ y in S,I₂ y)+(∫ y in S,I₃ y) := by
    have H := setIntegral_mono_on (integrable_shell hI)
      (integrable_shell ((hI₁.add hI₂).add hI₃)) hS
      (show ∀ y ∈ S, p ‖y‖ * |(ψ y).re| + q ‖y‖ * |(ψ y).im| ≤ I₁ y+I₂ y+I₃ y from by
        intro y hy
        have hK' := hSK hy
        have hn := norm_pos_iff.mpr (hKn y hK')
        have he : ψ y = (f ‖y‖ : ℂ) + ψ' y := quotient_without hw z (hKn y hK')
        have h₂ : I₂ y = p ‖y‖ * |(ψ' y).re| := by
          unfold I₂
          field_simp [hn.ne']
        rw [he,Complex.add_re,Complex.ofReal_re,h₂]
        have H := mul_le_mul_of_nonneg_left (abs_add_le (f ‖y‖) (ψ' y).re) (hpq ‖y‖ (hKr y hK')).1
        dsimp only [I₁,I₃]
        rw [← he]
        exact add_le_add (H.trans_eq (mul_add _ _ _)) le_rfl)
    refine H.trans_eq ?_
    change (∫ y in S, (I₁+I₂) y+I₃ y) = _
    calc
      _ = (∫ y in S, (I₁+I₂) y) + ∫ y in S,I₃ y :=
        integral_add ((integrable_shell hI₁).add (integrable_shell hI₂)) (integrable_shell hI₃)
      _ = _ := congrArg (fun x : ℝ ↦ x + ∫ y in S,I₃ y)
        (integral_add (integrable_shell hI₁) (integrable_shell hI₂))
  let P := ∫ r in (1:ℝ)..R, p r * √(1+Real.log (R/r))*r
  let Q := ∫ r in (1:ℝ)..R, p r^2*r^3
  let T := ∫ r in (1:ℝ)..R, q r^2*r
  have hP : 0 ≤ P := intervalIntegral.integral_nonneg hR₁ fun r hr ↦
    mul_nonneg (mul_nonneg (hpq r hr).1 (Real.sqrt_nonneg _)) (zero_le_one.trans hr.1)
  have hQ : 0 ≤ Q := intervalIntegral.integral_nonneg hR₁ fun r hr ↦
    mul_nonneg (sq_nonneg _) (pow_nonneg (zero_le_one.trans hr.1) _)
  have hT : 0 ≤ T := intervalIntegral.integral_nonneg hR₁ fun r hr ↦
    mul_nonneg (sq_nonneg _) (zero_le_one.trans hr.1)
  have hX : 0 ≤ X := add_nonneg (splitEnergy_nonneg w z hR₀.le) (shellMass_nonneg w R z)
  have h₁ : (∫ y in S,I₁ y) ≤ A*P*√X := by
    let G (r : ℝ) := p r * (B*√(1+Real.log (R/r))*√X)
    have hG : ContinuousOn G (Icc 1 R) := by
      have hh : ContinuousOn (fun r : ℝ ↦ Real.log (R/r)) (Icc 1 R) :=
        Real.continuousOn_log.comp (continuousOn_const.div continuousOn_id (fun _ hr ↦ (zero_lt_one.trans_le hr.1).ne'))
          (fun r hr ↦ (div_pos hR₀ (zero_lt_one.trans_le hr.1)).ne')
      exact hp.mul ((continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn
        (continuousOn_const.add hh))).mul continuousOn_const)
    have hGi : IntegrableOn (fun y : ℝ² ↦ G ‖y‖) S :=
      integrable_shell (hG.comp continuous_norm.continuousOn hKr)
    refine (setIntegral_mono_on (integrable_shell hI₁) hGi hS (fun y hy ↦
      mul_le_mul_of_nonneg_left (hB' R hR hz ‖y‖ (hKr y (hSK hy))) (hpq ‖y‖ (hKr y (hSK hy))).1)).trans ?_
    rw [radial_shell_integral zero_le_one hR₁ hG]
    have he (r : ℝ) : G r*r = (B*√X)*(p r*√(1+Real.log (R/r))*r) := by dsimp [G]; ring
    simp_rw [he,intervalIntegral.integral_const_mul]
    dsimp [A,P]
    ring_nf
    rfl
  have hEn : (∫ y in S, planarEnergyDensity w v y) ≤ splitEnergy w R z := by
    have H := setIntegral_mono_set (removed_energy_integrable hw hz hR₀.le)
      (.of_forall fun y ↦ by unfold planarEnergyDensity planarGradSq; positivity)
      (show S ⊆ ball 0 R from sdiff_subset).eventuallySubset
    unfold splitEnergy
    exact H.trans (le_add_of_nonneg_left (intervalIntegral.integral_nonneg hR₀.le
      (fun r hr ↦ mul_nonneg (sq_nonneg _) hr.1)))
  have h₂ : (∫ y in S, I₂ y) ≤ D*√Q*√X := by
    let g (y : ℝ²) := p ‖y‖*‖y‖
    let k (y : ℝ²) := (ψ' y).re*‖y‖⁻¹
    have hg : ContinuousOn g K := hcp.mul continuous_norm.continuousOn
    have hk : ContinuousOn k K := (Complex.continuous_re.comp_continuousOn hcψ').mul hRin
    have he (y : ℝ²) (hy : y ∈ S) : I₂ y = |g y| * |k y| := by
      have h := hKr y (hSK hy)
      simp [I₂,g,k,abs_mul,abs_of_nonneg (hpq ‖y‖ h).1,abs_of_nonneg (norm_nonneg y)]
    have H := integral_cauchy hK hS hSK hvol hg hk
    rw [← setIntegral_congr_fun hS he] at H
    have hgI : (∫ y in S, g y^2) = (2*π)*Q := by
      have hcomp (r : ℝ) : (p r*r)^2*r = p r^2*r^3 := by ring
      have hG : ContinuousOn (fun r ↦ (p r*r)^2) (Icc 1 R) := (hp.mul continuousOn_id).pow 2
      change (∫ y in shell 1 R,(p ‖y‖*‖y‖)^2) = _
      rw [radial_shell_integral zero_le_one hR₁ hG]
      simp_rw [hcomp,Q]
    have hkI : (∫ y in S,k y^2) ≤ (2/c^2)*X := by
      refine (setIntegral_mono_on (integrable_shell (hk.pow 2)) ((removed_energy_integrable hw hz hR₀.le).mono_set
        (show S ⊆ ball 0 R from sdiff_subset) |>.const_mul (2/c^2)) hS ?_).trans ?_
      · intro y hy
        have hr := (hKr y (hSK hy)).1
        have hr₀ := zero_lt_one.trans_le hr
        have hw' := hw.pos hr₀
        have hp' : |(ψ' y).re| ≤ ‖v y‖/w ‖y‖ := by
          refine (Complex.abs_re_le_norm _).trans_eq ?_
          change ‖planarQuotient w v y‖ = _
          rw [planarQuotient,norm_div,norm_mul,Complex.norm_I,one_mul,← vortex_eq,hw.norm_vortex]
        have hW := pow_le_pow_left₀ hc.le (hwc ‖y‖ hr) 2
        have hRr : 1+‖y‖^2 ≤ 2*‖y‖^2 := by nlinarith
        have hpos : 0 < c^2*‖y‖^2 := by positivity
        have hy' : k y^2 ≤ (2/c^2)*(‖v y‖^2/(1+‖y‖^2)) := by
          unfold k
          rw [mul_pow,← sq_abs ((ψ' y).re)]
          calc
            _ ≤ (‖v y‖/w ‖y‖)^2*(‖y‖⁻¹)^2 :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hp' 2) (sq_nonneg _)
            _ = ‖v y‖^2/(w ‖y‖^2*‖y‖^2) := by ring
            _ ≤ ‖v y‖^2/(c^2*‖y‖^2) := div_le_div_of_nonneg_left (sq_nonneg _) hpos
              (mul_le_mul_of_nonneg_right hW (sq_nonneg _))
            _ = (2/c^2)*(‖v y‖^2/(2*‖y‖^2)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hRr) (by positivity)
        refine hy'.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        unfold planarEnergyDensity planarGradSq
        exact (le_add_of_nonneg_left (by positivity : 0 ≤ ∑ j : Fin 2, ‖fderiv ℝ v y (single j 1)‖^2)).trans
          (le_add_of_nonneg_right (sq_nonneg _))
      · rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hEn.trans (le_add_of_nonneg_right (shellMass_nonneg w R z))) (by positivity)
    rw [hgI] at H
    refine H.trans ?_
    rw [Real.sqrt_mul Real.two_pi_pos.le]
    have h := Real.sqrt_le_sqrt hkI
    rw [Real.sqrt_mul (by positivity : 0 ≤ (2:ℝ)/c^2)] at h
    exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ √(2*π)*√Q)).trans_eq (by dsimp [D]; ring)
  have h₃ : (∫ y in S,I₃ y) ≤ F*√T*√X := by
    have Hc : ContinuousOn (fun y ↦ (ψ y).im) K := Complex.continuous_im.comp_continuousOn hcψ
    have H := integral_cauchy hK hS hSK hvol hcq Hc
    have he (y : ℝ²) (hy : y ∈ S) : I₃ y = |q ‖y‖| * |(ψ y).im| := by
      rw [abs_of_nonneg (hpq ‖y‖ (hKr y (hSK hy))).2]
    have hqI : (∫ y in S, q ‖y‖ ^ 2) = (2*π)*T :=
      radial_shell_integral zero_le_one hR₁ (hq.pow 2)
    rw [← setIntegral_congr_fun hS he,hqI] at H
    have hM : (∫ y in S, (ψ y).im^2) ≤ (1/c^4)*X := by
      refine (setIntegral_mono_on (integrable_shell ((Complex.continuous_im.comp_continuousOn hcψ).pow 2))
        (((removed_energy_integrable hw hz hR₀.le).mono_set (show S ⊆ ball 0 R from sdiff_subset)).const_mul (1/c^4))
        hS ?_).trans ?_
      · intro y hy
        have hr := (hKr y (hSK hy)).1
        have ha := amplitude_quotient hw z (hKn y (hSK hy))
        have hW : c^4 ≤ w ‖y‖^4 := pow_le_pow_left₀ hc.le (hwc ‖y‖ hr) 4
        have H' : (ψ y).im^2 ≤ (1/c^4)*⟪vortex w y,v y⟫_ℝ^2 := by
          rw [show ⟪vortex w y,v y⟫_ℝ = -w ‖y‖^2 * (ψ y).im from ha]
          rw [show (1/c^4)*(-w ‖y‖^2*(ψ y).im)^2 =
              (w ‖y‖^4 * (ψ y).im^2)/c^4 by ring]
          exact (le_div_iff₀ (by positivity)).mpr (by
            simpa only [mul_comm ((ψ y).im^2)] using
              mul_le_mul_of_nonneg_right hW (sq_nonneg (ψ y).im))
        refine H'.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        unfold planarEnergyDensity planarGradSq
        exact le_add_of_nonneg_left (by positivity)
      · rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hEn.trans (le_add_of_nonneg_right (shellMass_nonneg w R z))) (by positivity)
    refine H.trans ?_
    change √((2*π)*T)*√(∫ y in S,(ψ y).im^2) ≤ _
    rw [Real.sqrt_mul Real.two_pi_pos.le]
    have h := Real.sqrt_le_sqrt hM
    rw [Real.sqrt_mul (by positivity : 0 ≤ (1:ℝ)/c^4)] at h
    exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ √(2*π)*√T)).trans_eq (by dsimp [F]; ring)
  refine hEst.trans ((add_le_add (add_le_add h₁ h₂) h₃).trans ?_)
  change _ ≤ C*(P+√Q+√T)*√X
  have hAC : A ≤ C := by dsimp [C]; linarith
  have hDC : D ≤ C := by dsimp [C]; linarith
  have hFC : F ≤ C := by dsimp [C]; linarith
  calc
    _ ≤ C*P*√X+C*√Q*√X+C*√T*√X := by gcongr
    _ = _ := by ring

end GPFilament.DiscPhase
