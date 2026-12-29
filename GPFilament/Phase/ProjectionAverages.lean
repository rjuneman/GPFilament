/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Basic.Profile
public import GPFilament.Basic.Flow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Interval ContDiff

namespace GPFilament

/-- Average the radial tensor against the first Cartesian coordinate. -/
theorem projection_cos_average (a b : ℝ) :
    (∫ θ in -Real.pi..Real.pi, (a*Real.cos θ + b*Real.sin θ)*Real.cos θ) =
      Real.pi*a := by
  have hc : Continuous (fun θ : ℝ ↦ a * Real.cos θ ^ 2) := by fun_prop
  have hs : Continuous (fun θ : ℝ ↦ b * (Real.sin θ * Real.cos θ)) := by fun_prop
  simp_rw [show ∀ θ : ℝ, (a*Real.cos θ + b*Real.sin θ)*Real.cos θ =
    a * Real.cos θ ^ 2 + b * (Real.sin θ * Real.cos θ) from fun θ ↦ by ring]
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hs.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_cos_sq,integral_sin_mul_cos₁]
  simp
  ring

/-- Average the radial tensor against the second Cartesian coordinate. -/
theorem projection_sin_average (a b : ℝ) :
    (∫ θ in -Real.pi..Real.pi, (a*Real.cos θ + b*Real.sin θ)*Real.sin θ) =
      Real.pi*b := by
  have hc : Continuous (fun θ : ℝ ↦ a * (Real.sin θ * Real.cos θ)) := by fun_prop
  have hs : Continuous (fun θ : ℝ ↦ b * Real.sin θ ^ 2) := by fun_prop
  simp_rw [show ∀ θ : ℝ, (a*Real.cos θ + b*Real.sin θ)*Real.sin θ =
    a * (Real.sin θ * Real.cos θ) + b * Real.sin θ ^ 2 from fun θ ↦ by ring]
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hs.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_sin_mul_cos₁,integral_sin_sq]
  simp
  ring

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

private theorem projection_smooth_profile {w : ℝ → ℝ} (hw : IsVortexProfile w) : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ EqOn w g (Ioi 0) := by
  refine ⟨fun r ↦ (vortex w (r • EuclideanSpace.single 0 1)).re,
    Complex.reCLM.contDiff.comp (hw.contDiff_vortex.comp (contDiff_id.smul contDiff_const)), fun r hr ↦ ?_⟩
  have hr' : (0 : ℝ) < r := hr
  have h0 : r • (EuclideanSpace.single 0 1 : ℝ²) ≠ 0 := smul_ne_zero hr'.ne' (by simp)
  have hn : ‖r • (EuclideanSpace.single 0 1 : ℝ²)‖ = r := by simp [norm_smul, abs_of_pos hr']
  simp only [vortex, h0, ite_false, hn]
  have hc : (r : ℂ) ≠ 0 := by exact_mod_cast hr'.ne'
  have : (w r : ℂ) * (((r • (EuclideanSpace.single 0 1 : ℝ²)) 0 : ℝ) + ((r • (EuclideanSpace.single 0 1 : ℝ²)) 1 : ℝ) * Complex.I) / (r : ℂ) = w r := by
    simp [hc]
  rw [this, Complex.ofReal_re]

theorem projection_radial_mass_integrable {w : ℝ → ℝ} (hw : IsVortexProfile w)
    {R : ℝ} (hR : 0 ≤ R) : IntervalIntegrable (fun r ↦ w r * deriv w r) volume 0 R := by
  obtain ⟨g,hg,hwg⟩ := projection_smooth_profile hw
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
  have hg' : IntervalIntegrable (fun r ↦ g r * deriv g r) volume 0 R := ((hg.continuous).mul (hg.continuous_deriv (by simp))).intervalIntegrable 0 R
  apply ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp hg').congr_fun _ measurableSet_Ioc
  intro x hx
  change g x * deriv g x = w x * deriv w x
  rw [hwg hx.1,(hwg.eventuallyEq_of_mem (Ioi_mem_nhds hx.1)).deriv_eq]
/-- The profile factor of the translation projection integrates to half the
squared boundary value. -/
theorem projection_radial_mass {w : ℝ → ℝ} (hw : IsVortexProfile w) {R : ℝ} (hR : 0 ≤ R) :
    (∫ r in (0:ℝ)..R, w r * deriv w r) = w R ^ 2 / 2 := by
  have hi := projection_radial_mass_integrable hw hR
  have hc : ContinuousOn (fun r ↦ w r ^ 2 / 2) (Icc 0 R) :=
    ((hw.continuousOn.mono (fun x (hx : x ∈ Icc (0:ℝ) R) ↦ hx.1)).pow 2).div_const _
  have hd (r : ℝ) (hr : r ∈ Ioo (0:ℝ) R) :
      HasDerivAt (fun x ↦ w x ^ 2 / 2) (w r * deriv w r) r := by
    have H := ((hw.contDiffOn.contDiffAt (Ioi_mem_nhds hr.1)).differentiableAt
      (by norm_num)).hasDerivAt.pow 2
    convert H.div_const 2 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR hc hd hi,hw.apply_zero]
  norm_num

theorem projection_core_integrable {w : ℝ → ℝ} (hw : IsVortexProfile w)
    {R : ℝ} (hR : 0 < R) :
    IntervalIntegrable (fun r ↦ deriv w r ^ 2 * r) volume 0 R ∧
    IntervalIntegrable (fun r ↦ w r * deriv w r * Real.log r) volume 0 R := by
  obtain ⟨g,hg,hgw⟩ := projection_smooth_profile hw
  have hd (r : ℝ) (hr : 0 < r) := (hgw.eventuallyEq_of_mem (Ioi_mem_nhds hr)).deriv_eq
  have hkin : IntervalIntegrable (fun r ↦ deriv w r ^ 2 * r) volume 0 R := by
    have H : IntervalIntegrable (fun r ↦ deriv g r ^ 2 * r) volume 0 R :=
      (((hg.continuous_deriv (by simp)).pow 2).mul continuous_id).intervalIntegrable _ _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le] at H ⊢
    apply H.congr_fun _ measurableSet_Ioc
    intro x hx
    change deriv g x ^ 2 * x = deriv w x ^ 2 * x
    rw [hd x hx.1]
  have hlog : IntervalIntegrable (fun r ↦ w r * deriv w r * Real.log r) volume 0 R := by
    have H : IntervalIntegrable (fun r ↦ (g r * deriv g r) * Real.log r) volume 0 R :=
      intervalIntegral.intervalIntegrable_log'.continuousOn_mul
        (((hg.continuous.mul (hg.continuous_deriv (by simp))).continuousOn))
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le] at H ⊢
    apply H.congr_fun _ measurableSet_Ioc
    intro x hx
    change g x * deriv g x * Real.log x = w x * deriv w x * Real.log x
    rw [hgw hx.1,hd x hx.1]
  exact ⟨hkin,hlog⟩

/-- The nonconstant radial terms combine into the finite-radius core constant. -/
theorem projection_core_combination {w : ℝ → ℝ} (hw : IsVortexProfile w) {R : ℝ}
    (hR : 0 < R) :
    (∫ r in (0:ℝ)..R, deriv w r ^ 2 * r) -
      2 * (∫ r in (0:ℝ)..R, w r * deriv w r * Real.log r) -
      (∫ r in (0:ℝ)..R, w r * deriv w r) = w R ^ 2 * coreConstant w R := by
  obtain ⟨hkin,hlog⟩ := projection_core_integrable hw hR
  have he : (∫ r in (0:ℝ)..R, coreIntegrand w r) =
      (∫ r in (0:ℝ)..R, deriv w r ^ 2 * r) -
        2 * (∫ r in (0:ℝ)..R, w r * deriv w r * Real.log r) := by
    unfold coreIntegrand
    simp_rw [show ∀ r : ℝ, 2 * w r * deriv w r * Real.log r =
      2 * (w r * deriv w r * Real.log r) from fun r ↦ by ring]
    rw [intervalIntegral.integral_sub hkin (hlog.const_mul _),intervalIntegral.integral_const_mul]
  rw [← he,projection_radial_mass hw hR.le,coreConstant]
  field_simp [(hw.pos hR).ne']

/-- The radial weight in the drift projection decays cubically. -/
theorem projection_radial_decay {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ B ≥ 0, ∀ r > 0, |w r * deriv w r| ≤ B / (1+r)^3 := by
  obtain ⟨R,C,hR,htail⟩ := hw.exists_infinity_bounds
  obtain ⟨g,hg,hgw⟩ := projection_smooth_profile hw
  let A := max 1 R
  have hA : 1 ≤ A := le_max_left _ _
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:ℝ) A)
    (hg.continuous_deriv (by simp)).continuousOn
  let B := |D| *(1+A)^3 + 8*(1+|C|)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B,hB,fun r hr ↦ ?_⟩
  have hw₁ : |w r| ≤ 1 := (abs_of_pos (hw.pos hr)).trans_le (hw.lt_one hr).le
  have hd : |w r * deriv w r| ≤ |deriv w r| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hw₁
  apply hd.trans
  by_cases hra : r ≤ A
  · have H := hD r ⟨hr.le,hra⟩
    rw [← (hgw.eventuallyEq_of_mem (Ioi_mem_nhds hr)).deriv_eq,Real.norm_eq_abs] at H
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ |D| *(1+A)^3 := mul_le_mul (H.trans (le_abs_self _))
        (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (abs_nonneg _)
      _ ≤ B := le_add_of_nonneg_right (by positivity)
  · have hr₁ : 1 ≤ r := hA.trans (le_of_not_ge hra)
    have h := (htail r ((le_max_right 1 R).trans (le_of_not_ge hra))).2.1
    have H : |deriv w r| ≤ (1+|C|)/r^3 := by
      calc
        _ ≤ |deriv w r - 1/r^3| + |1/r^3| := by
          have H := abs_add_le (deriv w r - 1/r^3) (1/r^3)
          rw [show deriv w r - 1/r^3 + 1/r^3 = deriv w r by ring] at H
          exact H
        _ ≤ |C| /r^5 + 1/r^3 := by
          rw [abs_of_nonneg (by positivity : 0 ≤ 1/r^3)]
          exact add_le_add (h.trans (div_le_div_of_nonneg_right (le_abs_self _) (by positivity))) le_rfl
        _ ≤ |C| /r^3 + 1/r^3 := by
          exact add_le_add (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
            (pow_le_pow_right₀ hr₁ (by decide : (3:ℕ) ≤ 5))) le_rfl
        _ = _ := by ring
    apply H.trans
    have hm : (1+r)^3 ≤ 8*r^3 := by
      calc
        _ ≤ (2*r)^3 := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = _ := by ring
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ ((1+|C|)/r^3)*(8*r^3) := mul_le_mul_of_nonneg_left hm (by positivity)
      _ = 8*(1+|C|) := by field_simp
      _ ≤ B := le_add_of_nonneg_left (by dsimp [A]; positivity)

/-- The tube remainder factor can be bounded by a product of an
epsilon-dependent scalar and a fixed radial weight. -/
theorem projection_scaled_log_bound {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (hε₁ : ε ≤ Real.exp (-1)) :
    ε * r * (1 + |Real.log (ε*r)|) ≤
      2 * ε * |Real.log ε| * (r * (1 + |Real.log r|)) := by
  have H := Real.strictMonoOn_log.monotoneOn (show ε ∈ Ioi 0 from hε)
    (Real.exp_pos _ : Real.exp (-1) ∈ Ioi (0:ℝ)) hε₁
  rw [Real.log_exp] at H
  have hlog : 1 ≤ |Real.log ε| := by
    rw [abs_of_nonpos (by linarith : Real.log ε ≤ 0)]
    linarith
  rw [Real.log_mul hε.ne' hr.ne']
  have he := abs_add_le (Real.log ε) (Real.log r)
  calc
    _ ≤ ε*r*(1+|Real.log ε|+|Real.log r|) :=
      mul_le_mul_of_nonneg_left (by linarith only [he]) (by positivity)
    _ ≤ ε*r*(2*|Real.log ε| *(1+|Real.log r|)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith only [hlog,abs_nonneg (Real.log r),
        mul_nonneg (sub_nonneg.mpr hlog) (abs_nonneg (Real.log r))]
    _ = _ := by ring

/-- The fixed radial majorant for the rescaled tube remainder is integrable. -/
theorem projection_integrable_majorant :
    IntegrableOn (fun r : ℝ ↦ r / (1+r)^3 * (1+|Real.log r|)) (Ioi 0) := by
  let f (r : ℝ) := r / (1+r)^3 * (1+|Real.log r|)
  have hcont : ContinuousOn f (Ioi 0) := by
    have hc : ContinuousOn Real.log (Ioi (0:ℝ)) :=
      Real.continuousOn_log.mono (fun _ hx ↦ ne_of_gt hx)
    exact (continuousOn_id.div ((continuousOn_const.add continuousOn_id).pow 3)
      (fun r (hr : 0 < r) ↦ by change (1+r)^3 ≠ 0; positivity)).mul (continuousOn_const.add hc.abs)
  have hsmall : IntegrableOn f (Ioc 0 1) := by
    have hlog : IntegrableOn (fun r ↦ |Real.log r|) (Ioc (0:ℝ) 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        intervalIntegral.intervalIntegrable_log').abs
    refine ((integrableOn_const (C := (1:ℝ)) (by simp : volume (Ioc (0:ℝ) 1) ≠ ⊤)).add hlog).mono'
      ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have h₀ : 0 < r := hr.1
    have hr₁ : r ≤ 1 := hr.2
    have hd : r / (1+r)^3 ≤ 1 := (div_le_one (by positivity)).mpr
      (hr₁.trans (one_le_pow₀ (by linarith)))
    rw [Real.norm_eq_abs,abs_of_nonneg (by dsimp [f]; positivity)]
    exact mul_le_of_le_one_left (by positivity) hd
  have hlarge : IntegrableOn f (Ioi 1) := by
    have hpow : IntegrableOn (fun r : ℝ ↦ r ^ (-(3/2) : ℝ)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
    refine (hpow.const_mul 2).mono'
      ((hcont.mono (Ioi_subset_Ioi (by norm_num))).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr₁ : 1 < r := hr
    have hr₀ : 0 < r := by linarith
    have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hr₀ (1/2))
    rw [Real.log_rpow hr₀] at hlog
    have hlog' : 1 + |Real.log r| ≤ 2 * r^(1/2 : ℝ) := by
      rw [abs_of_nonneg (Real.log_nonneg hr₁.le)]
      linarith
    have hquot : r / (1+r)^3 ≤ r / r^3 :=
      div_le_div_of_nonneg_left hr₀.le (by positivity) (pow_le_pow_left₀ hr₀.le (by linarith) _)
    rw [Real.norm_eq_abs,abs_of_nonneg (by dsimp [f]; positivity)]
    calc
      _ ≤ (r/r^3) * (2*r^(1/2:ℝ)) :=
        mul_le_mul hquot hlog' (by positivity) (by positivity)
      _ = 2*r^(-(3/2):ℝ) := by
        have hquot' : r/r^3 = r^(-2:ℝ) := by
          rw [Real.rpow_neg hr₀.le,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast]
          field_simp
        rw [hquot',mul_comm 2,← mul_assoc,← Real.rpow_add hr₀, mul_comm]
        norm_num
  have he : Ioc (0:ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
    ext x
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (h|h)
      · exact h.1
      · linarith
    · intro h
      exact (le_or_gt x 1).elim (fun hx ↦ Or.inl ⟨h,hx⟩) Or.inr
  rw [← he]
  exact hsmall.union hlarge

end GPFilament
