/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.DiscPolar

/-! # Parseval identities for the potential, kinetic and boundary terms -/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Real Set
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.DiscCoercivity

def modeMass (u : ℝ × ℝ → ℂ) (n : ℤ) (r : ℝ) : ℝ := ‖radialCoeff u n r‖ ^ 2

def modeAmplitude (u : ℝ × ℝ → ℂ) (n : ℤ) (r : ℝ) : ℝ :=
  ‖radialCoeff u n r - starRingEnd ℂ (radialCoeff u (-n) r)‖ ^ 2 / 4

def modeKinetic (u : ℝ × ℝ → ℂ) (n : ℤ) (r : ℝ) : ℝ :=
  ‖deriv (radialCoeff u n) r‖ ^ 2 + ((n : ℝ) + 1) ^ 2 * modeMass u n r / r ^ 2

def modeForm (w : ℝ → ℝ) (u : ℝ × ℝ → ℂ) (n : ℤ) (r : ℝ) : ℝ :=
  (modeKinetic u n r - (1 - w r ^ 2) * modeMass u n r + 2 * w r ^ 2 * modeAmplitude u n r) * r

def modeEnergy (w : ℝ → ℝ) (u : ℝ × ℝ → ℂ) (n : ℤ) (r : ℝ) : ℝ :=
  (modeKinetic u n r + modeMass u n r / (1 + r ^ 2) + w r ^ 2 * modeAmplitude u n r) * r

theorem average_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    average (fun t ↦ f t + g t) = average f + average g := by
  unfold average
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),smul_add]

theorem average_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    average (fun t ↦ f t - g t) = average f - average g := by
  unfold average
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),smul_sub]

theorem average_mul (c : ℝ) (f : ℝ → ℝ) : average (fun t ↦ c * f t) = c * average f := by
  simp only [average,intervalIntegral.integral_const_mul,smul_eq_mul]
  ring

theorem average_div (f : ℝ → ℝ) (c : ℝ) : average (fun t ↦ f t / c) = average f / c := by
  simp only [div_eq_inv_mul,average_mul]

theorem hasSum_mass {u : ℝ × ℝ → ℂ} (hu : Continuous u) (r : ℝ) :
    HasSum (fun n ↦ modeMass u n r) (average (fun t ↦ ‖u (r,t)‖ ^ 2)) :=
  parseval (hu.comp (continuous_const.prodMk continuous_id))

theorem hasSum_amplitude {u : ℝ × ℝ → ℂ} (hu : Continuous u) (r : ℝ) :
    HasSum (fun n ↦ modeAmplitude u n r) (average (fun t ↦ (u (r,t)).im ^ 2)) := by
  have hf : Continuous (fun t ↦ u (r,t)) := hu.comp (continuous_const.prodMk continuous_id)
  have hf' : Continuous (fun t ↦ ((u (r,t)).im : ℂ)) := Complex.continuous_ofReal.comp (Complex.continuous_im.comp hf)
  have h := parseval hf'
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs] at h
  refine h.congr_fun fun n ↦ ?_
  rw [coeff_im hf,norm_mul,norm_inv,norm_mul,Complex.norm_I,Complex.norm_ofNat,mul_one,mul_pow,inv_pow]
  unfold modeAmplitude radialCoeff
  ring

theorem hasSum_kinetic {u : ℝ × ℝ → ℂ} (hu : ContDiff ℝ 1 u) (r : ℝ)
    (hp : Periodic (fun t ↦ u (r,t)) (2 * Real.pi)) :
    HasSum (fun n ↦ modeKinetic u n r) (average (kinetic u r)) := by
  have hr : Continuous (radial u r) := (partial_continuous hu 0).comp (continuous_const.prodMk continuous_id)
  have ht : Continuous (angular u r) := ((partial_continuous hu 1).add (continuous_const.mul hu.continuous)).comp (continuous_const.prodMk continuous_id)
  have he : average (kinetic u r) = average (fun t ↦ ‖radial u r t‖ ^ 2) +
      average (fun t ↦ ‖angular u r t‖ ^ 2) / r ^ 2 := by
    change average (fun t ↦ ‖radial u r t‖ ^ 2 + ‖angular u r t‖ ^ 2 / r ^ 2) = _
    rw [average_add,average_div]
    · exact hr.norm.pow _
    · exact (ht.norm.pow _).div_const _
  rw [he]
  refine ((parseval hr).add ((parseval ht).div_const (r ^ 2))).congr_fun fun n ↦ ?_
  rw [angular_coeff hu hp,← (contDiff_radialCoeff hu n).2 r]
  simp only [modeKinetic,modeMass,norm_mul,Complex.norm_I,mul_one,← Complex.ofReal_intCast,
    ← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]

theorem hasSum_form {w : ℝ → ℝ} {u : ℝ × ℝ → ℂ} (hu : ContDiff ℝ 1 u) (r : ℝ)
    (hp : Periodic (fun t ↦ u (r,t)) (2 * Real.pi)) :
    HasSum (fun n ↦ modeForm w u n r) (r * average (polarForm w u r)) := by
  have hc : Continuous (fun t ↦ u (r,t)) := hu.continuous.comp (continuous_const.prodMk continuous_id)
  have hr : Continuous (radial u r) := (partial_continuous hu 0).comp (continuous_const.prodMk continuous_id)
  have ht : Continuous (angular u r) := ((partial_continuous hu 1).add (continuous_const.mul hu.continuous)).comp (continuous_const.prodMk continuous_id)
  have hk : Continuous (kinetic u r) := (hr.norm.pow 2).add ((ht.norm.pow 2).div_const _)
  have h := ((hasSum_kinetic hu r hp).sub ((hasSum_mass hu.continuous r).mul_left (1 - w r ^ 2))).add
    ((hasSum_amplitude hu.continuous r).mul_left (2 * w r ^ 2))
  have hM : Continuous (fun t ↦ (1 - w r ^ 2) * ‖u (r,t)‖ ^ 2) := continuous_const.mul (hc.norm.pow 2)
  have hA : Continuous (fun t ↦ 2 * w r ^ 2 * (u (r,t)).im ^ 2) := continuous_const.mul ((Complex.continuous_im.comp hc).pow 2)
  have hS : Continuous (fun t ↦ kinetic u r t - (1 - w r ^ 2) * ‖u (r,t)‖ ^ 2) := hk.sub hM
  have he : r * average (polarForm w u r) =
      (average (kinetic u r) - (1 - w r ^ 2) * average (fun t ↦ ‖u (r,t)‖ ^ 2) +
        2 * w r ^ 2 * average (fun t ↦ (u (r,t)).im ^ 2)) * r := by
    unfold polarForm
    rw [average_add hS hA,average_sub hk hM,average_mul,average_mul]
    ring
  rw [he]
  exact h.mul_right r

theorem hasSum_energy {w : ℝ → ℝ} {u : ℝ × ℝ → ℂ} (hu : ContDiff ℝ 1 u) (r : ℝ)
    (hp : Periodic (fun t ↦ u (r,t)) (2 * Real.pi)) :
    HasSum (fun n ↦ modeEnergy w u n r) (r * average (polarEnergy w u r)) := by
  have hc : Continuous (fun t ↦ u (r,t)) := hu.continuous.comp (continuous_const.prodMk continuous_id)
  have hr : Continuous (radial u r) := (partial_continuous hu 0).comp (continuous_const.prodMk continuous_id)
  have ht : Continuous (angular u r) := ((partial_continuous hu 1).add (continuous_const.mul hu.continuous)).comp (continuous_const.prodMk continuous_id)
  have hk : Continuous (kinetic u r) := (hr.norm.pow 2).add ((ht.norm.pow 2).div_const _)
  have h := ((hasSum_kinetic hu r hp).add ((hasSum_mass hu.continuous r).div_const (1 + r ^ 2))).add
    ((hasSum_amplitude hu.continuous r).mul_left (w r ^ 2))
  have hM : Continuous (fun t ↦ ‖u (r,t)‖ ^ 2 / (1 + r ^ 2)) := (hc.norm.pow 2).div_const _
  have hA : Continuous (fun t ↦ w r ^ 2 * (u (r,t)).im ^ 2) := continuous_const.mul ((Complex.continuous_im.comp hc).pow 2)
  have hS : Continuous (fun t ↦ kinetic u r t + ‖u (r,t)‖ ^ 2 / (1 + r ^ 2)) := hk.add hM
  have he : r * average (polarEnergy w u r) =
      (average (kinetic u r) + average (fun t ↦ ‖u (r,t)‖ ^ 2) / (1 + r ^ 2) +
        w r ^ 2 * average (fun t ↦ (u (r,t)).im ^ 2)) * r := by
    unfold polarEnergy
    rw [average_add hS hA,average_add hk hM,average_div,average_mul]
    ring
  rw [he]
  exact h.mul_right r

theorem mode_energy_nonneg (w : ℝ → ℝ) (u : ℝ × ℝ → ℂ) (n : ℤ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ modeEnergy w u n r := by
  unfold modeEnergy modeKinetic modeMass modeAmplitude
  positivity

theorem mode_form_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (u : ℝ × ℝ → ℂ) (n : ℤ)
    {R r : ℝ} (hr : r ∈ Ioc 0 R) : |modeForm w u n r| ≤ (3 + R ^ 2) * modeEnergy w u n r := by
  let X := modeKinetic u n r
  let Y := modeMass u n r
  let Z := w r ^ 2 * modeAmplitude u n r
  have hX : 0 ≤ X := by unfold X modeKinetic modeMass; positivity
  have hY : 0 ≤ Y := by unfold Y modeMass; positivity
  have hZ : 0 ≤ Z := by unfold Z modeAmplitude; positivity
  have hW : 0 ≤ 1 - w r ^ 2 ∧ 1 - w r ^ 2 ≤ 1 := by
    have h₀ := hw.pos hr.1
    have h₁ := hw.lt_one hr.1
    constructor <;> nlinarith
  have hRr := pow_le_pow_left₀ hr.1.le hr.2 2
  have hM : Y ≤ (1 + R ^ 2) * (Y / (1 + r ^ 2)) := by
    have h := mul_le_mul_of_nonneg_right (show 1 + r ^ 2 ≤ 1 + R ^ 2 by linarith)
      (div_nonneg hY (show 0 ≤ 1 + r ^ 2 by positivity))
    calc
      _ = (1 + r ^ 2) * (Y / (1 + r ^ 2)) := by field_simp
      _ ≤ _ := h
  have hAbs : |X - (1 - w r ^ 2) * Y + 2 * Z| ≤ (3 + R ^ 2) * (X + Y / (1 + r ^ 2) + Z) := by
    rw [abs_le]
    have hp := mul_le_mul_of_nonneg_right hW.2 hY
    have hp' := mul_nonneg hW.1 hY
    constructor <;> nlinarith [mul_nonneg hX (sq_nonneg R),mul_nonneg hZ (sq_nonneg R),
      div_nonneg hY (show 0 ≤ 1 + r ^ 2 by positivity)]
  unfold modeForm modeEnergy
  rw [abs_mul,abs_of_pos hr.1,← mul_assoc (3 + R ^ 2),mul_assoc (2 : ℝ)]
  exact mul_le_mul_of_nonneg_right hAbs hr.1.le

end GPFilament.DiscCoercivity
