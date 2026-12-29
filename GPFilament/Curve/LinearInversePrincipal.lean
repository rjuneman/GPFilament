/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.Evolution
import all GPFilament.Curve.FlatSymbol
import all GPFilament.Curve.NormalLogSymbol

/-! # Smooth normalized principal multipliers -/

@[expose] public noncomputable section

open Set Function MeasureTheory
open scoped ENNReal ContDiff

namespace GPFilament.LinearInverse

abbrev BoundedReal := lp (fun _ : ℤ ↦ ℝ) ∞

private def rhoWindow (p : ℝ × ℝ) : ℝ × ℝ :=
  (4 * p.2 * Real.cos (p.1 * p.2), -(4 * p.2 * Real.sin (p.1 * p.2)))

private theorem rhoWindow_smooth : ContDiff ℝ ∞ rhoWindow := by unfold rhoWindow; fun_prop

theorem flatRho_shift_smooth :
    ∃ r : ℝ → BoundedReal, ContDiff ℝ ∞ r ∧
      ∀ θ n, r θ n = flatRho (|2 * Real.pi * n + θ| / 2) + 1/2 := by
  let d : C(HalfInterval, ℝ) := ⟨Subtype.val,continuous_subtypeVal⟩
  let w (θ : ℝ) : C(HalfInterval, ℝ × ℝ) :=
    ChartPrimitive.pair (ContinuousLinearMap.const ℝ HalfInterval θ,d)
  have hw : ContDiff ℝ ∞ w := by
    let pair : C(HalfInterval,ℝ) × C(HalfInterval,ℝ) →L[ℝ] C(HalfInterval,ℝ×ℝ) := ChartPrimitive.pair
    exact pair.contDiff.comp
      ((ContinuousLinearMap.const ℝ HalfInterval : ℝ →L[ℝ] C(HalfInterval,ℝ)).contDiff.prodMk (contDiff_const (c := d)))
  have hs : ContDiff ℝ ∞ (superposition (K := HalfInterval) univ rhoWindow) := by
    rw [← contDiffOn_univ]
    have h := contDiffOn_superposition (K := HalfInterval) isOpen_univ rhoWindow_smooth.contDiffOn
      (fun u hu t ↦ superposition_apply rhoWindow_smooth.continuous.continuousOn hu t)
    simpa only [mem_univ,implies_true,Set.ofPred_true] using h
  refine ⟨fun θ ↦ windowMultiplier (superposition univ rhoWindow (w θ)),
    windowMultiplier.contDiff.comp (hs.comp hw),fun θ n ↦ ?_⟩
  change windowIntegral (superposition univ rhoWindow (w θ)) n = _
  rw [rho_integral]
  have hi := intervalIntegral.integral_comp_mul_left
    (f := fun t : ℝ ↦ t * Real.cos ((|2*Real.pi*n+θ|/2)*t))
    (a := 0) (b := 1/2) (c := 2)
  norm_num at hi
  have H := congrArg (fun x : ℝ ↦ 2 * x) hi
  rw [show 2 * (1 / 2 * (∫ x : ℝ in 0..1, x * Real.cos (|2*Real.pi*n+θ|/2*x))) =
      (∫ x : ℝ in 0..1, x * Real.cos (|2*Real.pi*n+θ|/2*x)) by ring] at H
  rw [← H,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at ht
  simp only [windowIntegrand,extendWindow,projIcc_of_mem _ ht,
    superposition_apply rhoWindow_smooth.continuous.continuousOn (fun _ ↦ mem_univ _),
    w,ChartPrimitive.pair_apply,rhoWindow,d,ContinuousMap.coe_mk]
  change Real.cos (2*Real.pi*n*t) * (4*t*Real.cos (θ*t)) +
    Real.sin (2*Real.pi*n*t) * -(4*t*Real.sin (θ*t)) = _
  have harg : (|2*Real.pi*n+θ|/2)*(2*t) = |2*Real.pi*n+θ| * t := by ring
  rw [harg,show |2*Real.pi*n+θ| * t = |(2*Real.pi*n+θ)*t| by rw [abs_mul,abs_of_nonneg ht.1],
    Real.cos_abs,add_mul,Real.cos_add]
  ring

private theorem abs_freq_le (n : ℤ) : |2 * Real.pi * n| ≤ freqWeight n :=
  nonneg_le_nonneg_of_sq_le_sq (freqWeight_pos n).le (by
    simpa only [← pow_two,sq_abs,freqWeight_sq] using
      (le_add_of_nonneg_left (a := (2 * Real.pi * n) ^ 2) zero_le_one))

private theorem weighted_power_bounded {a : ℝ} (ha : 2 ≤ a) (k : ℕ) (hk : k ≤ 2) (n : ℤ) :
    ‖(2 * Real.pi * n)^k / freqWeight n^a‖ ≤ 1 := by
  rw [norm_div,norm_pow,Real.norm_of_nonneg (Real.rpow_nonneg (freqWeight_pos n).le a),Real.norm_eq_abs]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos (freqWeight_pos n) _)).mpr
  rw [one_mul]
  calc
    _ ≤ freqWeight n^k := pow_le_pow_left₀ (abs_nonneg _) (abs_freq_le n) _
    _ ≤ _ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (one_le_freqWeight n) ((by exact_mod_cast hk : (k : ℝ) ≤ 2).trans ha)

private def powerWeight {a : ℝ} (ha : 2 ≤ a) (k : ℕ) (hk : k ≤ 2) : BoundedReal :=
  ⟨fun n ↦ (2 * Real.pi * n)^k / freqWeight n^a,
    memℓp_infty ⟨1,by rintro _ ⟨n,rfl⟩; exact weighted_power_bounded ha k hk n⟩⟩

private def logWeight {ε : ℝ} (hε : 0 < ε) : BoundedReal :=
  ⟨fun n ↦ Real.log (freqWeight n) / freqWeight n^ε,
    memℓp_infty ⟨ε⁻¹,by
      rintro _ ⟨n,rfl⟩
      change ‖Real.log (freqWeight n) / freqWeight n^ε‖ ≤ ε⁻¹
      rw [Real.norm_of_nonneg (div_nonneg (Real.log_nonneg (one_le_freqWeight n))
        (Real.rpow_nonneg (freqWeight_pos n).le _)),div_le_iff₀ (Real.rpow_pos_of_pos (freqWeight_pos n) _)]
      simpa only [div_eq_mul_inv,mul_comm] using Real.log_le_rpow_div (freqWeight_pos n).le hε⟩⟩

private def squareWeight {a : ℝ} (ha : 2 ≤ a) (θ : ℝ) : BoundedReal :=
  powerWeight ha 2 le_rfl + (2*θ) • powerWeight ha 1 (by decide) +
    θ^2 • powerWeight ha 0 (by decide)

private theorem squareWeight_smooth {a : ℝ} (ha : 2 ≤ a) : ContDiff ℝ ∞ (squareWeight ha) := by
  unfold squareWeight
  fun_prop

private theorem squareWeight_apply {a : ℝ} (ha : 2 ≤ a) (θ : ℝ) (n : ℤ) :
    squareWeight ha θ n = (2 * Real.pi * n + θ)^2 / freqWeight n^a := by
  change (2 * Real.pi * n)^2 / freqWeight n^a +
    (2*θ) * ((2 * Real.pi * n)^1 / freqWeight n^a) +
    θ^2 * ((2 * Real.pi * n)^0 / freqWeight n^a) = _
  ring

/-- After division by any fixed order strictly above two, the principal multiplier
depends smoothly on length, frame connection and the two core parameters. -/
theorem normalized_principal_smooth {a : ℝ} (ha : 2 < a) :
    ∃ P : ℝ × ℝ × ℝ × ℝ → BoundedReal,
      ContDiffOn ℝ ∞ P {x | 0 < x.1} ∧
      ∀ x, 0 < x.1 → ∀ n, P x n =
        principalSymbol x.1 x.2.1 x.2.2.1 x.2.2.2 n / freqWeight n^a := by
  obtain ⟨C,hC,hCv⟩ := cosIntegral_log_smooth
  obtain ⟨r,hr,hrv⟩ := flatRho_shift_smooth
  let hε : 0 < a-2 := sub_pos.mpr ha
  let P (x : ℝ × ℝ × ℝ × ℝ) :=
    (x.1⁻¹)^2 • (((-(1+x.2.2.1*(Real.log x.1+x.2.2.2))-x.2.2.1/2) • squareWeight ha.le x.2.1)
      + x.2.2.1 • (squareWeight ha.le x.2.1 * (C x.2.1+r x.2.1) +
        squareWeight (le_refl 2) x.2.1 * logWeight hε))
  refine ⟨P,?_,?_⟩
  · have hInv : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ × ℝ × ℝ ↦ x.1⁻¹) {x | 0 < x.1} :=
      contDiffOn_fst.inv fun x hx ↦ ne_of_gt hx
    have hLog : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ × ℝ × ℝ ↦ Real.log x.1) {x | 0 < x.1} :=
      contDiffOn_fst.log fun x hx ↦ ne_of_gt hx
    have hθ : ContDiff ℝ ∞ (fun x : ℝ × ℝ × ℝ × ℝ ↦ x.2.1) := contDiff_snd.fst
    have hS := (squareWeight_smooth ha.le).comp hθ
    have hS₂ := (squareWeight_smooth (le_refl 2)).comp hθ
    have hCR := (hC.comp hθ).add (hr.comp hθ)
    unfold P
    have hδ : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ × ℝ × ℝ ↦ x.2.2.1) {x | 0 < x.1} := contDiffOn_snd.snd.fst
    have hcore : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ × ℝ × ℝ ↦ x.2.2.2) {x | 0 < x.1} := contDiffOn_snd.snd.snd
    have hfirst := (((contDiffOn_const (c := (1:ℝ))).add (hδ.mul (hLog.add hcore))).neg.sub
      (hδ.div_const 2)).smul hS.contDiffOn
    exact (hInv.pow 2).smul (hfirst.add (hδ.smul ((hS.mul hCR).add
      (hS₂.mul (contDiff_const (c := logWeight hε)))).contDiffOn))
  · intro ⟨ℓ,θ,δ,c⟩ hℓ n
    change (ℓ⁻¹)^2 * ((-(1+δ*(Real.log ℓ+c))-δ/2) * squareWeight ha.le θ n +
      δ * (squareWeight ha.le θ n * (C θ n+r θ n) +
        squareWeight (le_refl 2) θ n * (Real.log (freqWeight n)/freqWeight n^(a-2)))) = _
    rw [squareWeight_apply,squareWeight_apply,hCv,hrv,principalSymbol,flatSymbol,
      show freqWeight n^a = freqWeight n^(2:ℝ)*freqWeight n^(a-2) by
        rw [← Real.rpow_add (freqWeight_pos n)]; congr 1; ring]
    have hw := freqWeight_pos n
    have hℓ : ℓ ≠ 0 := ne_of_gt hℓ
    field_simp [Real.rpow_pos_of_pos hw, hℓ]
    ring

end GPFilament.LinearInverse

end
