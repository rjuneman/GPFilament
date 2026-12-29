/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageData
public import GPFilament.Linear.PhaseFormData
import GPFilament.Linear.AmplitudeTimeMotion
import GPFilament.Approximation.CurveStepBounds

/-! # The accumulated outer amplitude in slow time -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament

open AmplitudeTime PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 1500000 in
/-- L6 (Lemma 8.5): the sum of the outer amplitudes in the slow time `t`. A derivative in `t` costs `ε⁻¹`, but the parts that are not slow are small. The same holds for the derivatives along a bounded
velocity field `Y`. -/
theorem amplitude_time (K n : ℕ) (κ : ℝ) : ∃ C : ℝ, ∀ {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T₀ r₀ ρ₀ ρ₁ : ℝ} [Fact (0 < L)] {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} {N C₀ : ℕ → ℝ} {b : ℝ → Background}
    {S : StageSetting} {m : ℕ} {G : ℝ} {X : ℕ → StageData}, n + 2 ≤ m → IsStageSetting L T₀ r₀ ρ₁ N b m G S → (∀ k ≤ K, IsStage hw L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m G (S.ε ^ ((k + 5) / 4 : ℝ)) (X k)) →
      (X 0).β = 0 → (∀ k < K, (X (k + 1)).β = (X k).β + (X k).b) → ∀ k ≤ K, let B : ℝ³ → ℝ → ℝ := fun x t ↦ (X k).β x (t / S.c)
        (∀ t ∈ Icc 0 T₀, ∀ x, ‖iteratedFDeriv ℝ n (B · t) x‖ ≤ C * G * S.ε ^ 2 ∧ ‖iteratedFDeriv ℝ n (fun x ↦ derivWithin (B x) (Icc 0 T₀) t) x‖ ≤ C * G * S.ε ^ (5 / 4 : ℝ) ∧
          ‖iteratedFDeriv ℝ n (fun x ↦ iteratedDerivWithin 2 (B x) (Icc 0 T₀) t) x‖ ≤ C * G * S.ε ^ (1 / 4 : ℝ)) ∧
        ∀ Y : ℝ³ → ℝ → ℝ³, ContDiffOn ℝ ∞ (uncurry Y) (univ ×ˢ Icc 0 T₀) →
          (∀ i ≤ n + 1, ∀ t ∈ Icc 0 T₀, ∀ x, ‖iteratedFDeriv ℝ i (Y · t) x‖ ≤ κ ∧ ‖iteratedFDeriv ℝ i (fun x ↦ derivWithin (Y x) (Icc 0 T₀) t) x‖ ≤ κ) → ∀ t ∈ Icc 0 T₀, ∀ x,
            ‖iteratedFDeriv ℝ n (scalarMotion T₀ Y B · t) x‖ ≤ C * G * S.ε ^ (5 / 4 : ℝ) ∧ ‖iteratedFDeriv ℝ n (scalarMotion T₀ Y (scalarMotion T₀ Y B) · t) x‖ ≤ C * G * S.ε ^ (1 / 4 : ℝ) := by
  let d := transportConstant n κ
  let C₁ : ℝ := 9 * K
  refine ⟨C₁ * (1 + 3 * d + d ^ 2), ?_⟩
  intro w hw L T₀ r₀ ρ₀ ρ₁ inst 𝔾 N C₀ b S m G X hn hS hX hzero hstep k hk B
  obtain ⟨hε, hε₃, hT, hcT, _⟩ := hS.scale
  have hc := (CurveStep.curve_scales hS).1
  have hT₀ : 0 < T₀ := hcT ▸ mul_pos hc hT
  have hε₁ : S.ε < 1 := hε₃.trans_lt (by norm_num)
  have hG : 0 ≤ G := zero_le_one.trans hS.logs.1
  have hlog : 2 / 3 ≤ |Real.log S.ε| := by
    rw [abs_of_neg (Real.log_neg hε hε₁)]
    linarith [Real.log_le_sub_one_of_pos hε]
  have hεc : S.ε ≤ 3 * S.c := by
    have hs : √(2 : ℝ) ≤ 2 := by norm_num
    have hp : 0 < √(2 : ℝ) := by positivity
    unfold StageSetting.c
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hp).mpr
    nlinarith [mul_le_mul_of_nonneg_left hs hε.le, mul_le_mul_of_nonneg_left hlog hε.le]
  have hInv : S.c⁻¹ * S.ε ≤ 3 := by
    rw [← div_eq_inv_mul]
    exact (div_le_iff₀ hc).mpr hεc
  have hInv₀ : 0 ≤ S.c⁻¹ * S.ε := by positivity
  let p := S.ε ^ (5 / 4 : ℝ)
  let q := S.ε ^ (1 / 4 : ℝ)
  have hp : p = S.ε * q := by
    dsimp [p, q]
    rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add hε, Real.rpow_one]
  have hqp : p ≤ q := by
    rw [hp]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hε.le _) hε₁.le
  have hεp : S.ε ^ 2 ≤ p := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε₁.le (by norm_num)
  have hkK : (k : ℝ) ≤ K := by exact_mod_cast hk
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hd : 0 ≤ d := transportConstant_nonneg n κ
  have hA : (k : ℝ) * (S.ε ^ 2 * G) ≤ C₁ * G * S.ε ^ 2 := by
    have hk₁ : (k : ℝ) ≤ C₁ := hkK.trans (by dsimp [C₁]; linarith [Nat.cast_nonneg (α := ℝ) K])
    calc
      _ ≤ C₁ * (S.ε ^ 2 * G) := mul_le_mul_of_nonneg_right hk₁ (by positivity)
      _ = _ := by ring
  have hD : S.c⁻¹ * ((k : ℝ) * (S.ε * p * G)) ≤ C₁ * G * p := by
    have hk₃ : 3 * (k : ℝ) ≤ C₁ := by
      dsimp [C₁]
      linarith [Nat.cast_nonneg (α := ℝ) K]
    calc
      _ = (S.c⁻¹ * S.ε) * k * G * p := by ring
      _ ≤ 3 * (k : ℝ) * G * p := by gcongr
      _ ≤ _ := by gcongr
  have hE : S.c⁻¹ ^ 2 * ((k : ℝ) * (S.ε * p * G)) ≤ C₁ * G * q := by
    have hInv₂ : (S.c⁻¹ * S.ε) ^ 2 ≤ 9 := by
      simpa only [show (3 : ℝ) ^ 2 = 9 by norm_num] using pow_le_pow_left₀ hInv₀ hInv 2
    calc
      _ = (S.c⁻¹ * S.ε) ^ 2 * k * G * q := by rw [hp]; ring
      _ ≤ 9 * (K : ℝ) * G * q := by gcongr
      _ = _ := rfl
  obtain ⟨hβ, hβt⟩ := stage_sum hε hε₁.le hT hG hX hzero hstep k hk
  obtain ⟨hb, h₀, h₁, h₂⟩ := slow_jets hT hc hcT (hβ.of_le_order hn)
    (hβt.of_le_order (show n + 1 ≤ m by omega))
  have b₀ : SpatialJet T₀ (n + 2) B (C₁ * G * S.ε ^ 2) := fun t ht ↦ (h₀ t ht).mono hA
  have b₁ : SpatialJet T₀ (n + 1) (slabRate T₀ B) (C₁ * G * p) := fun t ht ↦ (h₁ t ht).mono hD
  have b₂ : SpatialJet T₀ n (slabRate T₀ (slabRate T₀ B)) (C₁ * G * q) :=
    fun t ht ↦ (h₂ t ht).mono hE
  have hCC : C₁ ≤ C₁ * (1 + 3 * d + d ^ 2) := by
    apply le_mul_of_one_le_right hC₁
    nlinarith [sq_nonneg d]
  refine ⟨?_, ?_⟩
  · intro t ht x
    have h₂eq : (fun x ↦ iteratedDerivWithin 2 (B x) (Icc 0 T₀) t) =
        (slabRate T₀ (slabRate T₀ B) · t) := by
      funext y
      rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDerivWithin_succ (n := 1), iteratedDerivWithin_one]
      rfl
    rw [h₂eq]
    exact ⟨(b₀.bound (by omega) ht x).trans (by gcongr),
      (b₁.bound (Nat.le_succ n) ht x).trans (by gcongr),
      (b₂.bound le_rfl ht x).trans (by gcongr)⟩
  · intro Y hY hκ t ht x
    obtain ⟨hM, hMM⟩ := material_jets hT₀ hb b₀ b₁ b₂ hY hκ
    have hMle : C₁ * G * p + d * (C₁ * G * S.ε ^ 2) ≤ C₁ * (1 + 3 * d + d ^ 2) * G * p := by
      calc
        _ ≤ C₁ * G * p + d * (C₁ * G * p) := by gcongr
        _ = C₁ * (1 + d) * G * p := by ring
        _ ≤ _ := by
          have hcoef : 1 + d ≤ 1 + 3 * d + d ^ 2 := by nlinarith [sq_nonneg d]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef hC₁) hG) (by positivity)
    have hMMle : C₁ * G * q + d * (C₁ * G * p) + d * (C₁ * G * S.ε ^ 2) +
        d * (C₁ * G * p + d * (C₁ * G * S.ε ^ 2)) ≤ C₁ * (1 + 3 * d + d ^ 2) * G * q := by
      have hεq := hεp.trans hqp
      calc
        _ ≤ C₁ * G * q + d * (C₁ * G * q) + d * (C₁ * G * q) +
            d * (C₁ * G * q + d * (C₁ * G * q)) := by gcongr
        _ = _ := by ring
    exact ⟨(hM.bound (Nat.le_succ n) ht x).trans hMle, (hMM.bound le_rfl ht x).trans hMMle⟩

end GPFilament
