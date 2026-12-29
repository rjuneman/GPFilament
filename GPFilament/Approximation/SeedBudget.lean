/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.SeedWave
import GPFilament.Approximation.SeedCurveScales
import GPFilament.Approximation.CycleWaveBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Logarithmic budgets for the initial source and wave -/

@[expose] public noncomputable section

open Set Filter Function
open scoped Topology

namespace GPFilament.Seed

theorem quarter_powlog_tendsto (C : ℝ) (p : ℕ) :
    Tendsto (fun ε : ℝ ↦ C * |Real.log ε| ^ p * ε^(1/4:ℝ)) (𝓝[>] 0) (𝓝 0) := by
  have H := ((isLittleO_abs_log_rpow_rpow_nhdsGT_zero (p:ℝ)
    (s := -(1/4:ℝ)) (by norm_num)).tendsto_div_nhds_zero).const_mul C
  rw [mul_zero] at H
  refine H.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε
  simp only [Real.rpow_natCast, Real.rpow_neg (le_of_lt hε), div_inv_eq_mul, mul_assoc]

theorem seed_budgets {Cₛ Csrc Cwave Ccore Cimag ε₀ : ℝ} {pₛ psrc pwave : ℕ}
    (hCₛ : 0 ≤ Cₛ) (hCsrc : 1 ≤ Csrc) (hCcore : 0 ≤ Ccore) (hCimag : 0 ≤ Cimag) (hε₀ : 0 < ε₀) :
    ∃ (p : ℕ) (C : ℝ), ∃ η, η ∈ Ioc 0 ε₀ ∧ ∀ ε ∈ Ioo 0 η,
      let ℓ := |Real.log ε|
      let G₀ := Cₛ*ℓ^pₛ
      let G := C*ℓ^p
      let V := Csrc*G₀^psrc
      ∃ D : ℝ, G₀ ≤ D ∧ V ≤ D ∧ ℓ*V ≤ D ∧ G₀ ≤ G ∧ Ccore*G₀ ≤ G ∧ Cimag*G₀ ≤ G ∧
        max 1 Cwave*D^pwave ≤ G ∧ max 1 Cwave*D^pwave*ε^(1/4:ℝ) ≤ 1 ∧ ε*G ≤ 1/16 := by
  let Cᵥ := Csrc*Cₛ^psrc
  let CD := Cₛ+Cᵥ+1
  let q := max pₛ (pₛ*psrc+1)
  let W := max 1 Cwave*CD^pwave
  let p := max pₛ (q*pwave)
  let C := Cₛ+Ccore*Cₛ+Cimag*Cₛ+W+1
  have hCᵥ : 0 ≤ Cᵥ := mul_nonneg (zero_le_one.trans hCsrc) (pow_nonneg hCₛ _)
  have hCD : 0 ≤ CD := by dsimp [CD]; linarith
  have hW : 0 ≤ W := mul_nonneg (zero_le_one.trans (le_max_left _ _)) (pow_nonneg hCD _)
  have hGate : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo 0 ε₀ ∧ 1 ≤ |Real.log ε| ∧
      W*|Real.log ε|^(q*pwave)*ε^(1/4:ℝ) < 1 ∧ C*|Real.log ε|^p*ε < 1/16 := by
    filter_upwards [Ioo_mem_nhdsGT hε₀,SeedCurve.log_abs_tendsto.eventually_ge_atTop (1:ℝ),
      (quarter_powlog_tendsto W (q*pwave)).eventually_lt_const zero_lt_one,
      (SeedCurve.epsilon_powlog_tendsto C p).eventually_lt_const (by norm_num : (0:ℝ) < 1/16)]
      with ε hε hl hWave hG
    exact ⟨hε,hl,hWave,hG⟩
  obtain ⟨η,hη,hgate⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hGate
  refine ⟨p,C,min η ε₀,⟨lt_min hη hε₀,min_le_right _ _⟩,?_⟩
  intro ε hε
  obtain ⟨_,hl,hWave,hG⟩ := hgate ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
  intro ℓ G₀ G V
  change 1 ≤ ℓ at hl
  have hV : V = Cᵥ*ℓ^(pₛ*psrc) := by dsimp [V,G₀,Cᵥ]; rw [mul_pow,← pow_mul]; ring
  have hV' : ℓ*V = Cᵥ*ℓ^(pₛ*psrc+1) := by rw [hV,pow_succ]; ring
  have hWW : max 1 Cwave*(CD*ℓ^q)^pwave = W*ℓ^(q*pwave) := by rw [mul_pow,← pow_mul,← mul_assoc]
  have hCcore₀ := mul_nonneg hCcore hCₛ
  have hCimag₀ := mul_nonneg hCimag hCₛ
  refine ⟨CD*ℓ^q,SeedCurve.log_budget_mono hl hCₛ (by dsimp [CD]; linarith) (le_max_left _ _),
    ?_,?_,SeedCurve.log_budget_mono hl hCₛ (by dsimp [C]; linarith) (le_max_left _ _),?_,?_,?_,?_,?_⟩
  · rw [hV]
    exact SeedCurve.log_budget_mono hl hCᵥ (by dsimp [CD]; linarith) (by dsimp [q]; omega)
  · rw [hV']
    exact SeedCurve.log_budget_mono hl hCᵥ (by dsimp [CD]; linarith) (le_max_right _ _)
  · rw [show Ccore*G₀ = (Ccore*Cₛ)*ℓ^pₛ by simp only [G₀,mul_assoc]]
    exact SeedCurve.log_budget_mono hl hCcore₀ (by dsimp [C]; linarith) (le_max_left _ _)
  · rw [show Cimag*G₀ = (Cimag*Cₛ)*ℓ^pₛ by simp only [G₀,mul_assoc]]
    exact SeedCurve.log_budget_mono hl hCimag₀ (by dsimp [C]; linarith) (le_max_left _ _)
  · rw [hWW]
    exact SeedCurve.log_budget_mono hl hW (by dsimp [C]; linarith) (le_max_right _ _)
  · rw [hWW]
    exact hWave.le
  · rw [mul_comm]
    exact hG.le

theorem second_stage_wave_bounds {ε T D G C : ℝ} {p m : ℕ}
    {F H a b : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hD : 0 ≤ D)
    (hW : max 1 C*D^p ≤ G) (hsmall : max 1 C*D^p*ε^(1/4:ℝ) ≤ 1)
    (h : IsOuterWave ε T m (C*D^p*(ε*√ε)) (C*D^p*ε^2) (C*D^p*(ε^2*√ε)) F H a b) :
    ∃ B : ℝ, 0 ≤ B ∧ B ≤ ε^2*G ∧ B ≤ ε^(5/4:ℝ)*G ∧
      IsOuterWave ε T m (ε^(5/4:ℝ)) B (ε*ε^(5/4:ℝ)*G) F H a b := by
  let A := ε^(5/4:ℝ)
  let W := max 1 C*D^p
  let B := W*ε^2
  have hW₀ : 0 ≤ W := mul_nonneg (zero_le_one.trans (le_max_left _ _)) (pow_nonneg hD _)
  have hCW : C*D^p ≤ W := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hD _)
  have hG := hW₀.trans hW
  have hA : 0 ≤ A := Real.rpow_nonneg hε.le _
  have hAA : ε^2 ≤ A := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
  have ha : C*D^p*(ε*√ε) ≤ A := calc
    _ ≤ W*(ε*√ε) := mul_le_mul_of_nonneg_right hCW (by positivity)
    _ = A*(W*ε^(1/4:ℝ)) := by
      rw [show ε*√ε = A*ε^(1/4:ℝ) by
        dsimp [A]
        rw [Real.sqrt_eq_rpow,← Real.rpow_add hε]
        calc
          ε * ε^(1/2:ℝ) = ε^(1:ℝ)*ε^(1/2:ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hε]; norm_num]
      ring
    _ ≤ A := mul_le_of_le_one_right hA hsmall
  have hb : C*D^p*ε^2 ≤ B := mul_le_mul_of_nonneg_right hCW (sq_nonneg _)
  have hr : C*D^p*(ε^2*√ε) ≤ ε*A*G := calc
    _ ≤ W*(ε^2*√ε) := mul_le_mul_of_nonneg_right hCW (by positivity)
    _ ≤ G*(ε*A) := by
      apply mul_le_mul hW _ (by positivity) hG
      dsimp [A]
      rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_add hε]
      calc
        _ ≤ ε^((1:ℝ)+5/4) := Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
        _ = _ := by rw [Real.rpow_add hε,Real.rpow_one]
    _ = _ := by ring
  have hBG : B ≤ ε^2*G := (mul_le_mul_of_nonneg_right hW (sq_nonneg ε)).trans_eq (mul_comm G _)
  refine ⟨B,mul_nonneg hW₀ (sq_nonneg _),hBG,hBG.trans (mul_le_mul_of_nonneg_right hAA hG),?_⟩
  refine ⟨h.smooth,h.initial,h.wave,h.amplitude,CycleWave.slab_mono h.value le_rfl ha,
    fun j ↦ ⟨CycleWave.slab_mono (h.gradient j).1 le_rfl ha,CycleWave.sobolev_mono (h.gradient j).2 le_rfl ha⟩,
    ⟨CycleWave.slab_mono h.rate.1 le_rfl ha,CycleWave.sobolev_mono h.rate.2 le_rfl ha⟩,
    ⟨CycleWave.slab_mono h.size.1 le_rfl hb,CycleWave.sobolev_mono h.size.2 le_rfl hb⟩,
    ⟨CycleWave.slab_mono h.size_rate.1 le_rfl hr,CycleWave.sobolev_mono h.size_rate.2 le_rfl hr⟩⟩

end GPFilament.Seed
