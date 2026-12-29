/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.StaticLiftAssembly
import GPFilament.Linear.StaticLiftSourceAssembly
import GPFilament.Linear.StaticLiftFrameSource
import GPFilament.Linear.StaticLiftSpatialSource
import GPFilament.Linear.RegionalComparison

/-! # The static part of the linear form on the lifts -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament

open StaticLift LiftStatic

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- L10, L12 (`linear-eq-Jacobiestimates`, `linear-eq-staticblocks`): the form on the lifts without the square of the derivative along the filament. On a lift it is small, because the translations
are zero modes of the vortex. The number `A'` is the norm of `ε ∂ₛa`. -/
theorem lift_static {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) : ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ C, ∃ ε₀ > 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ},
    IsLiftBackground w K P B μ t → B.d = d → B.ε ≤ ε₀ → ∀ {a : ℝ → ℝ²}, ContDiff ℝ ∞ a → Periodic a B.L →
      let A : ℝ := √(B.coeffSq a)
      let A' : ℝ := √(B.coeffSq fun s ↦ B.ε • deriv a s)
      let 𝔟 : (ℝ³ → ℂ) → (ℝ³ → ℂ) → ℝ := movingForm B.c (B.V · t) (B.Y · t) (B.θ · t)
      |𝔟 (B.lift t a) (B.lift t a) - B.longForm t (B.lift t a)| ≤ C * (B.c * A ^ 2 + B.ε * A * A') ∧
        ∀ {u : ℝ³ → ℂ}, IsSobolevSmooth u →
          |𝔟 (B.lift t a) u - B.longPairing t (B.lift t a) u| ≤ C * B.ε * (A + |Real.log B.ε| * A') * √(B.transverseEnergy t w u + B.farForm t u) := by
  apply lift_static_from_envelopes hw K P (δ := 1/4) (by norm_num)
  intro d hd
  obtain ⟨D,hD,hDB⟩ := basis_spatial_source_bound hw K P d hd
  obtain ⟨F,hF,hFB⟩ := basis_frame_source_bound hw K P d hd.1 hd.2
  let M := max D F
  have hM : 0 ≤ M := hD.trans (le_max_left _ _)
  obtain ⟨C,hC,hCB⟩ := basis_source_envelopes hw K P hM
  let k := max 1 K
  obtain ⟨η,hη,hηB⟩ := Regional.eventually_log_small (M := k) (η := 1)
    (p := 1/2) (q := 0) zero_lt_one (by norm_num)
  refine ⟨C,hC,min η (min (1/4) (Real.exp (-1))),
    lt_min hη (lt_min (by norm_num) (Real.exp_pos _)),?_⟩
  intro B μ t H hBd he a ha
  have hε := H.scales.2.2.2.1
  have he₄ : B.ε ≤ 1/4 := he.trans ((min_le_right _ _).trans (min_le_left _ _))
  have he₁ : B.ε ≤ 1 := he₄.trans (by norm_num)
  have heL : B.ε ≤ Real.exp (-1) := he.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hlog : 1 ≤ |Real.log B.ε| := by
    have h := (Real.log_le_log hε heL).trans_eq (Real.log_exp _)
    linarith only [h,neg_le_abs (Real.log B.ε)]
  have hepow : B.ε^(3/4:ℝ) ≤ 1/2 := calc
    _ ≤ B.ε^(1/2:ℝ) := Real.rpow_le_rpow_of_exponent_ge hε he₁ (by norm_num)
    _ = √B.ε := (Real.sqrt_eq_rpow _).symm
    _ ≤ _ := (Real.sqrt_le_sqrt he₄).trans_eq (by norm_num)
  have h := hηB hε (he.trans (min_le_left _ _))
  rw [Real.rpow_zero,mul_one] at h
  have hk : 1 ≤ k := le_max_left _ _
  have hpow : B.ε ≤ B.ε^(1/2:ℝ) := by
    nth_rw 1 [← Real.rpow_one B.ε]
    exact Real.rpow_le_rpow_of_exponent_ge hε he₁ (by norm_num)
  have hsmall : K*B.ε*|Real.log B.ε| ≤ 1 :=
    (mul_le_mul (mul_le_mul (le_max_right _ _) hpow hε.le (zero_le_one.trans hk))
      (le_add_of_nonneg_left zero_le_one) (abs_nonneg _) (by positivity)).trans h
  have hc : B.c ≤ B.ε := by
    have hh : B.ε * |Real.log B.ε| ≤ 1 := by
      refine (mul_le_mul (hpow.trans ?_) (le_add_of_nonneg_left zero_le_one) (abs_nonneg _) (by positivity)).trans h
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hk
        (Real.rpow_nonneg hε.le (1/2:ℝ))
    unfold FilamentData.c
    exact (show B.ε^2*|Real.log B.ε| = B.ε*(B.ε*|Real.log B.ε|) by ring).trans_le
      ((mul_le_mul_of_nonneg_left hh hε.le).trans_eq (mul_one _))
  have hd' : B.d ≤ 1 := (hBd.trans_le hd.2).trans (by norm_num)
  obtain ⟨hcore,houter⟩ := hFB H hBd he₁ hsmall
  have hb (i : Fin 2) (p : ℝ × ℝ²) (hp : p.2 ∈ ball 0 B.R) :=
    hDB H hBd he₁ hc hepow hsmall i p hp
  have hc₀ : 0 ≤ B.c := by unfold FilamentData.c; positivity
  refine hCB H hd' he₁ hepow hsmall hlog (fun i p hp ↦ ?_) (fun i p hp hy ↦ ?_) ha
  · have hy : p.2 ∈ ball (0:ℝ²) B.R := mem_ball_zero_iff.mpr (hp.trans_lt (by
      linarith only [H.scales.2.2.2.2.2.1,H.scales.2.2.2.2.2.2.2.1]))
    exact ⟨(hb i p hy).trans ((div_le_self (by positivity) (le_add_of_nonneg_right (norm_nonneg p.2))).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))),
      (hcore i p hp).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hc₀)⟩
  · dsimp only
    have hr : 0 < ‖p.2‖ := by linarith only [hp,H.scales.2.2.2.2.2.1]
    have hB := houter i p hp hy
    refine ⟨(hb i p hy).trans (div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) hr (by linarith)),
      hB.1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hc₀) (sq_nonneg _)),
      hB.2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hc₀) hr.le)⟩

end GPFilament

end
