/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateJacobiResidualMass
public import GPFilament.Linear.LiftRateBudget
import GPFilament.Linear.SymplecticEnergyBounds
import GPFilament.Linear.EnergyPartsNorm
import GPFilament.Linear.LiftTime
import GPFilament.Linear.LiftEnergyMass
import GPFilament.Linear.LiftRateSlab
public import GPFilament.Linear.LiftRateIdentities
import GPFilament.Linear.LiftGramArea
import GPFilament.Linear.RegionalComparison
import GPFilament.Linear.RegionalAuxiliary
import GPFilament.Linear.ProjectionsAuxiliary

/-! # The mixed and diagonal Jacobi pairings contributed by the residual -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Function Filter
open scoped ContDiff InnerProductSpace

namespace GPFilament.LiftRate

open Moving
open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- A sufficiently small squared mass pays for pairing against a field in the auxiliary energy. -/
theorem residual_dual_budget {w K B t} (H : IsStaticBackground w K B t)
    {f u : ℝ³ → ℂ} (hf : MemLp f 2 volume) (hu : IsSobolevSmooth u)
    (a : ℝ → ℝ²) {D : ℝ} (hD : 0 ≤ D)
    (he : B.ε ≤ 1) (hlog : 1 ≤ |Real.log B.ε|)
    (hm : ∫ x, ‖f x‖^2 ≤ D^2*B.ε^14*B.coeffSq a) :
    |∫ x, ⟪f x,u x⟫_ℝ| ≤ D*(B.auxEnergy t w u+energy B a) := by
  have he₀ := H.scales.2.2.2.1
  have hA := Projections.coeffSq_nonneg he₀.le H.scales.1.le a
  have hc : B.ε^2 ≤ B.c := by unfold FilamentData.c; exact le_mul_of_one_le_right (sq_nonneg _) hlog
  have hc₀ := (sq_nonneg _).trans hc
  have hU := Regional.auxEnergy_nonneg H u
  have hP : B.ε^2*B.coeffSq a ≤ energy B a := by
    have hb := Projections.coeffSq_nonneg he₀.le H.scales.1.le (fun s ↦ B.ε • deriv a s)
    have h := (mul_le_mul_of_nonneg_right hc hA).trans
      (show _ ≤ B.coeffSq (fun s ↦ B.ε • deriv a s)+B.c*B.coeffSq a by linarith)
    exact h.trans (le_mul_of_one_le_left (add_nonneg hb (mul_nonneg hc₀ hA)) hlog)
  have hS : √(∫ x, ‖f x‖^2) ≤ D*(B.ε^7)*√(B.coeffSq a) := by
    have h := Real.sqrt_le_sqrt hm
    simpa only [Real.sqrt_mul (sq_nonneg D),Real.sqrt_sq hD,
      show B.ε^14 = (B.ε^7)^2 by ring,Real.sqrt_mul (sq_nonneg (B.ε^7)),
      Real.sqrt_sq (pow_nonneg he₀.le 7),mul_assoc] using h
  have hC : B.ε^7 ≤ B.c*B.ε := (pow_le_pow_of_le_one he₀.le he (show 3 ≤ (7:ℕ) by decide)).trans
    ((le_of_eq (by ring : B.ε^3 = B.ε^2*B.ε)).trans (mul_le_mul_of_nonneg_right hc he₀.le))
  have haux := EnergyParts.scaled_sqrt_mass_le_aux H hc₀ u
  have hX : B.ε*√(B.coeffSq a)*√(B.auxEnergy t w u) ≤ B.auxEnergy t w u+energy B a := by
    nlinarith only [sq_nonneg (B.ε*√(B.coeffSq a)-√(B.auxEnergy t w u)),
      Real.sq_sqrt hA,Real.sq_sqrt hU,hP,hU]
  calc
    _ ≤ √(∫ x, ‖f x‖^2)*√(∫ x, ‖u x‖^2) := SymplecticEnergy.integral_inner_le_sqrt hf (l2 hu)
    _ ≤ (D*(B.ε^7)*√(B.coeffSq a))*√(∫ x, ‖u x‖^2) := mul_le_mul_of_nonneg_right hS (Real.sqrt_nonneg _)
    _ ≤ (D*(B.c*B.ε)*√(B.coeffSq a))*√(∫ x, ‖u x‖^2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC hD)
        (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    _ = D*(B.ε*√(B.coeffSq a)*(B.c*√(∫ x, ‖u x‖^2))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left haux (by positivity)).trans hX) hD

/-- The diagonal residual reserve pays for the logarithmic mass of a translation lift. -/
theorem residual_diagonal_budget {w K B t} (H : IsStaticBackground w K B t)
    {f g : ℝ³ → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (a : ℝ → ℝ²) {D A : ℝ} (hD : 0 ≤ D) (hA : 0 ≤ A)
    (he : B.ε ≤ 1) (hlog : 1 ≤ |Real.log B.ε|)
    (hm : ∫ x, ‖f x‖^2 ≤ D^2*B.ε^14*B.coeffSq a)
    (hm' : ∫ x, ‖g x‖^2 ≤ A^2 * |Real.log B.ε| * B.coeffSq a) :
    |∫ x, ⟪f x,g x⟫_ℝ| ≤ (D*A)*energy B a := by
  have he₀ := H.scales.2.2.2.1
  have hA₀ := Projections.coeffSq_nonneg he₀.le H.scales.1.le a
  have hD₀ := Projections.coeffSq_nonneg he₀.le H.scales.1.le (fun s ↦ B.ε • deriv a s)
  let ell := |Real.log B.ε|
  have hc : B.ε^2 ≤ B.c := le_mul_of_one_le_right (sq_nonneg _) hlog
  have hS : √(∫ x, ‖f x‖^2) ≤ D*(B.ε^7)*√(B.coeffSq a) := by
    simpa only [Real.sqrt_mul (sq_nonneg D),Real.sqrt_sq hD,
      show B.ε^14 = (B.ε^7)^2 by ring,Real.sqrt_mul (sq_nonneg (B.ε^7)),
      Real.sqrt_sq (pow_nonneg he₀.le 7),mul_assoc] using Real.sqrt_le_sqrt hm
  have hS' : √(∫ x, ‖g x‖^2) ≤ A*√ell*√(B.coeffSq a) := by
    simpa only [Real.sqrt_mul (sq_nonneg A),Real.sqrt_sq hA,Real.sqrt_mul (abs_nonneg _),mul_assoc] using
      Real.sqrt_le_sqrt hm'
  have hL : √ell ≤ ell := by
    have h := Real.sq_sqrt (abs_nonneg (Real.log B.ε))
    have h' : 1 ≤ √ell := (Real.sqrt_le_sqrt hlog).trans_eq' Real.sqrt_one
    nlinarith only [h,mul_nonneg (Real.sqrt_nonneg ell) (sub_nonneg.mpr h')]
  have hP : B.ε^7 ≤ B.c := (pow_le_pow_of_le_one he₀.le he (show 2 ≤ (7:ℕ) by decide)).trans hc
  calc
    _ ≤ √(∫ x, ‖f x‖^2)*√(∫ x, ‖g x‖^2) := SymplecticEnergy.integral_inner_le_sqrt hf hg
    _ ≤ (D*(B.ε^7)*√(B.coeffSq a))*(A*√ell*√(B.coeffSq a)) :=
      mul_le_mul hS hS' (Real.sqrt_nonneg _) (by positivity)
    _ = (D*A)*((B.ε^7)*√ell*B.coeffSq a) := by
      conv_rhs => rw [← Real.sq_sqrt hA₀]
      ring
    _ ≤ (D*A)*(B.c*ell*B.coeffSq a) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul hP hL (Real.sqrt_nonneg _) ((sq_nonneg _).trans hc)) hA₀) (by positivity)
    _ ≤ _ := by
      unfold energy
      have hh := mul_nonneg (mul_nonneg (mul_nonneg hD hA) (abs_nonneg (Real.log B.ε))) hD₀
      unfold ell
      linarith only [hh]

set_option maxHeartbeats 850000 in
theorem residual_rate_pairings {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ C ≥ 0, ∃ ε₀ > 0,
      ∀ {B μ} (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (_ht : t ∈ Icc 0 B.T),
        B.d = d → B.ε ≤ ε₀ → ∀ {a : ℝ → ℝ²}, ContDiff ℝ ∞ a → Periodic a B.L →
        let R := residualSource B a
        let DR := fun x ↦ movingDeriv B.T B.Y B.θ R x t
        |∫ x, ⟪DR x,B.lift t a x⟫_ℝ| ≤ C*energy B a ∧
          |∫ x, ⟪R x t,timeLift B a x t⟫_ℝ| ≤ C*energy B a ∧
          ∀ {u : ℝ³ → ℂ}, IsSobolevSmooth u → |∫ x, ⟪DR x,u x⟫_ℝ| ≤ C*(B.auxEnergy t w u+energy B a) := by
  obtain ⟨ds,hds,hZ⟩ := lift_time hw K P
  obtain ⟨A,hL⟩ := lift_mass hw K P
  obtain ⟨e,he,hsmall⟩ := Regional.eventually_log_small (M := max K 0) (η := 1)
    (p := 1) (q := 0) zero_lt_one zero_lt_one
  refine ⟨min 1 ds,lt_min zero_lt_one hds,?_⟩
  intro d hd
  obtain ⟨T,et,het,hZT⟩ := hZ d ⟨hd.1,hd.2.trans (min_le_right _ _)⟩
  obtain ⟨el,hel,hLA⟩ := hL d ⟨hd.1,hd.2.trans (min_le_left _ _)⟩
  let k := max 0 K
  let D := √(24*Real.pi*k)*(6+77*k)
  let M := 1+√(max 0 A)+√(max 0 T)
  let C := D*M
  have hD : 0 ≤ D := by unfold D k; positivity
  have hM : 1 ≤ M := by unfold M; linarith [Real.sqrt_nonneg (max 0 A),Real.sqrt_nonneg (max 0 T)]
  let e₀ := min et (min el (min e (min 1 (Real.exp (-1)))))
  refine ⟨C,by unfold C; positivity [zero_le_one.trans hM],e₀,
    lt_min het (lt_min hel (lt_min he (lt_min zero_lt_one (Real.exp_pos _)))),?_⟩
  intro B μ H t ht hBd he' a ha hp R DR
  have Ht := H t ht
  have Hs := Ht.toIsRateBackground.toIsStaticBackground
  have he₀ := Ht.scales.2.2.2.1
  have hT := Ht.toIsMovingTube.positive.2.1
  have hK := gram_background_K Ht
  have hk : k = K := max_eq_right (zero_le_one.trans hK)
  have hε₁ : B.ε ≤ 1 := he'.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hlog : 1 ≤ |Real.log B.ε| := by
    have h := Real.log_le_log he₀ (he'.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))))
    rw [Real.log_exp] at h
    exact (by linarith : 1 ≤ -Real.log B.ε).trans (neg_le_abs _)
  have hs : K*B.ε*|Real.log B.ε| ≤ 1 := by
    have h := hsmall he₀ (he'.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    rw [Real.rpow_one,Real.rpow_zero,mul_one,max_eq_left (zero_le_one.trans hK)] at h
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)).trans h
  have hA₀ := Projections.coeffSq_nonneg he₀.le Ht.scales.1.le a
  have hM' (q : ℝ) (hq : q = A ∨ q = T) : q ≤ M^2 := by
    have h (x z : ℝ) : max 0 x ≤ (1+√(max 0 x)+√(max 0 z))^2 := by
      nlinarith only [Real.sq_sqrt (le_max_left 0 x),Real.sqrt_nonneg (max 0 x),Real.sqrt_nonneg (max 0 z),
        sq_nonneg (√(max 0 z)),mul_nonneg (Real.sqrt_nonneg (max 0 x)) (Real.sqrt_nonneg (max 0 z))]
    rcases hq with hq | hq
    · rw [hq]
      exact (le_max_right 0 A).trans (h A T)
    · rw [hq]
      exact (le_max_right 0 T).trans ((h T A).trans_eq (by unfold M; ring))
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hDC₀ : 24*Real.pi*K ≤ D^2 := by
    unfold D
    rw [hk,mul_pow,Real.sq_sqrt (by positivity)]
    exact le_mul_of_one_le_right (by positivity) (by nlinarith only [hK,sq_nonneg (77*K)])
  have hDC₁ : 24*Real.pi*K*(5+77*K)^2 ≤ D^2 := by
    unfold D
    rw [hk,mul_pow,Real.sq_sqrt (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by positivity)
  have hmass := residualSource_mass_bounds H ht ha hp (hBd.trans_le (hd.2.trans (min_le_left _ _))) hε₁ hlog hs
  have hmass₀ := hmass.1.trans ((mul_le_mul_of_nonneg_right (mul_le_mul hDC₀
    (pow_le_pow_of_le_one he₀.le hε₁ (show 14 ≤ (18:ℕ) by decide)) (by positivity) (sq_nonneg _)) hA₀))
  have hmass₁ := hmass.2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hDC₁ (pow_nonneg he₀.le 14)) hA₀)
  have hz := hZT Ht hBd (he'.trans (min_le_left _ _)) ha hp
  have hl := hLA Ht hBd (he'.trans ((min_le_right _ _).trans (min_le_left _ _))) ha hp
  have hZR := hz.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hM' T (.inr rfl)) (abs_nonneg _)) hA₀)
  have hLR := hl.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hM' A (.inl rfl)) (abs_nonneg _)) hA₀)
  have hRs := residualSource_slab Ht ha hp
  have hR₂ := l2 (slab_smooth_slice hT hRs ht)
  have hD₂ := l2 (slab_smooth_slice hT (movingDeriv_sobolev hT Ht.data hRs) ht)
  have hl₂ := l2 (slab_smooth_slice hT (lift_slab Ht ha hp) ht)
  refine ⟨residual_diagonal_budget Hs hD₂ hl₂ a hD hM₀ hε₁ hlog hmass₁ hLR,
    residual_diagonal_budget Hs hR₂ (l2 hz.1) a hD hM₀ hε₁ hlog hmass₀ hZR,?_⟩
  intro u hu
  exact (residual_dual_budget Hs hD₂ hu a hD hε₁ hlog hmass₁).trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hD hM) (add_nonneg
      (Regional.auxEnergy_nonneg Hs u) (energy_nonneg Hs a)))

end GPFilament.LiftRate

end
