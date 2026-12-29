/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.ForcedEnergyCalculus
import GPFilament.Linear.PositiveFormStatic
import GPFilament.Linear.EnergyPartsDensity
import GPFilament.Linear.MovingCalculus
import GPFilament.Linear.ProjectionsAuxiliary
import GPFilament.Linear.LiftRate

/-! # The forced differential inequality for the corrected energy -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped InnerProductSpace

namespace GPFilament

open ForcedEnergy

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 650000 in
/-- The forced energy estimate from the lift coefficient rate bounds. -/
theorem forced_energy_from_lift_rate {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ)
    (hLift : LiftRateBounds w K P) :
    ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ g > 0, ∃ C > 0, ∃ ε₀ > 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {F Φ : ℝ³ → ℝ → ℂ},
      (∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t ∧ ∀ x, B.c * |B.θ x t| ≤ K) → B.d = d → B.ε ≤ ε₀ →
      IsSlabSobolev B.T F → IsSlabSobolev B.T Φ → IsSchrodingerSolution B.c B.T (fun x t ↦ 1 - 2 * ‖B.V x t‖ ^ 2) (fun x t ↦ -B.V x t ^ 2) F Φ →
        let Q : ℝ → ℝ := fun t ↦ B.fullEnergy t g (Φ · t)
        ((∀ x, Φ x 0 = 0) → Q 0 = 0) ∧ ∀ t ∈ Icc 0 B.T, 0 ≤ Q t ∧ B.c ^ 2 * hNorm 1 (Φ · t) ^ 2 ≤ C * Q t ∧
          ∃ Q' : ℝ, HasDerivWithinAt Q Q' (Icc 0 B.T) t ∧ Q' ≤ C * (|Real.log B.ε| * Q t + B.c⁻¹ * √(Q t) * hNorm 1 (F · t)) := by
  let χ (r : ℝ) := max 0 (1-r)
  have hχ : Continuous χ := continuous_const.max (continuous_const.sub continuous_id)
  have hχ₀ (r : ℝ) : 0 ≤ χ r := le_max_left _ _
  have hχ₁ : 0 < χ 0 := by norm_num [χ]
  have hχ₂ (r : ℝ) (hr : 1 ≤ r) : χ r = 0 := max_eq_left (sub_nonpos.mpr hr)
  obtain ⟨dA, hdA, hA⟩ := form_rate_bound hw hχ hχ₀ hχ₁ hχ₂ K P hLift
  obtain ⟨dC, hdC, hC⟩ := positive_form hw hχ hχ₀ hχ₁ hχ₂ K P
  obtain ⟨dJ, hdJ, hJ⟩ := symplectic_energy hw hχ hχ₀ hχ₁ hχ₂ K P
  obtain ⟨eL, heL, hL⟩ := PositiveForm.log_minor zero_lt_one
  obtain ⟨eS, heS, hS⟩ := EnergyParts.small_scales
  refine ⟨min dA (min dC dJ), lt_min hdA (lt_min hdC hdJ), ?_⟩
  intro d hd
  have ⟨hdA', hdC', hdJ'⟩ : d ≤ dA ∧ d ≤ dC ∧ d ≤ dJ := by
    simpa only [le_min_iff] using hd.2
  obtain ⟨A, hA₀, eA, heA, hA⟩ := hA d ⟨hd.1, hdA'⟩
  obtain ⟨g, hg, C, hC₀, eC, heC, hC⟩ := hC d ⟨hd.1, hdC'⟩
  obtain ⟨J₀, eJ, heJ, hJ⟩ := hJ d ⟨hd.1, hdJ'⟩
  let J := max 0 J₀
  have hJ₀ : 0 ≤ J := le_max_left _ _
  let R := C*(A+g*J+2*g*√C)
  let S := 2*C+g*J*√C+2*g*√C
  let M := C+R+S
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hS₀ : 0 ≤ S := by dsimp only [S]; positivity
  refine ⟨g, hg, M, by dsimp only [M]; positivity, min (min eA eC) (min eJ (min eL eS)),
    lt_min (lt_min heA heC) (lt_min heJ (lt_min heL heS)), ?_⟩
  intro B μ F Φ H hBd he hF hΦ hEq
  have ⟨⟨heA', heC'⟩, heJ', heL', heS'⟩ :
      (B.ε ≤ eA ∧ B.ε ≤ eC) ∧ B.ε ≤ eJ ∧ B.ε ≤ eL ∧ B.ε ≤ eS := by
    simpa only [le_min_iff] using he
  refine ⟨?_, ?_⟩
  · intro hzero
    change B.fullEnergy 0 g (Φ · 0) = 0
    rw [show (Φ · 0) = 0 from funext hzero, fullEnergy_zero]
  intro t ht
  obtain ⟨Ht, hθ⟩ := H t ht
  have hε := Ht.scales.2.2.2.1
  have hT := Ht.scales.2.2.1
  have ⟨_, hlog, _, hεL⟩ := hL hε heL'
  have ⟨hc, hc₁, _, _⟩ := hS hε heS'
  change 0 < B.c at hc
  change B.c ≤ 1 at hc₁
  have hcl : B.c * |Real.log B.ε| ≤ 1 := by
    change B.ε^2 * |Real.log B.ε| * |Real.log B.ε| ≤ 1
    rw [show B.ε^2 * |Real.log B.ε| * |Real.log B.ε| = (B.ε*|Real.log B.ε|)^2 by ring]
    simpa only [one_pow] using pow_le_pow_left₀ (by positivity) hεL 2
  have hh := Moving.slab_smooth_slice hT hΦ ht
  have hf := Moving.slab_smooth_slice hT hF ht
  have ⟨hpos, hn, _, hp⟩ := hC Ht hθ hBd heC' hh
  have hRate := hA (fun s hs ↦ (H s hs).1) hBd heA' hlog hc₁ t ht hh
  obtain ⟨D, hD, hDb⟩ := hJ (fun s hs ↦ (H s hs).1) hBd heJ' hF hΦ hEq t ht
  have hDb' := hDb.trans (mul_le_mul_of_nonneg_right (le_max_right 0 J₀) (by
    have Hs := Ht.toIsRateBackground.toIsStaticBackground
    have hE := Regional.transverseEnergy_nonneg Hs (fun x ↦ Φ x t - B.lift t (B.coreCoeff t w χ (Φ · t)) x)
    have hN := Regional.longForm_nonneg Hs (Φ · t)
    have hB := Projections.coeffSq_nonneg hε.le Ht.scales.1.le (B.coreCoeff t w χ (Φ · t))
    have hb := Projections.coeffSq_nonneg hε.le Ht.scales.1.le (B.symplecticCoeff t (Φ · t))
    positivity))
  let Q := B.fullEnergy t g (Φ · t)
  have hQ : 0 ≤ Q := nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ B.c^2 * hNorm 1 (Φ · t)^2).trans hn) hC₀
  have hDeriv := fullEnergy_deriv (g := g) Ht ht hc hF hΦ hEq hD
  have hb := derivative_le Ht hc hc₁ hlog hcl hC₀ hA₀ hJ₀ hg hh hf hpos hn hp hRate hDb'
  have hCM : C ≤ M := by dsimp only [M]; linarith only [hR, hS₀]
  have hRM : R ≤ M := by dsimp only [M]; linarith only [hC₀, hS₀]
  have hSM : S ≤ M := by dsimp only [M]; linarith only [hC₀, hR]
  refine ⟨hQ, hn.trans (mul_le_mul_of_nonneg_right hCM hQ), ⟨_, hDeriv, hb.trans ?_⟩⟩
  change R * (|Real.log B.ε| * Q) + S * (B.c⁻¹ * √Q * hNorm 1 (F · t)) ≤
    M * (|Real.log B.ε| * Q + B.c⁻¹ * √Q * hNorm 1 (F · t))
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right hRM (mul_nonneg (abs_nonneg _) hQ))
    (mul_le_mul_of_nonneg_right hSM (mul_nonneg
      (mul_nonneg (inv_nonneg.mpr hc.le) (Real.sqrt_nonneg Q)) (Sobolev.hNorm_nonneg 1 (F · t))))

/-- L16 (`linear-eq-Qintroderivative`): along the linearised equation the full energy grows at most at the rate `|log ε|`, up to one pairing with the forcing. -/
theorem forced_energy {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ g > 0, ∃ C > 0, ∃ ε₀ > 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {F Φ : ℝ³ → ℝ → ℂ},
      (∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t ∧ ∀ x, B.c * |B.θ x t| ≤ K) → B.d = d → B.ε ≤ ε₀ →
      IsSlabSobolev B.T F → IsSlabSobolev B.T Φ → IsSchrodingerSolution B.c B.T (fun x t ↦ 1 - 2 * ‖B.V x t‖ ^ 2) (fun x t ↦ -B.V x t ^ 2) F Φ →
        let Q : ℝ → ℝ := fun t ↦ B.fullEnergy t g (Φ · t)
        ((∀ x, Φ x 0 = 0) → Q 0 = 0) ∧ ∀ t ∈ Icc 0 B.T, 0 ≤ Q t ∧ B.c ^ 2 * hNorm 1 (Φ · t) ^ 2 ≤ C * Q t ∧
          ∃ Q' : ℝ, HasDerivWithinAt Q Q' (Icc 0 B.T) t ∧ Q' ≤ C * (|Real.log B.ε| * Q t + B.c⁻¹ * √(Q t) * hNorm 1 (F · t)) :=
  forced_energy_from_lift_rate hw K P (lift_rate hw K P)

end GPFilament
