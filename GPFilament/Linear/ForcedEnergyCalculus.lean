/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.ForcedEnergyRate
public import GPFilament.Linear.SymplecticEnergy
import GPFilament.Linear.Moving
import GPFilament.Linear.EnergyPartsNorm
import GPFilament.Linear.ProjectionsAuxiliary

/-! # The time derivative of the corrected energy and its forcings -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped InnerProductSpace Matrix

namespace GPFilament.ForcedEnergy

open EnergyParts

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem fullEnergy_zero (B : FilamentData) (t g : ℝ) : B.fullEnergy t g 0 = 0 := by
  have hb : B.symplecticCoeff t 0 = 0 := by
    funext s
    have hm : B.symplecticMoment t 0 s = 0 := by
      ext i
      simp [FilamentData.symplecticMoment]
    simp [FilamentData.symplecticCoeff, hm]
  simp [FilamentData.fullEnergy, movingForm, movingDensity, hb, FilamentData.coeffSq]

theorem fullEnergy_deriv {w K P B μ t g D} (H : IsLiftBackground w K P B μ t)
    (ht : t ∈ Icc 0 B.T) (hc : 0 < B.c) {F Φ : ℝ³ → ℝ → ℂ}
    (hF : IsSlabSobolev B.T F) (hΦ : IsSlabSobolev B.T Φ)
    (heq : IsSchrodingerSolution B.c B.T (fun x t ↦ 1 - 2 * ‖B.V x t‖ ^ 2)
      (fun x t ↦ -B.V x t ^ 2) F Φ)
    (hD : HasDerivWithinAt (fun s ↦ B.coeffSq (B.symplecticCoeff s (Φ · s))) D (Icc 0 B.T) t) :
    let b := movingForm B.c (B.V · t) (B.Y · t) (B.θ · t) (Φ · t)
    HasDerivWithinAt (fun s ↦ B.fullEnergy s g (Φ · s))
      (formRate B.c B.T B.V B.Y B.θ t (Φ · t) - 2/B.c * b (fun x ↦ Complex.I * F x t)
        + g*B.c*D + 2*g*B.c*(b (fun x ↦ Complex.I * Φ x t) +
          ∫ x, ⟪F x t, Complex.I * Φ x t⟫_ℝ)) (Icc 0 B.T) t := by
  dsimp only
  obtain ⟨hb, hm⟩ := moving_energy hc H.scales.2.2.1 H.data hF hΦ heq ht
  have h := (hb.add (hD.const_mul (g*B.c))).add (hm.const_mul (g*B.c^2))
  convert h using 1
  · rfl
  · field_simp [hc.ne']

/-- Convert the positive form estimate and the separate rates into a scalar differential bound. -/
theorem derivative_le {w K P B μ t χ C A J g D : _}
    (H : IsLiftBackground w K P B μ t) (hc : 0 < B.c) (hc₁ : B.c ≤ 1)
    (hlog : 1 ≤ |Real.log B.ε|) (hcl : B.c * |Real.log B.ε| ≤ 1)
    (hC : 0 < C) (hA : 0 ≤ A) (hJ : 0 ≤ J) (hg : 0 < g)
    {h f : ℝ³ → ℂ} (hh : IsSobolevSmooth h) (hf : IsSobolevSmooth f)
    (hpos : controlled B t w χ h ≤ C * B.fullEnergy t g h)
    (hnorm : B.c ^ 2 * hNorm 1 h ^ 2 ≤ C * B.fullEnergy t g h)
    (hpolar : ∀ {k : ℝ³ → ℂ}, IsSobolevSmooth k →
      |movingForm B.c (B.V · t) (B.Y · t) (B.θ · t) h k| ≤ C * √(B.fullEnergy t g h) * hNorm 1 k)
    (hrate : |formRate B.c B.T B.V B.Y B.θ t h| ≤ A * (|Real.log B.ε| * controlled B t w χ h))
    (hD : B.c * |D| ≤ J * (|Real.log B.ε| *
        (B.transverseEnergy t w (fun x ↦ h x - B.lift t (B.coreCoeff t w χ h) x) + B.longForm t h +
          B.c * (B.coeffSq (B.coreCoeff t w χ h) + B.coeffSq (B.symplecticCoeff t h))) +
          √(|Real.log B.ε| * B.coeffSq (B.symplecticCoeff t h)) * √(mass f))) :
    let Q := B.fullEnergy t g h
    let b := movingForm B.c (B.V · t) (B.Y · t) (B.θ · t) h
    let R := C*(A+g*J+2*g*√C)
    let S := 2*C+g*J*√C+2*g*√C
    formRate B.c B.T B.V B.Y B.θ t h - 2/B.c * b (fun x ↦ Complex.I * f x)
        + g*B.c*D + 2*g*B.c*(b (fun x ↦ Complex.I * h x) +
          ∫ x, ⟪f x, Complex.I * h x⟫_ℝ) ≤
      R * (|Real.log B.ε| * Q) + S * (B.c⁻¹ * √Q * hNorm 1 f) := by
  let c := B.c
  let L := |Real.log B.ε|
  let Q := B.fullEnergy t g h
  let X := controlled B t w χ h
  let b := movingForm B.c (B.V · t) (B.Y · t) (B.θ · t) h
  let a := B.symplecticCoeff t h
  let β := B.coreCoeff t w χ h
  let E := B.transverseEnergy t w (fun x ↦ h x - B.lift t β x)
  let N := B.longForm t h
  change _ ≤ (C*(A+g*J+2*g*√C))*(L*Q) + (2*C+g*J*√C+2*g*√C)*(c⁻¹ * √Q * hNorm 1 f)
  change X ≤ C*Q at hpos
  change c^2 * hNorm 1 h^2 ≤ C*Q at hnorm
  have hQ : 0 ≤ Q := nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ c^2 * hNorm 1 h^2).trans hnorm) hC
  have hL : 0 ≤ L := abs_nonneg _
  have hhN := Sobolev.hNorm_nonneg 1 h
  have hfN := Sobolev.hNorm_nonneg 1 f
  have hN : c*hNorm 1 h ≤ √C*√Q := by
    have hs := Real.sqrt_le_sqrt hnorm
    rwa [← mul_pow, Real.sqrt_sq (mul_nonneg hc.le hhN),
      Real.sqrt_mul hC.le] at hs
  have hM : c*√(mass h) ≤ √C*√Q :=
    (mul_le_mul_of_nonneg_left (sqrt_mass_le_hNorm h) hc.le).trans hN
  have hci : 1 ≤ c⁻¹ := by
    rwa [← one_div, le_div_iff₀ hc, one_mul]
  have hF : √Q*hNorm 1 f ≤ c⁻¹*√Q*hNorm 1 f := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hci (Real.sqrt_nonneg Q)) hfN
  have ha : 0 ≤ B.coeffSq a := Projections.coeffSq_nonneg H.scales.2.2.2.1.le H.scales.1.le a
  have hβ : 0 ≤ B.coeffSq β := Projections.coeffSq_nonneg H.scales.2.2.2.1.le H.scales.1.le β
  have hE : 0 ≤ E := Regional.transverseEnergy_nonneg H.toIsRateBackground.toIsStaticBackground _
  have hN₀ : 0 ≤ N := Regional.longForm_nonneg H.toIsRateBackground.toIsStaticBackground h
  have hX : c*B.coeffSq a ≤ X := by
    change c*B.coeffSq a ≤ E + N + c*(B.coeffSq β+B.coeffSq a) + c^2*mass h
    linarith only [hE,hN₀,mul_nonneg hc.le hβ,(by positivity : 0 ≤ c^2*mass h)]
  have ha' : √(L*B.coeffSq a) ≤ c⁻¹*(√C*√Q) := by
    have hsq : c^2*(L*B.coeffSq a) ≤ C*Q := calc
      _ = (c*L)*(c*B.coeffSq a) := by ring
      _ ≤ c*B.coeffSq a := mul_le_of_le_one_left (mul_nonneg hc.le ha) hcl
      _ ≤ _ := hX.trans hpos
    have hs := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, Real.sqrt_mul hC.le] at hs
    rw [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
    exact hs
  have hR : formRate B.c B.T B.V B.Y B.θ t h ≤ A * (L * (C*Q)) :=
    (le_abs_self _).trans (hrate.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hpos hL) hA))
  have hBf : - (2/c * b (fun x ↦ Complex.I * f x)) ≤ 2/c*(C*√Q*hNorm 1 f) := by
    have hb := hpolar (sobolev_I_mul hf)
    rw [hNorm_I_mul hf] at hb
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hb) (by positivity)
  have hDh : E + N + c*(B.coeffSq β + B.coeffSq a) ≤ C*Q := by
    apply le_trans _ hpos
    change _ ≤ E + N + c*(B.coeffSq β + B.coeffSq a) + c^2*mass h
    exact le_add_of_nonneg_right (by positivity)
  have hD' : g*c*D ≤ g*J*(L*(C*Q) + c⁻¹*(√C*√Q)*hNorm 1 f) := calc
    _ ≤ g*(c*|D|) := by rw [mul_assoc]; gcongr; exact le_abs_self D
    _ ≤ g*(J*(L*(E+N+c*(B.coeffSq β+B.coeffSq a)) + √(L*B.coeffSq a)*√(mass f))) :=
      mul_le_mul_of_nonneg_left hD hg.le
    _ ≤ g*(J*(L*(C*Q) + c⁻¹*(√C*√Q)*hNorm 1 f)) := by
      gcongr
      exact sqrt_mass_le_hNorm f
    _ = _ := by ring
  have hBh : c*b (fun x ↦ Complex.I * h x) ≤ C*√C*Q := by
    have hb := hpolar (sobolev_I_mul hh)
    rw [hNorm_I_mul hh] at hb
    calc
      _ ≤ c*(C*√Q*hNorm 1 h) := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hb) hc.le
      _ = C*√Q*(c*hNorm 1 h) := by ring
      _ ≤ C*√Q*(√C*√Q) := mul_le_mul_of_nonneg_left hN (by positivity)
      _ = _ := by linear_combination C*√C * Real.sq_sqrt hQ
  have hP : c*(∫ x, ⟪f x, Complex.I * h x⟫_ℝ) ≤ √C*(c⁻¹*√Q*hNorm 1 f) := calc
    _ ≤ c*(√(mass f)*√(mass h)) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (forcing_pair_le hh hf)) hc.le
    _ = (c*√(mass h))*√(mass f) := by ring
    _ ≤ (√C*√Q)*hNorm 1 f := mul_le_mul hM (sqrt_mass_le_hNorm f) (Real.sqrt_nonneg _) (by positivity)
    _ = √C*(√Q*hNorm 1 f) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hF (Real.sqrt_nonneg _)
  have hLast : 2*g*c*(b (fun x ↦ Complex.I * h x) + ∫ x, ⟪f x, Complex.I * h x⟫_ℝ) ≤
      2*g*(C*√C*(L*Q) + √C*(c⁻¹*√Q*hNorm 1 f)) := by
    calc
      _ = 2*g*(c*b (fun x ↦ Complex.I * h x) + c*(∫ x, ⟪f x, Complex.I * h x⟫_ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add (hBh.trans (mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_left hQ hlog) (by positivity))) hP) (by positivity)
  change formRate B.c B.T B.V B.Y B.θ t h - 2/c * b (fun x ↦ Complex.I * f x) +
    g*c*D + _ ≤ _
  rw [sub_eq_add_neg]
  refine (add_le_add (add_le_add (add_le_add hR hBf) hD') hLast).trans_eq ?_
  rw [div_eq_mul_inv]
  ring

end GPFilament.ForcedEnergy
