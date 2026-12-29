/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftStaticLongitudinal
import GPFilament.Linear.RegionalAuxiliary
import GPFilament.Linear.RegionalAdmissible
import GPFilament.Linear.RegionalComparison
import GPFilament.Linear.ProjectionsAuxiliary
import all GPFilament.Linear.LiftIdentities

/-! # The energy budget for the form tested against a material lift -/

@[expose] public noncomputable section

open Set
open scoped ContDiff

namespace GPFilament.LiftRate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem longPairing_young {w K B t} (H : IsStaticBackground w K B t)
    {m : ℝ} (hm : 0 < m) (hV : ∀ x, B.r₁ ≤ B.dist t x → m ≤ ‖B.V x t‖)
    {h u : ℝ³ → ℂ} (hh : ContDiff ℝ ∞ h) (hu : ContDiff ℝ ∞ u) :
    |B.longPairing t h u| ≤ 2 * (B.longForm t h + B.longForm t u) := by
  have hp := Regional.longForm_nonneg H (h+u)
  have hn := Regional.longForm_nonneg H (h-u)
  have hh₀ := Regional.longForm_nonneg H h
  have hu₀ := Regional.longForm_nonneg H u
  have hb := Regional.longForm_add_sub H hm hV hh hu
  unfold FilamentData.longPairing
  change |(B.longForm t (h+u) - B.longForm t h - B.longForm t u) / 2| ≤ _
  exact abs_le.mpr ⟨by linarith only [hp,hh₀,hu₀],by linarith only [hb,hn,hh₀,hu₀]⟩

theorem transverse_far_le_aux {w K B t} (H : IsStaticBackground w K B t)
    {m : ℝ} (hm : 0 < m) (hV : ∀ x, B.r₁ ≤ B.dist t x → m ≤ ‖B.V x t‖)
    {u : ℝ³ → ℂ} (hu : ContDiff ℝ ∞ u) :
    B.transverseEnergy t w u + B.farForm t u ≤ B.auxEnergy t w u := by
  have hfar := Regional.farForm_le_longForm H hm hV hu
  unfold FilamentData.auxEnergy
  exact (add_le_add_right hfar _).trans
    (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)))

theorem long_le_aux {w K B t} (H : IsStaticBackground w K B t) (u : ℝ³ → ℂ) :
    B.longForm t u ≤ B.auxEnergy t w u := by
  unfold FilamentData.auxEnergy
  exact (le_add_of_nonneg_left (Regional.transverseEnergy_nonneg H u)).trans
    (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)))

/-- The basis scale for the coefficient and its first longitudinal derivative. -/
def energy (B : FilamentData) (a : ℝ → ℝ²) : ℝ :=
  |Real.log B.ε| * (B.coeffSq (fun s ↦ B.ε • deriv a s) + B.c * B.coeffSq a)

theorem energy_nonneg {w K B t} (H : IsStaticBackground w K B t) (a : ℝ → ℝ²) :
    0 ≤ energy B a := by
  have ha := Projections.coeffSq_nonneg H.scales.2.2.2.1.le H.scales.1.le a
  have hd := Projections.coeffSq_nonneg H.scales.2.2.2.1.le H.scales.1.le
    (fun s ↦ B.ε • deriv a s)
  unfold energy FilamentData.c
  positivity

theorem mixed_pairing_young {w K B t} (H : IsStaticBackground w K B t)
    {m C : ℝ} (hm : 0 < m) (hV : ∀ x, B.r₁ ≤ B.dist t x → m ≤ ‖B.V x t‖)
    (hC : 0 ≤ C) (hlog : 1 ≤ |Real.log B.ε|) (a : ℝ → ℝ²) {u : ℝ³ → ℂ}
    (hu : ContDiff ℝ ∞ u) :
    C*B.ε*√(B.coeffSq a)*√(B.transverseEnergy t w u + B.farForm t u) ≤
      C*(B.auxEnergy t w u+energy B a) := by
  let A := √(B.coeffSq a)
  let U := B.auxEnergy t w u
  let E := energy B a
  have he := H.scales.2.2.2.1
  have hA := Projections.coeffSq_nonneg he.le H.scales.1.le a
  have hU : 0 ≤ U := Regional.auxEnergy_nonneg H u
  have hs : (B.ε*A)^2 ≤ E := by
    rw [mul_pow,Real.sq_sqrt hA]
    have hc : B.ε^2 ≤ B.c := by
      unfold FilamentData.c
      exact le_mul_of_one_le_right (sq_nonneg _) hlog
    have hda := Projections.coeffSq_nonneg he.le H.scales.1.le (fun s ↦ B.ε • deriv a s)
    have h := (mul_le_mul_of_nonneg_right hc hA).trans (le_add_of_nonneg_left hda)
    unfold E energy
    exact h.trans (le_mul_of_one_le_left ((mul_nonneg (sq_nonneg B.ε) hA).trans h) hlog)
  have hr : B.ε*A*√U ≤ U+E := by
    nlinarith only [sq_nonneg (B.ε*A-√U),Real.sq_sqrt hU,hs,hU,energy_nonneg H a]
  calc
    _ ≤ C*B.ε*A*√U := mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (transverse_far_le_aux H hm hV hu)) (by unfold A; positivity)
    _ = C*(B.ε*A*√U) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hr hC

theorem static_size_sq {e ℓ A A' U : ℝ} (he : 0 ≤ e) (hℓ : 1 ≤ ℓ)
    (hel : e * ℓ ≤ 1) (hU : 0 ≤ U) :
    e * (A + ℓ * A') * √U ≤ U + ℓ * (A' ^ 2 + e ^ 2 * ℓ * A ^ 2) := by
  have hl₀ := zero_le_one.trans hℓ
  have hle : (e * (A + ℓ * A')) ^ 2 ≤ 2 * (ℓ * (A' ^ 2 + e ^ 2 * ℓ * A ^ 2)) := by
    have H₀ := mul_nonneg (sq_nonneg (e*A)) (show 0 ≤ ℓ^2-1 by nlinarith only [sq_nonneg (ℓ-1), hℓ])
    have H₁ : (e*ℓ)^2 ≤ 1 := pow_le_one₀ (mul_nonneg he hl₀) hel
    have H₂ := mul_le_mul_of_nonneg_right H₁ (sq_nonneg A')
    nlinarith only [sq_nonneg (e*A-e*ℓ*A'), H₀, H₂,
      mul_nonneg (sub_nonneg.mpr hℓ) (sq_nonneg A')]
  have hsq := Real.sq_sqrt hU
  nlinarith only [sq_nonneg (e * (A + ℓ * A') - √U), hle, hsq]

theorem static_form_diagonal {w K B t} (H : IsStaticBackground w K B t)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hℓ : 1 ≤ |Real.log B.ε|) (a : ℝ → ℝ²)
    (hLong : B.longForm t (B.lift t a) ≤
      D * |Real.log B.ε| * (B.coeffSq (fun s ↦ B.ε • deriv a s) + B.ε^2 * B.coeffSq a))
    (hStatic : |movingForm B.c (B.V · t) (B.Y · t) (B.θ · t) (B.lift t a) (B.lift t a) -
        B.longForm t (B.lift t a)| ≤
      C * (B.c * √(B.coeffSq a)^2 +
        B.ε * √(B.coeffSq a) * √(B.coeffSq (fun s ↦ B.ε • deriv a s)))) :
    |movingForm B.c (B.V · t) (B.Y · t) (B.θ · t) (B.lift t a) (B.lift t a)| ≤
      (2*C+D)*energy B a := by
  let A := B.coeffSq a
  let D₀ := B.coeffSq (fun s ↦ B.ε • deriv a s)
  let E := energy B a
  let b := movingForm B.c (B.V · t) (B.Y · t) (B.θ · t) (B.lift t a) (B.lift t a)
  let p := B.longForm t (B.lift t a)
  have he := H.scales.2.2.2.1
  have hA := Projections.coeffSq_nonneg he.le H.scales.1.le a
  have hA' := Projections.coeffSq_nonneg he.le H.scales.1.le (fun s ↦ B.ε • deriv a s)
  have hc : B.ε^2 ≤ B.c := le_mul_of_one_le_right (sq_nonneg _) hℓ
  have hc₀ := (sq_nonneg B.ε).trans hc
  have hSmall : D₀+B.c*A ≤ E :=
    le_mul_of_one_le_left (add_nonneg hA' (mul_nonneg hc₀ hA)) hℓ
  have hMixed : B.ε*√A*√D₀ ≤ E := by
    have h := mul_le_mul_of_nonneg_right hc hA
    have ht : B.ε*√A*√D₀ ≤ D₀+B.c*A := by
      nlinarith only [sq_nonneg (B.ε*√A-√D₀),Real.sq_sqrt hA,Real.sq_sqrt hA', h,hA',mul_nonneg hc₀ hA]
    exact ht.trans hSmall
  have hSingle : B.c*A ≤ E := (le_add_of_nonneg_left hA').trans hSmall
  have hL : p ≤ D*E := by
    refine hLong.trans ?_
    exact (by
      unfold E energy
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_right hc hA) _) (abs_nonneg _)) hD)
  have hS : |b-p| ≤ C*(E+E) := by
    refine hStatic.trans ?_
    change C*(B.c*√A^2+B.ε*√A*√D₀) ≤ _
    rw [Real.sq_sqrt hA]
    exact mul_le_mul_of_nonneg_left (add_le_add hSingle hMixed) hC
  calc
    |b| = |(b-p)+p| := by rw [sub_add_cancel]
    _ ≤ |b-p|+p := by
      have hp : 0 ≤ p := Regional.longForm_nonneg H (B.lift t a)
      exact (abs_add_le (b-p) p).trans_eq (by rw [abs_of_nonneg hp])
    _ ≤ (2*C+D)*E := (add_le_add hS hL).trans_eq (by ring)

/-- Add the longitudinal pairing back to the static mixed estimate. -/
theorem static_form_young {w K B t} (H : IsStaticBackground w K B t)
    {m C D : ℝ} (hm : 0 < m) (hV : ∀ x, B.r₁ ≤ B.dist t x → m ≤ ‖B.V x t‖)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hℓ : 1 ≤ |Real.log B.ε|)
    (hεℓ : B.ε * |Real.log B.ε| ≤ 1)
    {a : ℝ → ℝ²} {u : ℝ³ → ℂ} (hh : IsSobolevSmooth (B.lift t a)) (hu : IsSobolevSmooth u)
    (hLong : B.longForm t (B.lift t a) ≤
      D * |Real.log B.ε| * (B.coeffSq (fun s ↦ B.ε • deriv a s) + B.ε^2 * B.coeffSq a))
    (hStatic : |movingForm B.c (B.V · t) (B.Y · t) (B.θ · t) (B.lift t a) u -
          B.longPairing t (B.lift t a) u| ≤
      C * B.ε * (√(B.coeffSq a) + |Real.log B.ε| * √(B.coeffSq (fun s ↦ B.ε • deriv a s))) *
        √(B.transverseEnergy t w u + B.farForm t u)) :
    |movingForm B.c (B.V · t) (B.Y · t) (B.θ · t) (B.lift t a) u| ≤
      (C + 2 * (D+1)) * (B.auxEnergy t w u + energy B a) := by
  let ℓ := |Real.log B.ε|
  let A := √(B.coeffSq a)
  let A' := √(B.coeffSq (fun s ↦ B.ε • deriv a s))
  let U := B.auxEnergy t w u
  let N := B.transverseEnergy t w u + B.farForm t u
  let E := energy B a
  let b := movingForm B.c (B.V · t) (B.Y · t) (B.θ · t) (B.lift t a) u
  let p := B.longPairing t (B.lift t a) u
  have he := H.scales.2.2.2.1.le
  have hA := Projections.coeffSq_nonneg he H.scales.1.le a
  have hA' := Projections.coeffSq_nonneg he H.scales.1.le (fun s ↦ B.ε • deriv a s)
  have hU : 0 ≤ U := Regional.auxEnergy_nonneg H u
  have hE : 0 ≤ E := energy_nonneg H a
  have hN : N ≤ U := transverse_far_le_aux H hm hV hu.1
  have hL : B.longForm t (B.lift t a) ≤ D * E := by
    refine hLong.trans ?_
    have hc : B.ε^2 ≤ B.c := le_mul_of_one_le_right (sq_nonneg _) hℓ
    unfold E energy
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_right hc hA) _) (abs_nonneg _)) hD
  have hS : |b-p| ≤ C * (U+E) := by
    refine hStatic.trans ?_
    change C*B.ε*(A+ℓ*A')*√N ≤ _
    rw [show C*B.ε*(A+ℓ*A')*√N = C*(B.ε*(A+ℓ*A')*√N) by ring]
    apply mul_le_mul_of_nonneg_left _ hC
    refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hN) (by positivity)).trans ?_
    have H₀ := static_size_sq he hℓ hεℓ hU (A := A) (A' := A')
    dsimp only [A,A'] at H₀
    rw [Real.sq_sqrt hA,Real.sq_sqrt hA'] at H₀
    exact H₀
  have hp := (longPairing_young H hm hV hh.1 hu.1).trans
    (mul_le_mul_of_nonneg_left (add_le_add hL (long_le_aux H u)) (by norm_num : (0 : ℝ) ≤ 2))
  change |b| ≤ _
  calc
    _ = |(b-p)+p| := by rw [sub_add_cancel]
    _ ≤ |b-p| + |p| := abs_add_le _ _
    _ ≤ C*(U+E) + 2*(D*E + U) := add_le_add hS hp
    _ ≤ _ := by nlinarith only [mul_nonneg hD hU,hE]

/-- Test the rate of the lift by splitting off the scalar change of length. -/
theorem material_form_young {w K B t} (H : IsStaticBackground w K B t)
    {h Z ζ u : ℝ³ → ℂ} {rate M C D E F : ℝ}
    (hh : IsSobolevSmooth h) (hζ : IsSobolevSmooth ζ) (hu : IsSobolevSmooth u)
    (hZ : Z = fun x ↦ rate • h x + ζ x) (hrate : |rate| ≤ M)
    (hD : 0 ≤ D) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hstatic : |movingForm B.c (B.V · t) (B.Y · t) (B.θ · t) h u| ≤
      C * (B.auxEnergy t w u + E))
    (hsmall : B.auxEnergy t w ζ ≤ F*E)
    (hform : |movingForm B.c (B.V · t) (B.Y · t) (B.θ · t) ζ u| ≤
      D * √(B.auxEnergy t w ζ) * √(B.auxEnergy t w u)) :
    |movingForm B.c (B.V · t) (B.Y · t) (B.θ · t) Z u| ≤
      (M*C+D*√F) * (B.auxEnergy t w u + E) := by
  let b := movingForm B.c (B.V · t) (B.Y · t) (B.θ · t)
  let U := B.auxEnergy t w u
  have hU : 0 ≤ U := Regional.auxEnergy_nonneg H u
  have hrateh := Regional.sobolevSmooth_smul rate hh
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hadd : b (fun x ↦ (rate • h) x + ζ x) u = b (rate • h) u + b ζ u :=
    form_add_left (c := B.c) (Moving.bounded_slice H.data.field ht)
    (Moving.bounded_velocity H.data ht) (Moving.bounded_phase H.data ht)
    (Moving.firstOrder hrateh) (Moving.firstOrder hζ) (Moving.firstOrder hu)
  have hsmul : b (rate • h) u = rate * b h u := by
    simpa only [one_smul,mul_one] using Regional.movingForm_smul B t hh hu rate 1
  change |b Z u| ≤ _
  rw [hZ]
  change |b (fun x ↦ (rate • h) x + ζ x) u| ≤ _
  rw [hadd,hsmul]
  have hrateB : |rate * b h u| ≤ M * (C * (U+E)) := by
    rw [abs_mul]
    exact mul_le_mul hrate hstatic (abs_nonneg _) ((abs_nonneg _).trans hrate)
  have hζB : |b ζ u| ≤ D*√F * (U+E) := by
    refine hform.trans ?_
    have h := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsmall) (Real.sqrt_nonneg U)
    rw [Real.sqrt_mul hF] at h
    have h' : √E * √U ≤ U+E := by
      nlinarith only [Real.sq_sqrt hE,Real.sq_sqrt hU,sq_nonneg (√E-√U),hE,hU]
    calc
      _ = D*(√(B.auxEnergy t w ζ)*√U) := by ring
      _ ≤ D*(√F*√E*√U) := mul_le_mul_of_nonneg_left h hD
      _ = D*√F*(√E*√U) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h' (by positivity)
  exact ((abs_add_le ..).trans (add_le_add hrateB hζB)).trans_eq (by ring)

end GPFilament.LiftRate

end
