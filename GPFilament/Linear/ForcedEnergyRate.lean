/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.PositiveForm
import GPFilament.Linear.Projections
import GPFilament.Linear.ProjectionsAuxiliary
import GPFilament.Linear.RegionalAuxiliary
import GPFilament.Linear.Derivative

/-! # The coefficient rate on the auxiliary projection and its complement -/

@[expose] public noncomputable section

open Set Function MeasureTheory
open scoped ContDiff

namespace GPFilament.ForcedEnergy

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The uniform diagonal and mixed estimates for the coefficient rate of a lift. -/
def LiftRateBounds (w : ℝ → ℝ) (K : ℝ) (P : ℕ) : Prop := ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ C, ∃ ε₀ > 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ},
    (∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) → B.d = d → B.ε ≤ ε₀ → ∀ t ∈ Icc 0 B.T, ∀ {a : ℝ → ℝ²}, ContDiff ℝ ∞ a → Periodic a B.L →
      let E : ℝ := |Real.log B.ε| * (B.coeffSq (fun s ↦ B.ε • deriv a s) + B.c * B.coeffSq a)
      let 𝔯 : (ℝ³ → ℂ) → ℝ := formRate B.c B.T B.V B.Y B.θ t
      |𝔯 (B.lift t a)| ≤ C * E ∧ ∀ {u : ℝ³ → ℂ}, IsSobolevSmooth u → |𝔯 (fun x ↦ B.lift t a x + u x) - 𝔯 (B.lift t a) - 𝔯 u| ≤ C * (B.auxEnergy t w u + E)

/-- The nonnegative quantities controlled by the corrected energy. -/
def controlled (B : FilamentData) (t : ℝ) (w χ : ℝ → ℝ) (h : ℝ³ → ℂ) : ℝ :=
  let β := B.coreCoeff t w χ h
  let u := fun x ↦ h x - B.lift t β x
  B.transverseEnergy t w u + B.longForm t h +
    B.c * (B.coeffSq β + B.coeffSq (B.symplecticCoeff t h)) + B.c ^ 2 * ∫ x, ‖h x‖ ^ 2

/-- Control the coefficient rate using the core projection and its complement. -/
theorem form_rate_bound {w χ : ℝ → ℝ} (hw : IsVortexProfile w) (hχ : Continuous χ)
    (hχ₀ : ∀ r, 0 ≤ χ r) (hχ₁ : 0 < χ 0) {ϱ : ℝ} (hχ₂ : ∀ r, ϱ ≤ r → χ r = 0)
    (K : ℝ) (P : ℕ) (hLift : LiftRateBounds w K P) :
    ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ C ≥ 0, ∃ e > 0,
    ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ},
      (∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) → B.d = d → B.ε ≤ e →
      1 ≤ |Real.log B.ε| → B.c ≤ 1 → ∀ t ∈ Icc 0 B.T, ∀ {h : ℝ³ → ℂ}, IsSobolevSmooth h →
      |formRate B.c B.T B.V B.Y B.θ t h| ≤ C * (|Real.log B.ε| * controlled B t w χ h) := by
  obtain ⟨dL, hdL, hL⟩ := hLift
  obtain ⟨dP, hdP, hP⟩ := compare_projections hw hχ hχ₀ hχ₁ hχ₂ K P
  obtain ⟨Cd, dD, hdD, hD⟩ := form_derivative hw K
  let d₀ := min dL (min dP dD)
  refine ⟨d₀, lt_min hdL (lt_min hdP hdD), ?_⟩
  intro d hd
  have ⟨hdL', hdP', hdD'⟩ : d ≤ dL ∧ d ≤ dP ∧ d ≤ dD := by
    simpa only [d₀, le_min_iff] using hd.2
  obtain ⟨Cl, eL, heL, hL⟩ := hL d ⟨hd.1, hdL'⟩
  obtain ⟨Cp, eP, heP, hP⟩ := hP d ⟨hd.1, hdP'⟩
  obtain ⟨eD, heD, hD⟩ := hD d ⟨hd.1, hdD'⟩
  let A := max 0 Cl
  let D := max 0 Cd
  let J := max 0 Cp
  refine ⟨(3*A+D)*J+2*A, by dsimp [A,D,J]; positivity,
    min eL (min eP eD), lt_min heL (lt_min heP heD), ?_⟩
  intro B μ H hBd he hlog hc₁ t ht h hh
  have ⟨heL', heP', heD'⟩ : B.ε ≤ eL ∧ B.ε ≤ eP ∧ B.ε ≤ eD := by
    simpa only [le_min_iff] using he
  let Ht := H t ht
  let Hs := Ht.toIsRateBackground.toIsStaticBackground
  let L := |Real.log B.ε|
  let β := B.coreCoeff t w χ h
  let b := B.symplecticCoeff t h
  let u : ℝ³ → ℂ := fun x ↦ h x - B.lift t β x
  let E := B.transverseEnergy t w u
  let S := B.longForm t h
  let M := B.c^2 * ∫ x, ‖h x‖ ^ 2
  let X := controlled B t w χ h
  let Z := L * (B.coeffSq (fun s ↦ B.ε • deriv β s) + B.c * B.coeffSq β)
  let r := formRate B.c B.T B.V B.Y B.θ t
  change |r h| ≤ ((3*A+D)*J+2*A) * (L*X)
  have he₀ := Ht.scales.2.2.2.1
  have hL₀ : 0 ≤ L := abs_nonneg _
  have hεc : B.ε^2 ≤ B.c := le_mul_of_one_le_right (sq_nonneg _) hlog
  have hc : 0 ≤ B.c := (sq_nonneg _).trans hεc
  have hE : 0 ≤ E := Regional.transverseEnergy_nonneg Hs u
  have hS : 0 ≤ S := Regional.longForm_nonneg Hs h
  have hβ : 0 ≤ B.coeffSq β := Projections.coeffSq_nonneg he₀.le Ht.scales.1.le β
  have hb : 0 ≤ B.coeffSq b := Projections.coeffSq_nonneg he₀.le Ht.scales.1.le b
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hcb : 0 ≤ B.c*B.coeffSq b := mul_nonneg hc hb
  have hcbeta : 0 ≤ B.c*B.coeffSq β := mul_nonneg hc hβ
  have hxeq : X = E + S + (B.c * B.coeffSq β + B.c * B.coeffSq b) + M := by
    unfold X controlled
    change E + S + B.c * (B.coeffSq β + B.coeffSq b) + M = _
    ring
  have hproj := hP Ht hBd heP' hh
  have ⟨hβs, hβp⟩ := hproj.1 β (by simp [β])
  have hu : IsSobolevSmooth u := hproj.2.1
  have hprojD : B.coeffSq (fun s ↦ B.ε • deriv β s) ≤ Cp * (S + B.ε^2 * (B.coeffSq β + E)) :=
    hproj.2.2.2.2.2.1
  have hprojA : B.auxEnergy t w u ≤ Cp * (E + L*S + B.c*B.coeffSq β + M) :=
    hproj.2.2.2.2.2.2
  have haux : 0 ≤ B.auxEnergy t w u := by
    unfold FilamentData.auxEnergy
    exact add_nonneg (add_nonneg hE (Regional.longForm_nonneg Hs u)) (by positivity)
  have hZ : 0 ≤ Z := mul_nonneg hL₀ (add_nonneg
    (Projections.coeffSq_nonneg he₀.le Ht.scales.1.le _) hcbeta)
  have hA₁ : B.auxEnergy t w u ≤ J * (L*X) := by
    apply hprojA.trans
    have h₀ : E + L*S + B.c*B.coeffSq β + M ≤ L*X := by
      rw [hxeq]
      have h := mul_le_mul_of_nonneg_right hlog
        (add_nonneg (add_nonneg hE hcbeta) hM)
      have h' := mul_nonneg hL₀ hcb
      nlinarith only [h, h']
    exact (mul_le_mul_of_nonneg_right (le_max_right 0 Cp) (by positivity)).trans
      (mul_le_mul_of_nonneg_left h₀ (le_max_left 0 Cp))
  have hZ₁ : Z ≤ (J+1)*(L*X) := by
    have h₀ : S + B.ε^2 * (B.coeffSq β + E) ≤ X := by
      rw [hxeq, mul_add]
      have h₁ := mul_le_mul_of_nonneg_right hεc hβ
      have h₂ := mul_le_of_le_one_left hE (hεc.trans hc₁)
      linarith only [h₁,h₂,hcb,hM]
    have h₁ := (hprojD.trans (mul_le_mul_of_nonneg_right (le_max_right 0 Cp) (by positivity))).trans
      (mul_le_mul_of_nonneg_left h₀ (le_max_left 0 Cp))
    have h₂ : B.c * B.coeffSq β ≤ X := by rw [hxeq]; linarith only [hE,hS,hcb,hM]
    calc
      Z ≤ L * (J*X + X) := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hL₀
      _ = _ := by ring
  have ⟨hl, hm⟩ := hL H hBd heL' t ht hβs hβp
  have hd := hD Ht.toIsRateBackground hBd heD' hu
  have hsplit : (fun x ↦ B.lift t β x + u x) = h := by ext x; dsimp [u]; abel
  have hl' : |r (B.lift t β)| ≤ A*Z := hl.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hZ)
  have hm' : |r h - r (B.lift t β) - r u| ≤ A * (B.auxEnergy t w u + Z) := by
    have h := hm hu
    rw [hsplit] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg haux hZ))
  have hd' : |r u| ≤ D * B.auxEnergy t w u :=
    hd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) haux)
  calc
    |r h| ≤ |r h - r (B.lift t β) - r u| + |r (B.lift t β)| + |r u| := by
      let z := r h - r (B.lift t β) - r u
      change |r h| ≤ |z| + |r (B.lift t β)| + |r u|
      conv_lhs => rw [show r h = (z + r (B.lift t β)) + r u by dsimp [z]; ring]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ A * (B.auxEnergy t w u + Z) + A*Z + D * B.auxEnergy t w u :=
      add_le_add (add_le_add hm' hl') hd'
    _ = (A+D)*B.auxEnergy t w u + 2*A*Z := by ring
    _ ≤ (A+D)*(J*(L*X)) + 2*A*((J+1)*(L*X)) :=
      add_le_add (mul_le_mul_of_nonneg_left hA₁ (add_nonneg (le_max_left _ _) (le_max_left _ _)))
        (mul_le_mul_of_nonneg_left hZ₁ (mul_nonneg (by norm_num) (le_max_left _ _)))
    _ = _ := by ring

end GPFilament.ForcedEnergy
