/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.DiscPhaseIdentity
public import GPFilament.Linear.DiscPhaseContinuity
public import GPFilament.Linear.DiscPhaseEnergy
public import GPFilament.Linear.DiscPhaseCore
public import GPFilament.Linear.DiscPhasePairing
public import GPFilament.Linear.DiscPhasePotential


@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Function
open scoped Real ContDiff InnerProductSpace Topology Matrix

namespace GPFilament

open EuclideanSpace DiscCoercivity DiscPhase

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- L7: the disc form in phase and amplitude outside a core. The radial cutoff `a` vanishes near the centre and is `1` near the boundary. -/
theorem discForm_phase {w : ℝ → ℝ} (hw : IsVortexProfile w) {R p q : ℝ} (hp : 0 < p) (hpq : p < q) (hqR : q < R) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (ha₀ : ∀ r ≤ p, a r = 0) (ha₁ : ∀ r, q ≤ r → a r = 1) {U : Set ℝ²} {z : ℝ² → ℂ} (hU : IsOpen U) (hRU : closedBall 0 R ⊆ U) (hz : ContDiffOn ℝ 1 z U) :
    discForm w R z = (∫ y in ball (0 : ℝ²) R, (1 - a ‖y‖) * planarFormDensity w z y)
      + (∫ y in ball (0 : ℝ²) R, a ‖y‖ * planarPhaseDensity w (planarQuotient w z) y)
      - ∫ y in ball (0 : ℝ²) R, deriv a ‖y‖ * (logDeriv w ‖y‖ * ‖z y‖ ^ 2) := by
  have hR : 0 < R := by linarith
  obtain ⟨Z,hZ,hZZ⟩ := exists_extension hR hU hRU hz
  have hK := hZZ.mono ball_subset_closedBall
  have hloc y (hy : y ∈ ball (0:ℝ²) R) : Z =ᶠ[𝓝 y] z := hK.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy)
  have he1 : (∫ y in ball (0:ℝ²) R, (1-a ‖y‖)*planarFormDensity w Z y) =
      ∫ y in ball (0:ℝ²) R, (1-a ‖y‖)*planarFormDensity w z y := by
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun y hy ↦ ?_
    simp only [planarFormDensity,planarGradSq,(hloc y hy).fderiv_eq,(hloc y hy).eq_of_nhds]
  have he2 : (∫ y in ball (0:ℝ²) R, a ‖y‖ * planarPhaseDensity w (planarQuotient w Z) y) =
      ∫ y in ball (0:ℝ²) R, a ‖y‖ * planarPhaseDensity w (planarQuotient w z) y := by
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun y hy ↦ ?_
    have hQ : planarQuotient w Z =ᶠ[𝓝 y] planarQuotient w z := by
      filter_upwards [hloc y hy] with x hx
      simp only [planarQuotient,hx]
    simp only [planarPhaseDensity,planarGradSq,hQ.fderiv_eq,hQ.eq_of_nhds]
  have he3 : (∫ y in ball (0:ℝ²) R, deriv a ‖y‖*(logDeriv w ‖y‖* ‖Z y‖^2)) =
      ∫ y in ball (0:ℝ²) R, deriv a ‖y‖*(logDeriv w ‖y‖* ‖z y‖^2) := by
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun y hy ↦ ?_
    rw [(hloc y hy).eq_of_nhds]
  rw [← (forms_agree (w := w) (χ := fun _ ↦ 0) hR hZZ).1,
    phase_identity_global hw hp hpq hqR ha ha₀ ha₁ hZ,he1,he2,he3]


/-- L7: the disc form is continuous in the energy of `splitEnergy`, uniformly in the radius. -/
theorem disc_continuity {w : ℝ → ℝ} (hw : IsVortexProfile w) : ∃ C : ℝ, ∀ R ≥ 1, ∀ {U : Set ℝ²} {z : ℝ² → ℂ}, IsOpen U → closedBall 0 R ⊆ U → ContDiffOn ℝ 1 z U →
    |discForm w R z| ≤ C * splitEnergy w R z := by
  obtain ⟨C,_,hC⟩ := continuity_global hw
  refine ⟨C,fun R hR U z hU hRU hz ↦ ?_⟩
  have hR₀ := zero_lt_one.trans_le hR
  obtain ⟨Z,hZ,hZZ⟩ := exists_extension hR₀ hU hRU hz
  rw [← (forms_agree (w := w) (χ := fun _ ↦ 0) hR₀ hZZ).1,
    ← splitEnergy_agree hR₀ hZZ]
  exact hC R hR hZ

/-- L7: outside the unit disc the energy controls the gradient of the phase and the amplitude. -/
theorem disc_phaseEnergy {w : ℝ → ℝ} (hw : IsVortexProfile w) : ∃ C : ℝ, ∀ R ≥ 1, ∀ {U : Set ℝ²} {z : ℝ² → ℂ}, IsOpen U → closedBall 0 R ⊆ U → ContDiffOn ℝ 1 z U →
    ∫ y in ball (0 : ℝ²) R \ ball 0 1, (planarGradSq (planarQuotient w z) y + (planarQuotient w z y).im ^ 2) ≤ C * splitEnergy w R z := by
  obtain ⟨C,_,hC⟩ := phaseEnergy_global hw
  refine ⟨C,fun R hR U z hU hRU hz ↦ ?_⟩
  have hR₀ := zero_lt_one.trans_le hR
  obtain ⟨Z,hZ,hZZ⟩ := exists_extension hR₀ hU hRU hz
  have he : (∫ y in shell 1 R, (planarGradSq (planarQuotient w Z) y + (planarQuotient w Z y).im ^ 2)) =
      ∫ y in shell 1 R, (planarGradSq (planarQuotient w z) y + (planarQuotient w z y).im ^ 2) := by
    refine setIntegral_congr_fun (measurable_shell _ _) fun y hy ↦ ?_
    have hloc := (hZZ.mono ball_subset_closedBall).eventuallyEq_of_mem (isOpen_ball.mem_nhds hy.1)
    have hq : planarQuotient w Z =ᶠ[𝓝 y] planarQuotient w z := by
      filter_upwards [hloc] with x hx
      simp only [planarQuotient,hx]
    simp only [planarGradSq,hq.fderiv_eq,hq.eq_of_nhds]
  change (∫ y in shell 1 R, (planarGradSq (planarQuotient w z) y +
    (planarQuotient w z y).im ^ 2)) ≤ C * splitEnergy w R z
  rw [← splitEnergy_agree hR₀ hZZ,← he]
  exact hC R hR hZ

/-- L7: the mass in a fixed core costs a logarithm of the radius (planar part of `linear-eq-phasecoremass`). -/
theorem disc_coreMass {w : ℝ → ℝ} (hw : IsVortexProfile w) {p : ℝ} (hp : 1 ≤ p) : ∃ C : ℝ, ∀ R ≥ 2 * p, ∀ {U : Set ℝ²} {z : ℝ² → ℂ}, IsOpen U → closedBall 0 R ⊆ U →
    ContDiffOn ℝ 1 z U → ∫ y in ball (0 : ℝ²) p, ‖z y‖ ^ 2 ≤
      C * ((1 + Real.log R) * splitEnergy w R z + R⁻¹ ^ 2 * ∫ y in ball (0 : ℝ²) R \ ball 0 (R / 2), (planarQuotient w z y).re ^ 2) := by
  obtain ⟨C,hC⟩ := coreMass_global hw hp
  refine ⟨C,fun R hR U z hU hRU hz ↦ ?_⟩
  have hR₀ : 0 < R := by linarith
  obtain ⟨Z,hZ,hZZ⟩ := exists_extension hR₀ hU hRU hz
  have h₁ : (∫ y in ball (0:ℝ²) p, ‖Z y‖^2) = ∫ y in ball (0:ℝ²) p, ‖z y‖^2 := by
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun y hy ↦ ?_
    rw [hZZ (ball_subset_closedBall (ball_subset_ball (by linarith : p ≤ R) hy))]
  have h₂ : shellMass w R Z = shellMass w R z := by
    unfold shellMass
    congr 1
    refine setIntegral_congr_fun (measurable_shell _ _) fun y hy ↦ ?_
    simp only [planarQuotient,hZZ (ball_subset_closedBall hy.1)]
  change _ ≤ C*((1+Real.log R)*splitEnergy w R z+shellMass w R z)
  rw [← h₁,← h₂,← splitEnergy_agree hR₀ hZZ]
  exact hC R hR hZ

/-- L7: a potential of the size `c/r` on the phase (planar part of `linear-eq-phaseinterfacebound`). -/
theorem disc_potential {w : ℝ → ℝ} (hw : IsVortexProfile w) : ∃ C : ℝ, ∀ R ≥ 2, ∀ c ≥ 0, ∀ η > 0, ∀ {U : Set ℝ²} {z : ℝ² → ℂ}, IsOpen U → closedBall 0 R ⊆ U →
    ContDiffOn ℝ 1 z U → c * ∫ y in ball (0 : ℝ²) R \ ball 0 1, ‖planarQuotient w z y‖ ^ 2 / ‖y‖ ≤
      (η + C * c * R) * splitEnergy w R z + C * c ^ 2 / η * (∫ y in ball (0 : ℝ²) R, ‖z y‖ ^ 2)
        + C * c / R * ∫ y in ball (0 : ℝ²) R \ ball 0 (R / 2), (planarQuotient w z y).re ^ 2 := by
  obtain ⟨C,hC⟩ := potential_global hw
  refine ⟨C,fun R hR c hc η hη U z hU hRU hz ↦ ?_⟩
  have hR₀ : 0 < R := by linarith
  obtain ⟨Z,hZ,hZZ⟩ := exists_extension hR₀ hU hRU hz
  have h₁ : (∫ y in shell 1 R, ‖planarQuotient w Z y‖^2/‖y‖) =
      ∫ y in shell 1 R, ‖planarQuotient w z y‖^2/‖y‖ := by
    refine setIntegral_congr_fun (measurable_shell _ _) fun y hy ↦ ?_
    simp only [planarQuotient,hZZ (ball_subset_closedBall hy.1)]
  have h₂ : (∫ y in ball (0:ℝ²) R, ‖Z y‖^2) = ∫ y in ball (0:ℝ²) R, ‖z y‖^2 := by
    exact setIntegral_congr_fun isOpen_ball.measurableSet fun y hy ↦ by
      rw [hZZ (ball_subset_closedBall hy)]
  have h₃ : (∫ y in shell (R/2) R, (planarQuotient w Z y).re^2) =
      ∫ y in shell (R/2) R, (planarQuotient w z y).re^2 := by
    refine setIntegral_congr_fun (measurable_shell _ _) fun y hy ↦ ?_
    simp only [planarQuotient,hZZ (ball_subset_closedBall hy.1)]
  change c*(∫ y in shell 1 R, ‖planarQuotient w z y‖^2/‖y‖) ≤
    (η+C*c*R)*splitEnergy w R z+C*c^2/η*(∫ y in ball (0:ℝ²) R, ‖z y‖^2) +
      C*c/R*∫ y in shell (R/2) R, (planarQuotient w z y).re^2
  rw [← h₁,← h₂,← h₃,← splitEnergy_agree hR₀ hZZ]
  exact hC R hR c hc η hη hZ

/-- L7: the pairing of a field with sources of the sizes `p` and `q` in phase and amplitude. It replaces the primitive norm (`linear-eq-dualphase`). -/
theorem disc_pairing {w : ℝ → ℝ} (hw : IsVortexProfile w) : ∃ C : ℝ, ∀ R ≥ 2, ∀ {p q : ℝ → ℝ}, ContinuousOn p (Icc 1 R) → ContinuousOn q (Icc 1 R) →
    (∀ r ∈ Icc 1 R, 0 ≤ p r ∧ 0 ≤ q r) → ∀ {U : Set ℝ²} {z : ℝ² → ℂ}, IsOpen U → closedBall 0 R ⊆ U → ContDiffOn ℝ 1 z U →
      ∫ y in ball (0 : ℝ²) R \ ball 0 1, (p ‖y‖ * |(planarQuotient w z y).re| + q ‖y‖ * |(planarQuotient w z y).im|) ≤
        C * ((∫ r in (1 : ℝ)..R, p r * √(1 + Real.log (R / r)) * r) + √(∫ r in (1 : ℝ)..R, p r ^ 2 * r ^ 3) + √(∫ r in (1 : ℝ)..R, q r ^ 2 * r))
          * √(splitEnergy w R z + R⁻¹ ^ 2 * ∫ y in ball (0 : ℝ²) R \ ball 0 (R / 2), (planarQuotient w z y).re ^ 2) := by
  obtain ⟨C,hC⟩ := pairing_global hw
  refine ⟨C,fun R hR p q hp hq hpq U z hU hRU hz ↦ ?_⟩
  have hR₀ : 0 < R := by linarith
  obtain ⟨Z,hZ,hZZ⟩ := exists_extension hR₀ hU hRU hz
  have h₁ : (∫ y in shell 1 R, (p ‖y‖ * |(planarQuotient w Z y).re| + q ‖y‖ * |(planarQuotient w Z y).im|)) =
      ∫ y in shell 1 R, (p ‖y‖ * |(planarQuotient w z y).re| + q ‖y‖ * |(planarQuotient w z y).im|) := by
    refine setIntegral_congr_fun (measurable_shell _ _) fun y hy ↦ ?_
    simp only [planarQuotient,hZZ (ball_subset_closedBall hy.1)]
  have h₂ : shellMass w R Z = shellMass w R z := by
    unfold shellMass
    congr 1
    refine setIntegral_congr_fun (measurable_shell _ _) fun y hy ↦ ?_
    simp only [planarQuotient,hZZ (ball_subset_closedBall hy.1)]
  have H := hC R hR hp hq hpq hZ
  rw [h₁,h₂,splitEnergy_agree hR₀ hZZ] at H
  exact H

end GPFilament
