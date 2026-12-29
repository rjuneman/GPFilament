/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateTimeJets
public import GPFilament.Linear.LiftGramCoordinates
import GPFilament.Linear.LiftEnergyCoreJets
import GPFilament.Linear.LiftEnergyPointwise

/-! # The dephased material jets in the fixed vortex core -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.LiftRate

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "e" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

def normalTimeJet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : ℝ) (f : ℝ → ℝ² → ℝ → F) (s : ℝ) (y : ℝ²) (u : ℝ²) (q : ℕ) (t : ℝ) : F :=
  tubeJet T f 1 0 q s y t (fun _ ↦ u)

def valueTimeJet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : ℝ) (f : ℝ → ℝ² → ℝ → F) (s : ℝ) (y : ℝ²) (q : ℕ) (t : ℝ) : F :=
  tubeJet T f 0 0 q s y t (fun _ ↦ 0)

/-- The first material derivative of the lift with the common phase removed. -/
def coreRate (B : FilamentData) (s : ℝ) (i : Fin 2) (y : ℝ²) (t : ℝ) : ℂ :=
  let v (q : ℕ) := valueTimeJet B.T B.v s y q t
  let θ (q : ℕ) := normalTimeJet B.T B.Θ s y (e i) q t
  (matchingCutoff (B.R/4) y : ℂ) * (normalTimeJet B.T B.v s y (e i) 1 t +
    Complex.I * ((θ 1 : ℂ) * v 0 + (θ 0 : ℂ) * v 1))

/-- The second material derivative of the dephased normal translation. -/
def coreRate₂ (B : FilamentData) (s : ℝ) (i : Fin 2) (y : ℝ²) (t : ℝ) : ℂ :=
  let v (q : ℕ) := valueTimeJet B.T B.v s y q t
  let θ (q : ℕ) := normalTimeJet B.T B.Θ s y (e i) q t
  (matchingCutoff (B.R/4) y : ℂ) * (normalTimeJet B.T B.v s y (e i) 2 t +
    Complex.I * ((θ 2 : ℂ) * v 0 + 2 * (θ 1 : ℂ) * v 1 + (θ 0 : ℂ) * v 2))

theorem coreRate_derivatives {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (s : ℝ) (i : Fin 2) {y : ℝ²} (hy : y ∈ ball (0 : ℝ²) (8*B.d/B.ε)) :
    HasDerivWithinAt (fun r ↦ translationCore B r s i y) (coreRate B s i y t) (Icc 0 B.T) t ∧
      HasDerivWithinAt (coreRate B s i y) (coreRate₂ B s i y t) (Icc 0 B.T) t := by
  let T := B.T
  let S := Icc 0 T
  let u := e i
  let θ (q : ℕ) := normalTimeJet T B.Θ s y u q
  let V (q : ℕ) := valueTimeJet T B.v s y q
  let N (q : ℕ) := normalTimeJet T B.v s y u q
  let χ : ℂ := matchingCutoff (B.R/4) y
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hT := H.toIsMovingTube.positive.2.1
  have hN₀ : HasDerivWithinAt (N 0) (N 1 t) S t := by
    change HasDerivWithinAt (fun r ↦ N 0 r) _ _ _
    simpa only [N,normalTimeJet,tubeJet,iteratedDerivWithin_zero,iteratedDeriv_zero,
      gramJetValue_one,iteratedFDeriv_one_apply] using gram_hasDeriv_jet_t hT isOpen_ball hy H.tubeSmooth.2.1 ht s 1 (fun _ ↦ u)
  have hV₀ : HasDerivWithinAt (V 0) (V 1 t) S t := by
    change HasDerivWithinAt (fun r ↦ V 0 r) _ _ _
    simpa only [V,valueTimeJet,tubeJet,iteratedDerivWithin_zero,iteratedDeriv_zero,
      gramJetValue_zero,iteratedFDeriv_zero_apply] using
      gram_hasDeriv_jet_t hT isOpen_ball hy H.tubeSmooth.2.1 ht s 0 (fun _ ↦ 0)
  have hθ₀ : HasDerivWithinAt (θ 0) (θ 1 t) S t := by
    change HasDerivWithinAt (fun r ↦ θ 0 r) _ _ _
    simpa only [θ,normalTimeJet,tubeJet,iteratedDerivWithin_zero,iteratedDeriv_zero,
      gramJetValue_one,iteratedFDeriv_one_apply] using gram_hasDeriv_jet_t hT isOpen_ball hy H.tubeSmooth.1 ht s 1 (fun _ ↦ u)
  have hV₁ : HasDerivWithinAt (V 1) (V 2 t) S t :=
    hasDerivWithin_tubeJet_time hT isOpen_ball hy H.tubeSmooth.2.1 ht s 0 (fun _ ↦ 0)
  have hN₁ : HasDerivWithinAt (N 1) (N 2 t) S t :=
    hasDerivWithin_tubeJet_time hT isOpen_ball hy H.tubeSmooth.2.1 ht s 1 (fun _ ↦ u)
  have hθ₁ : HasDerivWithinAt (θ 1) (θ 2 t) S t :=
    hasDerivWithin_tubeJet_time hT isOpen_ball hy H.tubeSmooth.1 ht s 1 (fun _ ↦ u)
  let L := Complex.ofRealCLM
  have h₀ := L.hasFDerivAt.comp_hasDerivWithinAt t hθ₀
  have h₁ := L.hasFDerivAt.comp_hasDerivWithinAt t hθ₁
  constructor
  · have H' := (hN₀.add ((h₀.mul hV₀).const_mul Complex.I)).const_mul χ
    change HasDerivWithinAt (fun r ↦ χ * (N 0 r + Complex.I * (L (θ 0 r) * V 0 r))) _ _ _ at H'
    refine (H'.congr (fun r _ ↦ ?_) ?_).congr_deriv ?_
    · simp [translationCore,χ,u,N,θ,V,normalTimeJet,valueTimeJet,tubeJet,
        iteratedDerivWithin_zero,iteratedDeriv_zero,iteratedFDeriv_one_apply,L,mul_assoc]
    · simp [translationCore,χ,u,N,θ,V,normalTimeJet,valueTimeJet,tubeJet,
        iteratedDerivWithin_zero,iteratedDeriv_zero,iteratedFDeriv_one_apply,L,mul_assoc]
    · simp only [coreRate,χ,V,θ,N,L,Function.comp_apply,Complex.ofRealCLM_apply]
      ring
  · have H' := (hN₁.add (((h₁.mul hV₀).add (h₀.mul hV₁)).const_mul Complex.I)).const_mul χ
    change HasDerivWithinAt (fun r ↦ χ * (N 1 r + Complex.I * (L (θ 1 r) * V 0 r + L (θ 0 r) * V 1 r))) _ _ _ at H'
    refine H'.congr_deriv ?_
    simp only [coreRate₂,χ,V,θ,N,L,Function.comp_apply,Complex.ofRealCLM_apply]
    ring

end GPFilament.LiftRate

end
