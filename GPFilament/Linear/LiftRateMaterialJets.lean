/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateCore
public import GPFilament.Linear.LiftEnergyChartJet
import GPFilament.Linear.LiftBackgroundTubeJets
import GPFilament.Linear.TerminalTubeTimeOps

/-! # Spatial jets of a material time derivative in tube coordinates -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament.LiftRate

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

section

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {T : ℝ} {D : Set ℝ²} {f : ℝ → ℝ² → ℝ → F}

theorem time_jet_eq {t s : ℝ} {y : ℝ²} (hT : 0 < T) (ht : t ∈ Icc 0 T)
    (hD : IsOpen D) (hy : y ∈ D)
    (hf : ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ²) × ℝ ↦ f p.1.1 p.1.2 p.2)
      ((univ ×ˢ D) ×ˢ Icc 0 T)) (i k : ℕ) :
    tubeJet T f i k 1 s y t =
      tubeJet T (fun s y r ↦ derivWithin (f s y) (Icc 0 T) r) i k 0 s y t := by
  have h := TerminalTube.tubeJet_timeOp (f := fun p z ↦ f p.1 z p.2) (s := s)
    hT ht hD (LiftBackground.tube_reorder hf) hy i k 0
  exact h

theorem timeValueEnergyJet {t s : ℝ} {y : ℝ²} (hT : 0 < T) (ht : t ∈ Icc 0 T)
    (hD : IsOpen D) (hy : y ∈ D)
    (hf : ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ²) × ℝ ↦ f p.1.1 p.1.2 p.2)
      ((univ ×ˢ D) ×ˢ Icc 0 T)) {A B C : ℝ}
    (hA : ‖tubeJet T f 0 0 1 s y t‖ ≤ A)
    (hB : ‖tubeJet T f 1 0 1 s y t‖ ≤ B)
    (hC : ‖tubeJet T f 0 1 1 s y t‖ ≤ C) :
    EnergyChartJet (fun u z ↦ derivWithin (f u z) (Icc 0 T) t) s y A B C :=
  tube_value_energyJet hT hD ht s hy (LiftBackground.tube_time_jet_smooth hT hD hf)
    (time_jet_eq hT ht hD hy hf 0 0 ▸ hA) (time_jet_eq hT ht hD hy hf 1 0 ▸ hB)
    (time_jet_eq hT ht hD hy hf 0 1 ▸ hC)

theorem timeNormalEnergyJet {t s : ℝ} {y : ℝ²} (hT : 0 < T) (ht : t ∈ Icc 0 T)
    (hD : IsOpen D) (hy : y ∈ D)
    (hf : ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ²) × ℝ ↦ f p.1.1 p.1.2 p.2)
      ((univ ×ˢ D) ×ˢ Icc 0 T)) {u : ℝ²} (hu : ‖u‖ ≤ 1) {A B C : ℝ}
    (hA : ‖tubeJet T f 1 0 1 s y t‖ ≤ A)
    (hB : ‖tubeJet T f 2 0 1 s y t‖ ≤ B)
    (hC : ‖tubeJet T f 1 1 1 s y t‖ ≤ C) :
    EnergyChartJet (fun a z ↦ fderiv ℝ (fun v ↦ derivWithin (f a v) (Icc 0 T) t) z u) s y A B C :=
  tube_normal_energyJet hT hD ht s hy (LiftBackground.tube_time_jet_smooth hT hD hf) hu
    (time_jet_eq hT ht hD hy hf 1 0 ▸ hA) (time_jet_eq hT ht hD hy hf 2 0 ▸ hB)
    (time_jet_eq hT ht hD hy hf 1 1 ▸ hC)

theorem valueTimeJet_first {t s : ℝ} {y : ℝ²} (hT : 0 < T) (ht : t ∈ Icc 0 T)
    (hD : IsOpen D) (hy : y ∈ D)
    (hf : ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ²) × ℝ ↦ f p.1.1 p.1.2 p.2)
      ((univ ×ˢ D) ×ˢ Icc 0 T)) :
    valueTimeJet T f s y 1 t = derivWithin (f s y) (Icc 0 T) t := by
  rw [valueTimeJet,time_jet_eq hT ht hD hy hf 0 0]
  simp only [tubeJet,iteratedDerivWithin_zero,iteratedDeriv_zero,iteratedFDeriv_zero_apply]

theorem normalTimeJet_first {t s : ℝ} {y u : ℝ²} (hT : 0 < T) (ht : t ∈ Icc 0 T)
    (hD : IsOpen D) (hy : y ∈ D)
    (hf : ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ²) × ℝ ↦ f p.1.1 p.1.2 p.2)
      ((univ ×ˢ D) ×ˢ Icc 0 T)) :
    normalTimeJet T f s y u 1 t = fderiv ℝ (fun v ↦ derivWithin (f s v) (Icc 0 T) t) y u := by
  rw [normalTimeJet,time_jet_eq hT ht hD hy hf 1 0]
  simp only [tubeJet,iteratedDerivWithin_zero,iteratedDeriv_zero,iteratedFDeriv_one_apply]

end

end GPFilament.LiftRate

end
