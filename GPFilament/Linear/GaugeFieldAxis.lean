/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.GaugeFieldPull
import GPFilament.Linear.TerminalTubeTimeOps
import GPFilament.Linear.TerminalTubeSpatialOps
import GPFilament.Approximation.ModulationTime

/-! # The phase rate in material coordinates and its derivatives near the core -/

@[expose] public noncomputable section

open Set Metric Function Filter ContinuousLinearMap
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.GaugeField

open PhaseKernel TerminalTube

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²

def axisRate (B : FilamentData) (s : ℝ) (y : ℝ²) (t : ℝ) : ℝ :=
  derivWithin (B.Θ s y) (Icc 0 B.T) t

theorem tube_reorder {B : FilamentData} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ² → ℝ → E} {D : Set ℝ²}
    (hf : ContDiffOn ℝ ∞ (fun p : Q × ℝ ↦ f p.1.1 p.1.2 p.2)
      ((univ ×ˢ D) ×ˢ Icc 0 B.T)) :
    ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ) × ℝ² ↦ f p.1.1 p.2 p.1.2)
      ((univ ×ˢ Icc 0 B.T) ×ˢ D) := by
  let A (p : (ℝ × ℝ) × ℝ²) := ((p.1.1,p.2),p.1.2)
  exact hf.comp (((contDiff_fst.fst.prodMk contDiff_snd).prodMk contDiff_fst.snd) :
    ContDiff ℝ ∞ A).contDiffOn (fun p hp ↦ ⟨⟨hp.1.1,hp.2⟩,hp.1.2⟩)

theorem axisRate_smooth {B : FilamentData} (hT : 0 < B.T) (he : 0 < B.ε)
    (hΘ : ContDiffOn ℝ ∞ (fun p : Q × ℝ ↦ B.Θ p.1.1 p.1.2 p.2)
      ((univ ×ˢ ball 0 (8*B.d/B.ε)) ×ˢ Icc 0 B.T)) :
    ContDiffOn ℝ ∞ (fun p : Q × ℝ ↦ axisRate B p.1.1 (B.ε⁻¹ • p.1.2) p.2)
      (tube (8*B.d) ×ˢ Icc 0 B.T) := by
  let f (p : ℝ × ℝ) (y : ℝ²) := B.Θ p.1 y p.2
  have H := timeOp_smooth hT isOpen_ball (f := f) (tube_reorder hΘ)
  let A (p : Q × ℝ) : (ℝ × ℝ) × ℝ² := ((p.1.1,p.2),B.ε⁻¹ • p.1.2)
  have hA : ContDiff ℝ ∞ A := by
    unfold A
    fun_prop
  refine H.comp hA.contDiffOn ?_
  intro p hp
  refine ⟨⟨mem_univ _,hp.2⟩,mem_ball_zero_iff.mpr ?_⟩
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr he.le),← div_eq_inv_mul]
  exact div_lt_div_of_pos_right (mem_ball_zero_iff.mp hp.1.2) he

theorem axisRate_periodic {B : FilamentData} {w : ℝ → ℝ} {K : ℝ} {P : ℕ}
    {μ : ℝ → ℝ² → ℝ → ℂ} (h : ∀ t ∈ Icc 0 B.T, IsTubeBackground w K P B μ t)
    {t : ℝ} (ht : t ∈ Icc 0 B.T) {y : ℝ²} (hy : ‖y‖ < 8*B.d/B.ε) :
    Periodic (fun s ↦ axisRate B s y t) B.L := by
  intro s
  exact derivWithin_congr (fun τ hτ ↦ (h τ hτ).phasePeriodic τ hτ y (mem_ball_zero_iff.mpr hy) s)
    ((h t ht).phasePeriodic t ht y (mem_ball_zero_iff.mpr hy) s)

end GPFilament.GaugeField
