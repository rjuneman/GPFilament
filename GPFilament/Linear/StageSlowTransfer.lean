/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.StageSlowTime
public import GPFilament.Linear.LiftData
import GPFilament.Approximation.ModulationTime

/-! # Transferring mixed derivatives from a local parameter box -/

@[expose] public noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace GPFilament.StageSlow

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem local_time_maps {T T₀ c t₀ : ℝ} (hc : 0 < c) (hT : c*T = T₀) {t : ℝ}
    (ht : t ∈ localInterval T₀ t₀ c) : t ∈ Icc 0 T₀ ∧ t/c ∈ localInterval T (t₀/c) 1 := by
  have ht' := local_subset ht
  have hs := ModulationTime.div_mem hc hT ht'
  refine ⟨ht',max_le hs.1 ?_,le_min hs.2 ?_⟩
  · apply (le_div_iff₀ hc).mpr
    rw [sub_mul,div_mul_cancel₀ _ hc.ne',one_mul]
    exact (le_max_right _ _).trans ht.1
  · apply (div_le_iff₀ hc).mpr
    rw [add_mul,div_mul_cancel₀ _ hc.ne',one_mul]
    exact ht.2.trans (min_le_right _ _)

theorem mixed_congr_const {T : Set ℝ} {a s t : ℝ} {k q : ℕ} {f g : ℝ → ℝ → ℝ}
    (ht : t ∈ T) (hkq : 1 ≤ k+q)
    (he : ∀ x, ∀ u ∈ T, f x u = g x u+a) :
    iteratedDerivWithin q (fun u ↦ iteratedDeriv k (f · u) s) T t =
      iteratedDerivWithin q (fun u ↦ iteratedDeriv k (g · u) s) T t := by
  cases k with
  | zero =>
    simp only [iteratedDeriv_zero]
    rw [iteratedDerivWithin_congr (fun u hu ↦ (he s u hu).trans (add_comm _ _)) ht]
    exact iteratedDerivWithin_const_add (by omega) _
  | succ k =>
    apply iteratedDerivWithin_congr _ ht
    intro u hu
    change iteratedDeriv (k+1) (f · u) s = iteratedDeriv (k+1) (g · u) s
    rw [show (f · u) = (fun x ↦ a+g x u) from funext (fun x ↦ (he x u hu).trans (add_comm _ _))]
    exact iteratedDeriv_const_add (by omega) _

theorem tubeJet_localize {T t r : ℝ} (hr : 0 < r) (F : ℝ → ℝ² → ℝ → ℝ)
    (i k q : ℕ) (s : ℝ) (z : ℝ²) :
    tubeJet T F i k q s z t =
      iteratedDerivWithin q (fun u ↦ iteratedDeriv k
        (fun x ↦ iteratedFDeriv ℝ i (fun y ↦ F x y u) z) s) (localInterval T t r) t :=
  time_localize hr q _

theorem normal_jet_congr {ρ : ℝ} {z : ℝ²} (hz : 0 < ‖z‖) (hzρ : ‖z‖ < ρ)
    (i : ℕ) {f g : ℝ² → ℝ} (h : ∀ y, 0 < ‖y‖ → ‖y‖ < ρ → f y = g y) :
    iteratedFDeriv ℝ i f z = iteratedFDeriv ℝ i g z := by
  have hV : IsOpen {y : ℝ² | 0 < ‖y‖ ∧ ‖y‖ < ρ} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have he : f =ᶠ[𝓝 z] g :=
    mem_of_superset (hV.mem_nhds ⟨hz,hzρ⟩) (fun y hy ↦ h y hy.1 hy.2)
  exact (he.iteratedFDeriv ℝ i).eq_of_nhds

end GPFilament.StageSlow
