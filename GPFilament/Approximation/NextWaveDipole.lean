/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.NextWaveGluing
public import GPFilament.Wave.Dipole
import all GPFilament.Wave.DipoleSignal
import all GPFilament.Wave.Newton
import all GPFilament.Wave.NewtonDecay
import all GPFilament.Wave.KirchhoffFormula

/-! # Slab jets of the fixed dipole sources -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament.NextWave

open FarSource Wave

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def dipoleSource (η : ℝ³ → ℝ) (c : Fin 3 → ℝ → ℝ) (j : Fin 3) : Field :=
  fun x t ↦ c j t * fderiv ℝ (newtonPotential η) x (EuclideanSpace.single j 1)

theorem dipole_source_bound {η : ℝ³ → ℝ} (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η)
    (n : ℕ) (j : Fin 3) : ∃ K ≥ 0, ∀ {T A : ℝ} {c : Fin 3 → ℝ → ℝ}, 0 < T → 0 ≤ A →
      ContDiffOn ℝ ∞ (c j) (Icc 0 T) →
      (∀ k ≤ n, ∀ t ∈ Icc 0 T, |iteratedDerivWithin k (c j) (Icc 0 T) t| ≤ A) →
      Bounded T n (K*A) (dipoleSource η c j) := by
  have hdη := densityDir_smooth hη j
  have hds := densityDir_compact hs j
  obtain ⟨K,hK,hdec⟩ := potentialSource_decay hdη hds n 1 (Or.inl rfl)
  refine ⟨K,hK, fun {T A c} hT hA hc hb ↦ ?_⟩
  let L (_ : ℝ³) (t : ℝ) := c j t
  have hL : Smooth T L := hc.comp contDiff_snd.contDiffOn (fun _ hp ↦ hp.2)
  obtain ⟨E,hE,he⟩ := GPFilament.exists_smooth_extension hT hL
  let d := E 0
  have hd : ContDiff ℝ ∞ d := hE.comp (contDiff_const.prodMk contDiff_id)
  have hec : EqOn d (c j) (Icc 0 T) := fun t ht ↦ he 0 t ht
  have hdb (k : ℕ) (hk : k ≤ n) (t : ℝ) (ht : t ∈ Icc 0 T) : |iteratedDeriv k d t| ≤ A := by
    rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hT)
      ((hd.of_le (by simp : (k : ℕ∞ω) ≤ ∞)).contDiffAt) ht, iteratedDerivWithin_congr hec ht]
    exact hb k hk t ht
  let f (x : ℝ³) (t : ℝ) := d t * newtonPotential (densityDir η j) x
  have hf : ContDiff ℝ ∞ (uncurry f) := potentialSource_smooth hdη hds hd
  have hfb := hdec hT hA hd hdb
  have hbd : Bounded T n (K*A) f := by
    refine ⟨hf.contDiffOn, mul_nonneg hK hA, fun k hk x t ht ↦ ?_⟩
    change ‖iteratedFDerivWithin ℝ k (uncurry f) (FarSource.slab T) (x,t)‖ ≤ _
    rw [iteratedFDerivWithin_eq_iteratedFDeriv (Wave.slab_uniqueDiff hT)
      ((hf.of_le (by simp : (k : ℕ∞ω) ≤ ∞)).contDiffAt) ⟨mem_univ _,ht⟩]
    refine (hfb k hk (x,t) ⟨mem_univ _,ht⟩).trans ?_
    have hw : decayWeight 1 x ≤ 1 := by
      simpa only [decayWeight, pow_one] using inv_le_one_of_one_le₀ (one_le_bracket x)
    exact mul_le_mul_of_nonneg_left hw (mul_nonneg hK hA)
  exact hbd.congr (fun x t ht ↦ by
    unfold dipoleSource f
    rw [hec ht, (potential_smooth_deriv hη hs).2]
    rfl)

end GPFilament.NextWave
