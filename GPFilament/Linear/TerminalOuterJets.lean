/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.AmplitudeTimeSlab
public import GPFilament.Approximation.FarPhaseDirections
import GPFilament.Approximation.ModulationTime

/-! # Spatial scaling and time slices of exterior jets -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.TerminalOuter

open PhaseKernel FarPhase

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Slab" T => Set.prod univ (Icc (0 : ℝ) T)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem scaled_spatial {ε : ℝ} (he : 0 ≤ ε) {f : ℝ³ → E} {i : ℕ}
    (hf : ContDiff ℝ ∞ f) (x : ℝ³) :
    ‖iteratedFDeriv ℝ i (fun y ↦ f (ε • y)) x‖ ≤
      ‖iteratedFDeriv ℝ i f (ε • x)‖ * ε^i := by
  let A : ℝ³ →L[ℝ] ℝ³ := ε • ContinuousLinearMap.id ℝ ℝ³
  have hA : ‖A‖ ≤ ε := A.opNorm_le_bound he fun y ↦ by
    change ‖ε • y‖ ≤ ε * ‖y‖
    rw [norm_smul,Real.norm_of_nonneg he]
  have H := affine_iterated_bound A.toContinuousAffineMap
    (f := f) uniqueDiffOn_univ uniqueDiffOn_univ (mapsTo_univ _ _) (mem_univ x)
    (hf.contDiffOn.of_le (by simp : (i : ℕ∞ω) ≤ ∞))
  simp only [iteratedFDerivWithin_univ, toContinuousAffineMap_contLinear] at H
  exact H.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hA _) (norm_nonneg _))

theorem time_jet {T B : ℝ} {n : ℕ} {f : ℝ³ → ℝ → E}
    (hT : 0 < T) (hf : JetBound (n+1) (Slab T) (uncurry f) B) :
    JetBound n (Slab T) (uncurry fun x t ↦ derivWithin (f x) (Icc 0 T) t) B := by
  have hS : UniqueDiffOn ℝ (Slab T : Set (ℝ³ × ℝ)) := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have H := (Bounds.ofJetBound hf).dir hS ((0,1) : ℝ³ × ℝ)
  refine ⟨hf.nonneg,H.smooth.congr (fun z hz ↦ time_slice hT hf.smooth hz.2 z.1),?_⟩
  intro i hi z hz
  have hEq : EqOn (uncurry fun x t ↦ derivWithin (f x) (Icc 0 T) t)
      (directionWithin (Slab T) (0,1) (uncurry f)) (Slab T) :=
    fun z hz ↦ time_slice hT hf.smooth hz.2 z.1
  rw [hEq.iteratedFDerivWithin i hz]
  simpa only [Prod.norm_def,norm_zero,norm_one,max_eq_right zero_le_one,one_mul] using H.bound i hi z hz

theorem space_jet {T B : ℝ} {n : ℕ} {f : ℝ³ → ℝ → E}
    (hT : 0 < T) (hf : JetBound n (Slab T) (uncurry f) B) :
    AmplitudeTime.SpatialJet T n f B := by
  intro t ht
  exact hf.affine (freezeRight t) (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT))
    uniqueDiffOn_univ (fun _ _ ↦ ⟨mem_univ _, ht⟩) (ContinuousLinearMap.norm_inl_le_one ℝ ℝ³ ℝ)

theorem scaled_time {T c T' : ℝ} (hT : 0 < T) (hc : 0 < c) (hTc : c*T' = T)
    {f : ℝ³ → ℝ → E} (hf : ContDiffOn ℝ ∞ (uncurry f) (Slab T'))
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ³) :
    derivWithin (fun s ↦ f x (s/c)) (Icc 0 T) t =
      c⁻¹ • derivWithin (f x) (Icc 0 T') (t/c) := by
  have hτ := ModulationTime.div_mem hc hTc ht
  have H := ModulationTime.rate_div hc hT hTc hτ
    ((ModulationTime.time_slice hf x _ hτ).differentiableWithinAt (by simp))
  rwa [mul_div_cancel₀ _ hc.ne'] at H

theorem positive_direction {T B : ℝ} {f : ℝ³ → ℝ → ℝ} (hT : 0 < T)
    (hf : ContDiffOn ℝ ∞ (uncurry f) (Slab T))
    (hB : 0 ≤ B)
    (hb : ∀ i, 1 ≤ i → i ≤ 3 → ∀ z ∈ Slab T,
      ‖iteratedFDerivWithin ℝ i (uncurry f) (Slab T) z‖ ≤ B)
    (u : ℝ³ × ℝ) :
    JetBound 2 (Slab T) (directionWithin (Slab T) u (uncurry f)) (‖u‖*B) := by
  let S : Set (ℝ³ × ℝ) := Slab T
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  let A : ((ℝ³ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ u
  have hA : ‖A‖ ≤ ‖u‖ := A.opNorm_le_bound (norm_nonneg _) fun F ↦
    (F.le_opNorm u).trans_eq (mul_comm _ _)
  have hD := hf.fderivWithin hS (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)
  have HD : JetBound 2 S (fderivWithin ℝ (uncurry f) S) B := by
    refine ⟨hB,hD,?_⟩
    intro i hi z hz
    rw [norm_iteratedFDerivWithin_fderivWithin hS hz]
    exact hb (i+1) (by omega) (by omega) z hz
  exact (HD.clm A hS).mono (mul_le_mul_of_nonneg_right hA hB)

end GPFilament.TerminalOuter
