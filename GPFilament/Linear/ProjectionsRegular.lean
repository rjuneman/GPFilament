/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftData
import GPFilament.Linear.ProjectionsGeometry
import GPFilament.Linear.ProjectionsMatrix
import GPFilament.Linear.ProjectionsSmooth
import GPFilament.Linear.LiftEnergyTangentBounds
import GPFilament.Linear.Lift
import GPFilament.Analysis.RoughSlab

/-! # Smoothness of the auxiliary and symplectic coefficient functions -/

@[expose] public noncomputable section

open Set Metric Function MeasureTheory
open scoped ContDiff Matrix

namespace GPFilament.Projections

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "XT" => ℝ³ × ℝ
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Set.Icc (0 : ℝ) T)

open Sobolev

private theorem constant_slab {T : ℝ} (hT : 0 < T) {f : ℝ³ → ℂ}
    (hf : IsSobolevSmooth f) : IsSlabSobolev T (fun x _ ↦ f x) := by
  let L : XT →L[ℝ] ℝ³ := ContinuousLinearMap.fst ℝ ℝ³ ℝ
  have hc : ContDiff ℝ ∞ (f ∘ L) := hf.1.comp L.contDiff
  refine ⟨hc.contDiffOn, fun k ↦ ?_⟩
  let C := ‖L‖ ^ k
  refine ⟨C^2 * ∫ x, ‖iteratedFDeriv ℝ k f x‖^2, fun t ht ↦ ?_⟩
  have hB (x : ℝ³) : ‖slabJet T k (fun y _ ↦ f y) x t‖^2 ≤
      C^2 * ‖iteratedFDeriv ℝ k f x‖^2 := by
    change ‖iteratedFDerivWithin ℝ k (f ∘ L) (slab T) (x,t)‖^2 ≤ _
    rw [iteratedFDerivWithin_eq_iteratedFDeriv (slab_uniqueDiff hT) (hc.of_le (by simp)).contDiffAt
      ⟨mem_univ _,ht⟩, L.iteratedFDeriv_comp_right hf.1 (x,t) (by simp)]
    have hh := (iteratedFDeriv ℝ k f x).norm_compContinuousLinearMap_le (fun _ ↦ L)
    simp only [Finset.prod_const, Finset.card_univ,Fintype.card_fin] at hh
    rw [mul_comm] at hh
    exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans_eq (mul_pow _ _ _)
  have h := square_integral_comparison (slice_continuous (F := fun x _ ↦ f x) hT hc.contDiffOn k ht).aestronglyMeasurable
    ((hf.2 k).const_mul (C^2)) hB
  exact ⟨h.1, by simpa only [integral_const_mul] using h.2⟩

theorem lift_sobolev_slice {K : ℝ} {B : FilamentData} {t : ℝ}
    (H : IsMovingTube K B) (ht : t ∈ Icc 0 B.T) {a : ℝ → ℝ²}
    (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L) : IsSobolevSmooth (B.lift t a) := by
  have ha' : ContDiffOn ℝ ∞ (uncurry fun s (_ : ℝ) ↦ a s) (univ ×ˢ Icc 0 B.T) :=
    (ha.comp contDiff_fst).contDiffOn
  exact Rough.smooth_slab_slice H.positive.2.1 (lift_smooth H ha' (fun _ _ ↦ hp)).2.1 ht

theorem coreCoeff_regular {w K P B μ t} (hw : IsVortexProfile w)
    (H : IsLiftBackground w K P B μ t) (he : B.ε ^ (3 / 4 : ℝ) ≤ 1 / 2)
    {χ : ℝ → ℝ} (hc : Continuous χ) (hp : ∀ r, 0 ≤ χ r) {h : ℝ³ → ℂ}
    (hh : ContDiff ℝ ∞ h) (hD : ∀ s, (B.coreGram t w χ s).det ≠ 0) :
    ContDiff ℝ ∞ (B.coreCoeff t w χ h) ∧ Periodic (B.coreCoeff t w χ h) B.L := by
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hstat := H.toIsRateBackground.toIsStaticBackground
  have hA (i j : Fin 2) : ContDiff ℝ ∞ (fun s ↦ B.coreGram t w χ s i j) :=
    coreMoment_smooth hstat hw he hc hp
      (LiftSize.lift_contDiff_slice H.toIsMovingTube ht contDiff_const (fun _ ↦ rfl)) i
  exact ⟨inverse_coeff_smooth hA (coreMoment_smooth hstat hw he hc hp hh) hD,
    coreCoeff_periodic H χ h⟩

set_option maxHeartbeats 850000 in
theorem symplecticMoment_smooth {K : ℝ} {B : FilamentData} {t : ℝ}
    (H : IsMovingTube K B) (ht : t ∈ Icc 0 B.T) {h : ℝ³ → ℂ}
    (hh : IsSobolevSmooth h) : ContDiff ℝ ∞ (B.symplecticMoment t h) := by
  have hs := (symplectic_pairing H (constant_slab H.positive.2.1 hh)).1
  let F (s : ℝ) : ℝ × ℝ := (s,t)
  have hF : ContDiff ℝ ∞ F := contDiff_id.prodMk contDiff_const
  have hm : MapsTo F univ (univ ×ˢ Icc 0 B.T) := fun s _ ↦ ⟨mem_univ s,ht⟩
  have hS : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ B.symplecticMoment p.2 h p.1)
      (univ ×ˢ Icc 0 B.T) := hs
  change ContDiff ℝ ∞ ((fun p : ℝ × ℝ ↦ B.symplecticMoment p.2 h p.1) ∘ F)
  exact contDiffOn_univ.mp (hS.comp hF.contDiffOn hm)

theorem symplecticCoeff_regular {K : ℝ} {B : FilamentData} {t : ℝ}
    (H : IsMovingTube K B) (ht : t ∈ Icc 0 B.T) {h : ℝ³ → ℂ}
    (hh : IsSobolevSmooth h) (hD : ∀ s, (B.liftGram t s).det ≠ 0) :
    ContDiff ℝ ∞ (B.symplecticCoeff t h) ∧ Periodic (B.symplecticCoeff t h) B.L := by
  have hs := symplectic_pairing H (constant_slab H.positive.2.1 hh)
  have cut {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F (univ ×ˢ Icc 0 B.T)) :
      ContDiff ℝ ∞ (fun s ↦ F (s,t)) :=
    contDiffOn_univ.mp (hF.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun s _ ↦ ⟨mem_univ s,ht⟩))
  have hA (i j : Fin 2) : ContDiff ℝ ∞ (fun s ↦ B.liftGram t s i j) := cut (hs.2.1 i j)
  have hb (i : Fin 2) : ContDiff ℝ ∞ (fun s ↦ B.symplecticMoment t h s i) :=
    cut (((EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ).contDiff).comp_contDiffOn hs.1)
  refine ⟨inverse_coeff_smooth hA hb hD,?_⟩
  intro s
  change WithLp.toLp 2 ((B.liftGram t (s + B.L))⁻¹ *ᵥ (B.symplecticMoment t h (s + B.L)).ofLp) =
    (WithLp.toLp 2 ((B.liftGram t s)⁻¹ *ᵥ (B.symplecticMoment t h s).ofLp) : ℝ²)
  rw [(hs.2.2 t ht).1 s,(hs.2.2 t ht).2.1 s]

end GPFilament.Projections

end
