/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.SchrodingerFourier
import all GPFilament.Analysis.SchrodingerFourier
import all GPFilament.Analysis.SchrodingerJets
import all GPFilament.Wave.Energy

/-! # Sobolev bounds for inverse Fourier integrals with compact spectral support -/

@[expose] public section

open MeasureTheory Set Function
open scoped ContDiff FourierTransform

noncomputable section

namespace GPFilament.Schrodinger

open Sobolev

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => ℝ³ × ℝ
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Set.Icc (0 : ℝ) T)

private theorem band_norm_sq {K : Set ℝ³} (hK : IsCompact K) {g : P → ℂ}
    (hg : ContDiff ℝ ∞ g) (hs : ∀ ξ ∉ K, ∀ t, g (ξ,t) = 0) (t : ℝ) :
    Integrable (fun x ↦ ‖bandInverse K g (x,t)‖^2) ∧
      (∫ x, ‖bandInverse K g (x,t)‖^2) = ∫ ξ, ‖g (ξ,t)‖^2 := by
  have hh : HasCompactSupport (fun ξ ↦ g (ξ,t)) :=
    HasCompactSupport.of_support_subset_isCompact hK (fun ξ hξ ↦
      Classical.not_not.mp (fun hn ↦ hξ (hs ξ hn t)))
  have hc : ContDiff ℝ ∞ (fun ξ ↦ g (ξ,t)) := hg.comp (contDiff_id.prodMk contDiff_const)
  let a := hh.toSchwartzMap hc
  have he (x : ℝ³) : bandInverse K g (x,t) = (𝓕⁻ a) x := by
    rw [bandInverse_eq hs, SchwartzMap.fourierInv_coe]
    rfl
  have hi : Integrable (fun x ↦ ‖(𝓕⁻ a) x‖^2) :=
    MemLp.integrable_norm_pow (p := 2) ((𝓕⁻ a).memLp 2 (by norm_num) volume) (by decide)
  refine ⟨by simpa only [he] using hi, ?_⟩
  simp_rw [he]
  exact SchwartzMap.integral_norm_sq_fourierInv a

private theorem band_energy_bound {K : Set ℝ³} (hK : IsCompact K) {T : ℝ} {g : P → ℂ}
    (hg : ContDiff ℝ ∞ g) (hs : ∀ ξ ∉ K, ∀ t, g (ξ,t) = 0) :
    ∃ B, ∀ t ∈ Icc 0 T, Integrable (fun x ↦ ‖bandInverse K g (x,t)‖^2) ∧
      (∫ x, ‖bandInverse K g (x,t)‖^2) ≤ B := by
  obtain ⟨M,hM⟩ := (hK.prod (isCompact_Icc (a := 0) (b := T))).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  refine ⟨M^2 * volume.real K, fun t ht ↦ ?_⟩
  obtain ⟨hi,he⟩ := band_norm_sq hK hg hs t
  refine ⟨hi, he.le.trans ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (f := fun ξ ↦ ‖g (ξ,t)‖^2)
    (fun ξ hξ ↦ by simp [hs ξ hξ t])]
  have : IsFiniteMeasure ((volume : Measure ℝ³).restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hc : Continuous (fun ξ ↦ g (ξ,t)) := hg.continuous.comp (continuous_id.prodMk continuous_const)
  refine (setIntegral_mono_on ((hc.norm.pow 2).continuousOn.integrableOn_compact hK)
    (integrable_const _) hK.measurableSet
    (fun ξ hξ ↦ pow_le_pow_left₀ (norm_nonneg _) (hM (ξ,t) ⟨hξ,ht⟩) 2)).trans_eq ?_
  simp [mul_comm]

private def bandJet : (k : ℕ) → (Fin k → P) → (P → ℂ) → P → ℂ
  | 0, _, g => g
  | k+1, u, g => bandJet k (Fin.init u) (bandSourceDir (u (Fin.last k)) g)

private theorem bandJet_smooth {g : P → ℂ} (hg : ContDiff ℝ ∞ g) {k : ℕ} (u : Fin k → P) :
    ContDiff ℝ ∞ (bandJet k u g) := by
  induction k generalizing g with
  | zero => exact hg
  | succ k ih => exact ih (bandSourceDir_smooth _ hg) (Fin.init u)

private theorem bandJet_support {K : Set ℝ³} {g : P → ℂ} (hg : ∀ ξ ∉ K, ∀ t, g (ξ,t) = 0)
    {k : ℕ} (u : Fin k → P) : ∀ ξ ∉ K, ∀ t, bandJet k u g (ξ,t) = 0 := by
  induction k generalizing g with
  | zero => exact hg
  | succ k ih => exact ih (bandSourceDir_support _ hg) (Fin.init u)

private theorem bandJet_eval {K : Set ℝ³} (hK : IsCompact K) {g : P → ℂ} (hg : ContDiff ℝ ∞ g)
    {k : ℕ} (u : Fin k → P) (p : P) :
    iteratedFDeriv ℝ k (bandInverse K g) p u = bandInverse K (bandJet k u g) p := by
  induction k generalizing g with
  | zero => simp [bandJet, iteratedFDeriv_zero_apply]
  | succ k ih =>
    rw [← iteratedFDerivWithin_univ (n := k+1), iteratedFDerivWithin_succ_apply_right uniqueDiffOn_univ
      (mem_univ p)]
    simp_rw [iteratedFDerivWithin_univ, fderivWithin_univ]
    let L := ContinuousLinearMap.apply ℝ ℂ (u (Fin.last k))
    have hh : (fun y ↦ fderiv ℝ (bandInverse K g) y (u (Fin.last k))) =
        bandInverse K (bandSourceDir (u (Fin.last k)) g) :=
      funext fun y ↦ derivative_bandInverse hK hg y (u (Fin.last k))
    change L (iteratedFDeriv ℝ k (fderiv ℝ (bandInverse K g)) p (Fin.init u)) = _
    have heq := congrArg (fun A : P [×k]→L[ℝ] ℂ ↦ A (Fin.init u))
      (L.iteratedFDeriv_comp_left ((bandInverse_smooth hK hg).fderiv_right (m := ∞) (by simp)).contDiffAt
        (x := p) (by simp : (k : ℕ∞ω) ≤ ∞))
    change iteratedFDeriv ℝ k (L ∘ fderiv ℝ (bandInverse K g)) p (Fin.init u) =
      L (iteratedFDeriv ℝ k (fderiv ℝ (bandInverse K g)) p (Fin.init u)) at heq
    rw [← heq]
    have he : (L ∘ fderiv ℝ (bandInverse K g)) = (fun y ↦ fderiv ℝ (bandInverse K g) y (u (Fin.last k))) :=
      rfl
    rw [he,hh]
    exact ih (bandSourceDir_smooth _ hg) (Fin.init u)

private theorem norm_spacetime_jet_sq {k : ℕ} (L : P [×k]→L[ℝ] ℂ) :
    ‖L‖^2 ≤ (Fintype.card (Fin k → Fin 3 ⊕ Unit) : ℝ)^2 *
      ∑ u : Fin k → Fin 3 ⊕ Unit, ‖L (GPFilament.energyCoordinates ∘ u)‖^2 := by
  let S := ∑ u : Fin k → Fin 3 ⊕ Unit, ‖L (GPFilament.energyCoordinates ∘ u)‖^2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let M := (Fintype.card (Fin k → Fin 3 ⊕ Unit) : ℝ) * √S
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have h : ‖L‖ ≤ M := by
    refine ContinuousMultilinearMap.opNorm_le_bound hM fun w ↦ ?_
    have he : L w = ∑ u : Fin k → Fin 3 ⊕ Unit,
        L (fun j ↦ GPFilament.coordinate (w j) (u j) • GPFilament.energyCoordinates (u j)) := by
      conv_lhs => rw [show w = (fun j ↦ ∑ i, GPFilament.coordinate (w j) i • GPFilament.energyCoordinates i) from
        funext fun j ↦ (GPFilament.coordinate_expansion (w j)).symm]
      exact L.toMultilinearMap.map_sum _
    rw [he]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _u : Fin k → Fin 3 ⊕ Unit, (∏ j, ‖w j‖) * √S := by
        apply Finset.sum_le_sum
        intro u _
        rw [L.map_smul_univ, norm_smul, norm_prod]
        have hv : ‖L (GPFilament.energyCoordinates ∘ u)‖ ≤ √S := by
          apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
          rw [Real.sq_sqrt hS]
          exact Finset.single_le_sum (f := fun z ↦ ‖L (GPFilament.energyCoordinates ∘ z)‖^2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)
        exact mul_le_mul (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun j _ ↦
          GPFilament.coordinate_bound (w j) (u j))) hv (norm_nonneg _) (by positivity)
      _ = _ := by simp [M]; ring
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by dsimp only [M]; rw [mul_pow, Real.sq_sqrt hS])

private theorem bandInverse_sobolev {K : Set ℝ³} (hK : IsCompact K) {T : ℝ} (hT : 0 < T)
    {g : P → ℂ} (hg : ContDiff ℝ ∞ g) (hs : ∀ ξ ∉ K, ∀ t, g (ξ,t) = 0) :
    IsSlabSobolev T (curry (bandInverse K g)) := by
  have hf := bandInverse_smooth hK hg
  refine ⟨hf.contDiffOn, fun k ↦ ?_⟩
  let N := (Fintype.card (Fin k → Fin 3 ⊕ Unit) : ℝ)^2
  let G (u : Fin k → Fin 3 ⊕ Unit) := bandJet k (GPFilament.energyCoordinates ∘ u) g
  have hb (u : Fin k → Fin 3 ⊕ Unit) := band_energy_bound hK (T := T)
    (bandJet_smooth hg (GPFilament.energyCoordinates ∘ u)) (bandJet_support hs (GPFilament.energyCoordinates ∘ u))
  choose B hB using hb
  refine ⟨N * ∑ u, B u, fun t ht ↦ ?_⟩
  let q (u : Fin k → Fin 3 ⊕ Unit) (x : ℝ³) := ‖bandInverse K (G u) (x,t)‖^2
  have hi : Integrable (fun x ↦ N * ∑ u, q u x) :=
    (integrable_finsetSum Finset.univ fun u _ ↦ (hB u t ht).1).const_mul _
  have hdom (x : ℝ³) : ‖slabJet T k (curry (bandInverse K g)) x t‖^2 ≤ N * ∑ u, q u x := by
    change ‖iteratedFDerivWithin ℝ k (bandInverse K g) (slab T) (x,t)‖^2 ≤ _
    rw [jet_of_extension hT (F := bandInverse K g) hf (fun _ _ ↦ rfl) k ⟨mem_univ _,ht⟩]
    simpa only [N,q,G,bandJet_eval hK hg] using norm_spacetime_jet_sq (iteratedFDeriv ℝ k (bandInverse K g) (x,t))
  obtain ⟨hj,hj'⟩ := square_integral_comparison (slice_continuous (F := curry (bandInverse K g))
    hT hf.contDiffOn k ht).aestronglyMeasurable hi hdom
  refine ⟨hj,hj'.trans ?_⟩
  rw [integral_const_mul, integral_finsetSum Finset.univ fun u _ ↦ (hB u t ht).1]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ (hB u t ht).2) (sq_nonneg _)

end GPFilament.Schrodinger

end
