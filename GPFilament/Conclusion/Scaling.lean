/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Basic.Equation
public import GPFilament.Conclusion.NonlinearAlgebra
import all GPFilament.Analysis.SchrodingerJets

/-! # Spatial scaling of the rescaled residual -/

@[expose] public section

open MeasureTheory Set Function InnerProductSpace
open scoped ContDiff Laplacian Real

noncomputable section

namespace GPFilament

open Sobolev Schrodinger

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => ℝ³ × ℝ
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Icc (0 : ℝ) T)

private theorem integrable_scaled {g : ℝ³ → ℝ} (hg : Integrable g) {d : ℝ} (hd : 0 < d) :
    Integrable (fun x ↦ g (d • x)) := by
  let e := (Homeomorph.smul (isUnit_iff_ne_zero.mpr hd.ne').unit : ℝ³ ≃ₜ ℝ³).toMeasurableEquiv
  have he : (volume : Measure ℝ³).map e =
      ENNReal.ofReal |(d ^ Module.finrank ℝ ℝ³)⁻¹| • volume :=
    Measure.map_addHaar_smul volume hd.ne'
  exact e.measurableEmbedding.integrable_map_iff.mp
    (he ▸ hg.smul_measure ENNReal.ofReal_ne_top)

private def dilateSlab (d : ℝ) : P →L[ℝ] P :=
  (d • ContinuousLinearMap.fst ℝ ℝ³ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ³ ℝ)

private theorem dilateSlab_apply (d : ℝ) (p : P) : dilateSlab d p = (d • p.1,p.2) := rfl

private theorem slab_scale_jet_le {d T : ℝ} (hT : 0 < T) {F : ℝ³ → ℝ → ℂ}
    (hF : ContDiffOn ℝ ∞ (uncurry F) (slab T)) (k : ℕ) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖slabJet T k (fun y s ↦ F (d • y) s) x t‖ ≤
      ‖dilateSlab d‖^k * ‖slabJet T k F (d • x) t‖ := by
  let L := dilateSlab d
  have hL : MapsTo L (slab T) (slab T) := fun p hp ↦ ⟨mem_univ _,hp.2⟩
  have he : Set.preimage L (slab T) = slab T := Set.ext fun p ↦
    ⟨fun hp ↦ ⟨mem_univ _,hp.2⟩,fun hp ↦ ⟨mem_univ _,hp.2⟩⟩
  have hd : UniqueDiffOn ℝ (Set.preimage L (slab T)) := he ▸ slab_uniqueDiff hT
  have hx : L (x,t) ∈ slab T := ⟨mem_univ _,ht⟩
  have h := L.iteratedFDerivWithin_comp_right hF (slab_uniqueDiff hT) hd hx (by simp : (k : ℕ∞ω) ≤ ∞)
  rw [he] at h
  change slabJet T k (fun y s ↦ F (d • y) s) x t =
      (slabJet T k F (d • x) t).compContinuousLinearMap (fun _ ↦ L) at h
  rw [h]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,mul_comm] using
    (slabJet T k F (d • x) t).norm_compContinuousLinearMap_le (fun _ ↦ L)

/-- Spatial dilation preserves the smooth Sobolev and bounded classes on a slab. -/
theorem slab_scale {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T) {F : ℝ³ → ℝ → ℂ} :
    (IsSlabSobolev T F → IsSlabSobolev T (fun x t ↦ F (ε • x) t)) ∧
    (IsSlabBounded T F → IsSlabBounded T (fun x t ↦ F (ε • x) t)) := by
  have hs (h : ContDiffOn ℝ ∞ (uncurry F) (slab T)) :
      ContDiffOn ℝ ∞ (uncurry fun x t ↦ F (ε • x) t) (slab T) :=
    h.comp (dilateSlab ε).contDiff.contDiffOn (fun p hp ↦ ⟨mem_univ _,hp.2⟩)
  constructor
  · intro hF
    refine ⟨hs hF.1,fun k ↦ ?_⟩
    obtain ⟨B,hB⟩ := hF.2 k
    let C := ‖dilateSlab ε‖^k
    have hC : 0 ≤ C := by dsimp [C]; positivity
    refine ⟨C^2*((ε^3)⁻¹*B),fun t ht ↦ ?_⟩
    have hi := (integrable_scaled (hB t ht).1 hε).const_mul (C^2)
    have hdom (x : ℝ³) : ‖slabJet T k (fun y s ↦ F (ε • y) s) x t‖^2 ≤
        C^2*‖slabJet T k F (ε • x) t‖^2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (slab_scale_jet_le hT hF.1 k x ht) _).trans_eq (mul_pow _ _ _)
    obtain ⟨hj,hj'⟩ := square_integral_comparison
      (slice_continuous hT (hs hF.1) k ht).aestronglyMeasurable hi hdom
    refine ⟨hj,hj'.trans ?_⟩
    rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume
      (fun x : ℝ³ ↦ ‖slabJet T k F x t‖^2) ε (hR := hε.le)]
    simp only [finrank_euclideanSpace_fin,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB t ht).2 (by positivity)) (sq_nonneg _)
  · intro hF
    refine ⟨hs hF.1,fun k ↦ ?_⟩
    obtain ⟨B,hB⟩ := hF.2 k
    exact ⟨‖dilateSlab ε‖^k*B,fun x t ht ↦
      (slab_scale_jet_le hT hF.1 k x ht).trans (mul_le_mul_of_nonneg_left (hB (ε • x) t ht) (by positivity))⟩

/-- The order-k derivative has the L² dilation factor in dimension three. -/
theorem scaled_jet {ε : ℝ} (hε : 0 < ε) {f : ℝ³ → ℂ} (hf : IsSobolevSmooth f) (k : ℕ) :
    √(∫ x, ‖iteratedFDeriv ℝ k (fun y ↦ f (ε • y)) x‖^2) =
      ε^((k:ℝ)-3/2)*√(∫ x, ‖iteratedFDeriv ℝ k f x‖^2) := by
  have hh (x : ℝ³) : ‖iteratedFDeriv ℝ k (fun y ↦ f (ε • y)) x‖^2 =
      (ε^k)^2*‖iteratedFDeriv ℝ k f (ε • x)‖^2 := by
    rw [iteratedFDeriv_comp_const_smul ε (hf.1.of_le (by simp)),norm_smul,Real.norm_of_nonneg (pow_nonneg hε.le _),mul_pow]
  simp_rw [hh]
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume
    (fun x : ℝ³ ↦ ‖iteratedFDeriv ℝ k f x‖^2) ε (hR := hε.le)]
  simp only [finrank_euclideanSpace_fin,smul_eq_mul]
  have hr : √((ε^3)⁻¹) = ε^(-(3/2):ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast ε 3,← Real.rpow_neg hε.le,← Real.rpow_mul hε.le]
    congr 1
    norm_num
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (pow_nonneg hε.le _),
    Real.sqrt_mul (by positivity),hr,← mul_assoc,← Real.rpow_natCast ε k,← Real.rpow_add hε]
  congr 2

private theorem scaled_residual_eq {ε T : ℝ} {u : ℝ³ → ℝ → ℂ}
    (hu : ContDiffOn ℝ ∞ (uncurry u) (slab T)) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    rescaledResidual (ε^2*|Real.log ε|) T (fun y s ↦ u (ε • y) s) x t =
      gpResidual ε T u (ε • x) t := by
  have hs : ContDiff ℝ ∞ (u · t) := contDiffOn_univ.mp
    (hu.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun x _ ↦ ⟨mem_univ _,ht⟩))
  have hlap : (Δ fun y ↦ u (ε • y) t) x = ε^2 • (Δ (u · t)) (ε • x) := by
    rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [iteratedFDeriv_comp_const_smul ε (hs.of_le (by simp)),smul_apply]
  unfold rescaledResidual gpResidual
  rw [hlap]
  simp only [Complex.real_smul]
  ring

/-- The rescaled residual is the original residual composed with the spatial dilation. -/
theorem scaled_residual {ε T : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (_hT : 0 < T) {u : ℝ³ → ℝ → ℂ}
    (hu : ContDiffOn ℝ ∞ (uncurry u) (univ ×ˢ Icc 0 T)) :
    (∀ x, ∀ t ∈ Icc 0 T, rescaledResidual (ε^2*|Real.log ε|) T (fun y s ↦ u (ε • y) s) x t =
      gpResidual ε T u (ε • x) t) ∧
    ∀ (m : ℕ), ∀ t ∈ Icc 0 T, IsSobolevSmooth (gpResidual ε T u · t) →
      hNorm m (rescaledResidual (ε^2*|Real.log ε|) T (fun y s ↦ u (ε • y) s) · t) ≤
        ε^(-(3/2):ℝ)*hNorm m (gpResidual ε T u · t) := by
  refine ⟨fun x t ht ↦ scaled_residual_eq hu x ht,fun m t ht hf ↦ ?_⟩
  let f := (gpResidual ε T u · t)
  rw [show (rescaledResidual (ε^2*|Real.log ε|) T (fun y s ↦ u (ε • y) s) · t) = (fun x ↦ f (ε • x)) from
    funext fun x ↦ scaled_residual_eq hu x ht]
  unfold hNorm
  rw [← Real.sqrt_sq (Real.rpow_nonneg hε.le _),← Real.sqrt_mul (sq_nonneg _),Finset.mul_sum]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro k hk
  let A := ∫ x : ℝ³, ‖iteratedFDeriv ℝ k (fun y ↦ f (ε • y)) x‖^2
  let B := ∫ x : ℝ³, ‖iteratedFDeriv ℝ k f x‖^2
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  have h := scaled_jet hε hf k
  change √A = _ at h
  change A ≤ (ε^(-(3/2):ℝ))^2*B
  have h' : √A ≤ ε^(-(3/2):ℝ)*√B := by
    rw [h]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by have := Nat.cast_nonneg (α := ℝ) k; linarith))
      (Real.sqrt_nonneg _)
  have he := pow_le_pow_left₀ (Real.sqrt_nonneg _ ) h' 2
  rwa [Real.sq_sqrt hA,mul_pow,Real.sq_sqrt hB] at he

end GPFilament

end
