/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.SchrodingerCompactData
import all GPFilament.Analysis.SchrodingerBandBounds
import all GPFilament.Analysis.SchrodingerEnergyIntegral
import all GPFilament.Analysis.SchrodingerJets
import all GPFilament.Analysis.SobolevJets
import all GPFilament.Analysis.SobolevCutoff
import Mathlib.Analysis.Normed.Operator.Prod

/-! # Uniform approximation by compactly supported sources on the slab -/

@[expose] public section

open MeasureTheory Set Metric Function Filter
open scoped ContDiff Topology

noncomputable section

namespace GPFilament.Schrodinger

open Sobolev

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => ℝ³ × ℝ
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Set.Icc (0 : ℝ) T)

private theorem jet_slice_majorant {T : ℝ} (hT : 0 < T) {F : ℝ³ → ℝ → ℂ}
    (hF : IsSlabSobolev T F) (k : ℕ) :
    ∃ B : ℝ³ → ℝ, Integrable B ∧ ∀ x t, t ∈ Icc 0 T → ‖slabJet T k F x t‖^2 ≤ B x := by
  let L : ℝ := (Fintype.card (Fin k → Fin 3 ⊕ Unit) : ℝ)^2
  let G (u : Fin k → Fin 3 ⊕ Unit) (x : ℝ³) (t : ℝ) := slabJet T k F x t (GPFilament.energyCoordinates ∘ u)
  have hg (u : Fin k → Fin 3 ⊕ Unit) : IsSlabSobolev T (G u) := by
    have hs : ContDiffOn ℝ ∞ (uncurry (G u)) (slab T) := by
      intro p hp
      exact ((hF.1 p hp).iteratedFDerivWithin_right (i := k) (m := ∞) (slab_uniqueDiff hT)
        (by simp) hp).continuousLinearMap_comp
          (ContinuousMultilinearMap.apply ℝ _ ℂ (GPFilament.energyCoordinates ∘ u))
    refine ⟨hs, fun j ↦ ?_⟩
    obtain ⟨B,hB⟩ := hF.2 (k+j)
    refine ⟨B,fun t ht ↦ ?_⟩
    have hprod : (∏ i, ‖(GPFilament.energyCoordinates ∘ u) i‖) = 1 := by
      simp only [comp_apply, GPFilament.coordinate_norm, Finset.prod_const_one]
    have hmaj (x : ℝ³) : ‖slabJet T j (G u) x t‖^2 ≤ ‖slabJet T (k+j) F x t‖^2 := by
      have hh := Sobolev.norm_eval_jet (GPFilament.energyCoordinates ∘ u) (slab_uniqueDiff hT) hF.1
        (show (x,t) ∈ slab T from ⟨mem_univ _,ht⟩) j
      rw [hprod,one_mul] at hh
      exact pow_le_pow_left₀ (norm_nonneg _) hh 2
    obtain ⟨hi,hb⟩ := square_integral_comparison (slice_continuous hT hs j ht).aestronglyMeasurable
      (hB t ht).1 hmaj
    exact ⟨hi,hb.trans (hB t ht).2⟩
  choose D hi hD using fun u : Fin k → Fin 3 ⊕ Unit ↦ square_envelope hT (hg u)
  refine ⟨fun x ↦ L * ∑ u, D u x, (integrable_finsetSum Finset.univ fun u _ ↦ hi u).const_mul L, ?_⟩
  intro x t ht
  exact (norm_spacetime_jet_sq (slabJet T k F x t)).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ hD u x t ht) (sq_nonneg _))

private def cutSource (n : ℕ) (F : ℝ³ → ℝ → ℂ) (x : ℝ³) (t : ℝ) : ℂ :=
  GPFilament.cutoff n x * F x t

private theorem cutoff_slab_bound (b : Bool) (m : ℕ) : ∃ A ≥ 0, ∀ T > 0, ∀ n k, k ≤ m →
    ∀ x t, t ∈ Icc 0 T → ‖slabJet T k (fun x _ ↦ GPFilament.weight b n x) x t‖ ≤ A := by
  obtain ⟨A,hA,h⟩ := GPFilament.weight_bound m
  refine ⟨A,hA,fun T hT n k hk x t ht ↦ ?_⟩
  let f := GPFilament.weight b n
  let L := ContinuousLinearMap.fst ℝ ℝ³ ℝ
  have hf : ContDiff ℝ ∞ f := GPFilament.weight_smooth b n
  have hh : ContDiff ℝ ∞ (f ∘ L) := hf.comp L.contDiff
  change ‖iteratedFDerivWithin ℝ k (f ∘ L) (slab T) (x,t)‖ ≤ _
  rw [jet_of_extension hT (F := f ∘ L) hh (fun _ _ ↦ rfl) k ⟨mem_univ _,ht⟩,
    L.iteratedFDeriv_comp_right hf (x,t) (by simp)]
  refine ((iteratedFDeriv ℝ k f x).norm_compContinuousLinearMap_le (fun _ ↦ L)).trans ?_
  have hn : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ℝ ℝ³ ℝ
  have hprod : (∏ _i : Fin k, ‖L‖) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ hn)
  exact (mul_le_of_le_one_right (norm_nonneg _) hprod).trans (h b n k hk x)

private theorem cutoff_error_uniform {T : ℝ} (hT : 0 < T) {F : ℝ³ → ℝ → ℂ}
    (hF : IsSlabSobolev T F) (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ N, ∀ n ≥ N, SlabBound T k η (F - cutSource n F) := by
  obtain ⟨A,hA,h⟩ := cutoff_slab_bound false k
  choose B hB hbound using fun j : ℕ ↦ jet_slice_majorant hT hF j
  let S (x : ℝ³) := ∑ j ∈ Finset.range (k+1), B j x
  have hS (x : ℝ³) : 0 ≤ S x := Finset.sum_nonneg fun j _ ↦
    (sq_nonneg _).trans (hbound j x 0 ⟨le_rfl,hT.le⟩)
  let C := (2:ℝ)^k*A
  let d (x : ℝ³) := C^2 * S x
  have hd : Integrable d := (integrable_finsetSum (Finset.range (k+1)) fun j _ ↦ hB j).const_mul (C^2)
  let R (n : ℕ) : Set ℝ³ := {x | (n:ℝ)+1 ≤ ‖x‖}
  have hR (n : ℕ) : MeasurableSet (R n) := (isClosed_le continuous_const continuous_norm).measurableSet
  have hlim : Tendsto (fun n ↦ ∫ x, (R n).indicator d x) atTop (𝓝 0) := by
    have hzero : (∫ x : ℝ³, (0:ℝ)) = 0 := integral_zero _ _
    rw [← hzero]
    refine tendsto_integral_filter_of_dominated_convergence (l := (atTop : Filter ℕ))
      (fun x ↦ ‖d x‖) ?_ ?_ hd.norm ?_
    · exact .of_forall fun n ↦ (hd.indicator (hR n)).aestronglyMeasurable
    · exact .of_forall fun n ↦ .of_forall fun x ↦ by by_cases h : x ∈ R n <;> simp [h]
    · refine .of_forall fun x ↦ tendsto_const_nhds.congr' ?_
      obtain ⟨N,hN⟩ := exists_nat_gt ‖x‖
      filter_upwards [eventually_ge_atTop N] with n hn
      have hh : (N:ℝ) ≤ n := by exact_mod_cast hn
      exact (indicator_of_notMem (show x ∉ R n from fun hx ↦ by
        change (n:ℝ)+1 ≤ ‖x‖ at hx
        linarith) d).symm
  obtain ⟨N,hN⟩ := ((tendsto_order.mp hlim).2 η hη).exists
  refine ⟨N, fun n hn t ht ↦ ?_⟩
  let E := F - cutSource n F
  let f (x : ℝ³) (_ : ℝ) := 1 - GPFilament.cutoff n x
  have hf : ContDiff ℝ ∞ (uncurry f) := (GPFilament.weight_smooth false n).comp contDiff_fst
  have he : E = f*F := by
    funext x t
    change F x t - GPFilament.cutoff n x * F x t = (1 - GPFilament.cutoff n x) * F x t
    ring
  have hE : ContDiffOn ℝ ∞ (uncurry E) (slab T) := he.symm ▸ hf.contDiffOn.mul hF.1
  have hp (x : ℝ³) : ‖slabJet T k E x t‖ ≤ C * √(S x) := by
    rw [he]
    refine (norm_iteratedFDerivWithin_mul_le hf.contDiffOn hF.1 (slab_uniqueDiff hT)
      (show (x,t) ∈ slab T from ⟨mem_univ x,ht⟩) (by simp)).trans ?_
    calc
      _ ≤ ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * (A * √(S x)) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' : j ≤ k := by simpa using Finset.mem_range.mp hj
        rw [← mul_assoc]
        gcongr
        · exact h T hT n j hj' x t ht
        · apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
          rw [Real.sq_sqrt (hS x)]
          exact (hbound (k-j) x t ht).trans (Finset.single_le_sum (f := fun i ↦ B i x)
            (fun i _ ↦ (sq_nonneg _).trans (hbound i x t ht)) (Finset.mem_range.mpr (by omega)))
      _ = _ := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
        push_cast
        dsimp [C]
        ring
  have hdom (x : ℝ³) : ‖slabJet T k E x t‖^2 ≤ (R N).indicator d x := by
    by_cases hx : x ∈ R N
    · rw [indicator_of_mem hx]
      exact (pow_le_pow_left₀ (norm_nonneg _) (hp x) 2).trans_eq (by dsimp [d]; rw [mul_pow,Real.sq_sqrt (hS x)])
    · rw [indicator_of_notMem hx]
      have hN' : ‖x‖ < (N:ℝ)+1 := lt_of_not_ge hx
      have hh : (N:ℝ) ≤ n := by exact_mod_cast hn
      have hx' : ‖x‖ < (n:ℝ)+1 := by linarith
      have hzero : uncurry E =ᶠ[𝓝[slab T] (x,t)] (0 : P → ℂ) := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_fst.norm continuous_const).mem_nhds hx')]
          with p hp
        change ‖p.1‖ < (n:ℝ)+1 at hp
        change F p.1 p.2 - GPFilament.cutoff n p.1 * F p.1 p.2 = 0
        rw [GPFilament.cutoff_one hp,one_mul,sub_self]
      change ‖iteratedFDerivWithin ℝ k (uncurry E) (slab T) (x,t)‖^2 ≤ 0
      rw [hzero.iteratedFDerivWithin_eq (hzero.eq_of_nhdsWithin ⟨mem_univ _,ht⟩)]
      simp
  obtain ⟨hi,hb⟩ := square_integral_comparison (slice_continuous hT hE k ht).aestronglyMeasurable
    (hd.indicator (hR N)) hdom
  exact ⟨hi,hb.trans hN.le⟩

private theorem cutSource_sobolev {T : ℝ} (hT : 0 < T) (n : ℕ) {F : ℝ³ → ℝ → ℂ}
    (hF : IsSlabSobolev T F) : IsSlabSobolev T (cutSource n F) := by
  let a (x : ℝ³) (_ : ℝ) := GPFilament.cutoff n x
  have ha : IsSlabBounded T a := by
    refine ⟨((GPFilament.cutoff_smooth n).comp contDiff_fst).contDiffOn, fun k ↦ ?_⟩
    obtain ⟨A,_,h⟩ := cutoff_slab_bound true k
    exact ⟨A,h T hT n k le_rfl⟩
  exact (slab_products hT ha hF hF).1

end GPFilament.Schrodinger

end
