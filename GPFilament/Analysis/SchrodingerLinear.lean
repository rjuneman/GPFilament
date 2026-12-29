/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.SchrodingerBandSolution
import all GPFilament.Analysis.SchrodingerBandBounds
import all GPFilament.Analysis.SchrodingerJets
import all GPFilament.Analysis.FreeEnergy
import all GPFilament.Analysis.Sobolev

/-! # Passing to the limit in the classical slab equation -/

@[expose] public section

open MeasureTheory Set Function Filter InnerProductSpace
open scoped ContDiff Topology ComplexConjugate Laplacian

noncomputable section

namespace GPFilament.Schrodinger

open Sobolev

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => ℝ³ × ℝ
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Set.Icc (0 : ℝ) T)

private theorem time_from_jet {T : ℝ} (hT : 0 < T) {W : ℝ³ → ℝ → ℂ}
    (hW : ContDiffOn ℝ ∞ (uncurry W) (slab T)) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    derivWithin (W x) (Icc 0 T) t = slabJet T 1 W x t (fun _ ↦ timeDir) := by
  rw [(time_hasDeriv hT hW x ht).derivWithin (uniqueDiffOn_Icc hT t ht)]
  exact (iteratedFDerivWithin_one_apply (f := uncurry W) (slab_uniqueDiff hT (x,t) ⟨mem_univ _,ht⟩) (fun _ ↦ timeDir)).symm

private theorem lap_from_jet {T : ℝ} (hT : 0 < T) {W : ℝ³ → ℝ → ℂ}
    (hW : ContDiffOn ℝ ∞ (uncurry W) (slab T)) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (Δ (W · t)) x = ∑ i, slabJet T 2 W x t ![spaceDir i,spaceDir i] := by
  obtain ⟨G,hG,he⟩ := extend_slab hT hW
  rw [laplacian_slice hT hW x ht]
  apply Finset.sum_congr rfl
  intro i _
  let v := spaceDir i
  have hh : ContDiff ℝ ∞ (fun p ↦ fderiv ℝ G p v) :=
    (hG.fderiv_right (by simp)).clm_apply contDiff_const
  have hd : EqOn (uncurry (dir T v W)) (fun p ↦ fderiv ℝ G p v) (slab T) :=
    fun p hp ↦ dir_of_extension hT v hG he hp
  rw [dir_of_extension hT v hh hd (p := (x,t)) ⟨mem_univ _,ht⟩]
  change _ = iteratedFDerivWithin ℝ 2 (uncurry W) (slab T) (x,t) ![v,v]
  rw [jet_of_extension hT hG he 2 ⟨mem_univ _,ht⟩, ← iteratedFDerivWithin_univ,
    iteratedFDerivWithin_two_apply _ uniqueDiffOn_univ (mem_univ _)]
  simp only [fderivWithin_univ, Matrix.cons_val_zero, Matrix.cons_val_one]
  let L := ContinuousLinearMap.apply ℝ ℂ v
  have hD := (L.hasFDerivAt.comp (x,t) ((hG.fderiv_right (m := 1) (by simp)).differentiable
    (by simp) (x,t)).hasFDerivAt).fderiv
  have happly := congrArg (fun A : P →L[ℝ] ℂ ↦ A v) hD
  exact happly

private theorem jet_tendsto_of_slab {T : ℝ} (hT : 0 < T) {W : ℕ → ℝ³ → ℝ → ℂ}
    {U : ℝ³ → ℝ → ℂ} (hW : ∀ n, IsSlabSobolev T (W n)) (hU : IsSlabSobolev T U)
    (hc : ∀ k η, 0 < η → ∃ N, ∀ n ≥ N, SlabBound T k η (W n - U)) (k : ℕ)
    (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Tendsto (fun n ↦ slabJet T k (W n) x t) atTop (𝓝 (slabJet T k U x t)) := by
  obtain ⟨C,hC,h⟩ := slab_jet_sup
  rw [Metric.tendsto_atTop]
  intro ε hε
  let a := (ε/(2*(1+C)))^2
  have hp : 0 < ε/(2*(1+C)) := by positivity
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨N₀,h₀⟩ := hc (k+0) a ha
  obtain ⟨N₁,h₁⟩ := hc (k+1) a ha
  obtain ⟨N₂,h₂⟩ := hc (k+2) a ha
  refine ⟨max N₀ (max N₁ N₂), fun n hn ↦ ?_⟩
  have hbound (j : ℕ) (hj : j ≤ 2) : SlabBound T (k+j) a (W n - U) := by
    interval_cases j
    · exact h₀ n ((le_max_left _ _).trans hn)
    · exact h₁ n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
    · exact h₂ n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  rw [dist_eq_norm, ← slabJet_sub hT (hW n).1 hU.1 k x ht]
  refine (h hT (slab_sub hT (hW n) hU) k hbound x t ht).trans_lt ?_
  dsimp [a]
  rw [Real.sqrt_sq hp.le, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
  nlinarith

/-- The equation is closed under convergence in every slab norm and pointwise convergence
of the forcing. -/
theorem solution_of_slab_limit {c T : ℝ} (hT : 0 < T) {a b F U : ℝ³ → ℝ → ℂ}
    {W G : ℕ → ℝ³ → ℝ → ℂ} (hW : ∀ n, IsSlabSobolev T (W n)) (hU : IsSlabSobolev T U)
    (hc : ∀ k η, 0 < η → ∃ N, ∀ n ≥ N, SlabBound T k η (W n - U))
    (hG : ∀ x t, t ∈ Icc 0 T → Tendsto (fun n ↦ G n x t) atTop (𝓝 (F x t)))
    (he : ∀ n, IsSchrodingerSolution c T a b (G n) (W n)) :
    IsSchrodingerSolution c T a b F U := by
  intro x t ht
  have h0 := jet_tendsto_of_slab hT hW hU hc 0 x ht
  have h1 := jet_tendsto_of_slab hT hW hU hc 1 x ht
  have h2 := jet_tendsto_of_slab hT hW hU hc 2 x ht
  have hv : Tendsto (fun n ↦ W n x t) atTop (𝓝 (U x t)) := by
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ P) ℂ 0
    have he (V : ℝ³ → ℝ → ℂ) : L (slabJet T 0 V x t) = V x t :=
      iteratedFDerivWithin_zero_apply (𝕜 := ℝ) (f := uncurry V) (s := slab T) (x := (x,t)) 0
    have hh := (L.continuous.tendsto (slabJet T 0 U x t)).comp h0
    change Tendsto (fun n ↦ L (slabJet T 0 (W n) x t)) atTop (𝓝 (L (slabJet T 0 U x t))) at hh
    simpa only [he] using hh
  have htime : Tendsto (fun n ↦ derivWithin (W n x) (Icc 0 T) t) atTop
      (𝓝 (derivWithin (U x) (Icc 0 T) t)) := by
    simp_rw [time_from_jet hT (hW _).1 x ht, time_from_jet hT hU.1 x ht]
    exact ((ContinuousMultilinearMap.apply ℝ _ ℂ (fun _ : Fin 1 ↦ timeDir)).continuous.tendsto _).comp h1
  have hlap : Tendsto (fun n ↦ (Δ (W n · t)) x) atTop (𝓝 ((Δ (U · t)) x)) := by
    simp_rw [lap_from_jet hT (hW _).1 x ht, lap_from_jet hT hU.1 x ht]
    apply tendsto_finsetSum
    intro i _
    exact ((ContinuousMultilinearMap.apply ℝ _ ℂ ![spaceDir i,spaceDir i]).continuous.tendsto _).comp h2
  have hz : Tendsto (fun n ↦ conj (W n x t)) atTop (𝓝 (conj (U x t))) :=
    (Complex.conjLIE.continuous.tendsto _).comp hv
  have hsum := (((htime.const_mul (Complex.I * (c:ℂ))).add hlap).add
    (hv.const_mul (a x t))).add (hz.const_mul (b x t))
  exact tendsto_nhds_unique hsum ((hG x t ht).congr' (.of_forall fun n ↦ (he n x t ht).symm))

end GPFilament.Schrodinger

end
