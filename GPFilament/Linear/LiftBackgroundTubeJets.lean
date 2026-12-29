/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftBackgroundMaterial
public import GPFilament.Phase.Quantitative
import GPFilament.Approximation.CalculusJets
import GPFilament.Linear.TerminalOuterGeometry
import GPFilament.Linear.TerminalTubeDilation
import GPFilament.Linear.TerminalTubeSpatialOps

/-! # Joint jets from mixed bounds in the tubular variables -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.LiftBackground

open PhaseKernel ProfileUpdate SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²
local notation "AxisSlab" T => (Set.prod (univ : Set ℝ) (Icc (0 : ℝ) T))

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem tube_reorder {T : ℝ} {D : Set ℝ²} {f : ℝ → ℝ² → ℝ → E}
    (hf : ContDiffOn ℝ ∞ (fun p : Q × ℝ ↦ f p.1.1 p.1.2 p.2)
      ((univ ×ˢ D) ×ˢ Icc 0 T)) :
    ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ) × ℝ² ↦ f p.1.1 p.2 p.1.2) ((AxisSlab T) ×ˢ D) := by
  have hc : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ² ↦ ((p.1.1,p.2),p.1.2)) := by fun_prop
  exact hf.comp hc.contDiffOn (fun _ hp ↦ ⟨⟨hp.1.1,hp.2⟩,hp.1.2⟩)

theorem tube_time_jet_smooth {T : ℝ} (hT : 0 < T) {D : Set ℝ²} (hD : IsOpen D)
    {f : ℝ → ℝ² → ℝ → E}
    (hf : ContDiffOn ℝ ∞ (fun p : Q × ℝ ↦ f p.1.1 p.1.2 p.2)
      ((univ ×ˢ D) ×ˢ Icc 0 T)) :
    ContDiffOn ℝ ∞ (fun p : Q × ℝ ↦ derivWithin (f p.1.1 p.1.2) (Icc 0 T) p.2)
      ((univ ×ˢ D) ×ˢ Icc 0 T) := by
  have H := TerminalTube.timeOp_smooth (f := fun p y ↦ f p.1 y p.2) hT hD (tube_reorder hf)
  have hc : ContDiff ℝ ∞ (fun p : Q × ℝ ↦ ((p.1.1,p.2),p.1.2)) := by fun_prop
  exact H.comp hc.contDiffOn (fun _ hp ↦ ⟨⟨hp.1.1,hp.2⟩,hp.1.2⟩)

theorem tubeJet_dilate {T t s a : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T)
    {D : Set ℝ²} (hD : IsOpen D) {f : ℝ → ℝ² → ℝ → E}
    (hf : ContDiffOn ℝ ∞ (fun p : Q × ℝ ↦ f p.1.1 p.1.2 p.2)
      ((univ ×ˢ D) ×ˢ Icc 0 T))
    {y : ℝ²} (hy : a • y ∈ D) (i k q : ℕ) :
    tubeJet T (fun s y t ↦ f s (a • y) t) i k q s y t =
      a ^ i • tubeJet T f i k q s (a • y) t :=
  TerminalTube.tubeJet_normal_dilate (f := fun p y ↦ f p.1 y p.2) hT ht hD
    (tube_reorder hf) a hy i k q

theorem tube_pair_bound {T A : ℝ} (hT : 0 < T) (hA : 0 ≤ A) {D : Set ℝ²} (hD : IsOpen D)
    {f : ℝ → ℝ² → ℝ → E}
    (hf : ContDiffOn ℝ ∞ (fun p : Q × ℝ ↦ f p.1.1 p.1.2 p.2)
      ((univ ×ˢ D) ×ˢ Icc 0 T))
    (hMixed : ∀ i k q, i ≤ 2 → i+k ≤ 3 → q ≤ 2 → ∀ s y t, y ∈ D → t ∈ Icc 0 T →
        ‖tubeJet T f i k q s y t‖ ≤ A) :
    JetBound 2 ((univ ×ˢ D) ×ˢ Icc 0 T) (fun p : Q × ℝ ↦ f p.1.1 p.1.2 p.2) (16*A) := by
  let V : Set (Q × ℝ) := (univ ×ˢ D) ×ˢ Icc 0 T
  let S := AxisSlab T
  let M (p : ℝ × ℝ) (y : ℝ²) := f p.1 y p.2
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have hV : UniqueDiffOn ℝ V := (uniqueDiffOn_univ.prod hD.uniqueDiffOn).prod (uniqueDiffOn_Icc hT)
  have hM : ContDiffOn ℝ ∞ (uncurry M) (S ×ˢ D) := tube_reorder hf
  let B : Q × ℝ →L[ℝ] (ℝ × ℝ) × ℝ² :=
    (((ContinuousLinearMap.fst ℝ ℝ ℝ²).comp (ContinuousLinearMap.fst ℝ Q ℝ)).prod
      (ContinuousLinearMap.snd ℝ Q ℝ)).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ²).comp (ContinuousLinearMap.fst ℝ Q ℝ))
  have hB : ‖B‖ ≤ 1 := B.opNorm_le_bound zero_le_one fun x ↦ by
    change max (max ‖x.1.1‖ ‖x.2‖) ‖x.1.2‖ ≤ 1 * max ‖x.1‖ ‖x.2‖
    rw [one_mul]
    exact max_le (max_le (le_max_of_le_left (norm_fst_le x.1)) (le_max_right _ _))
      (le_max_of_le_left (norm_snd_le x.1))
  have hBound (n : ℕ) (hn : n ≤ 2) (s : ℝ) (y : ℝ²) (t : ℝ) (hy : y ∈ D) (ht : t ∈ Icc 0 T) :
      ‖iteratedFDerivWithin ℝ n (uncurry M) (S ×ˢ D) ((s,t),y)‖ ≤ 16*A := by
    have H := joint_jet_bound hS hD hM (v := (s,t)) ⟨mem_univ _,ht⟩ hy n (B := 4*A) (by positivity)
    have h := H (fun j i hji a b ↦ by
      rw [mixed_eval hS hD hM (v := (s,t)) ⟨mem_univ _,ht⟩ hy a b]
      have hN : ‖iteratedFDerivWithin ℝ j (fun z ↦ iteratedFDeriv ℝ i (M z) y) S (s,t)‖ ≤ 4*A := by
        by_cases hj : j = 0
        · subst j
          rw [norm_iteratedFDerivWithin_zero]
          have G := hMixed i 0 0 (by omega) (by omega) (by decide) s y t hy ht
          exact (by simpa only [tubeJet,iteratedDerivWithin_zero,iteratedDeriv_zero,M] using G :
            ‖iteratedFDeriv ℝ i (M (s,t)) y‖ ≤ A).trans (by linarith)
        · let F (s t : ℝ) := iteratedFDeriv ℝ i (M (s,t)) y
          have hF : ContDiffOn ℝ ∞ (uncurry F) S := partial_iterated_smooth hS hD hy hM i
          have H' := TerminalOuter.curve_jet hT hA hF
            (fun k hk q hq s t ht ↦ hMixed i k q (by omega) (by omega) hq s y t hy ht)
          exact H'.bound j (by omega) (s,t) ⟨mem_univ _,ht⟩
      exact ContinuousMultilinearMap.le_of_opNorm_le (ContinuousMultilinearMap.le_of_opNorm_le hN a) b)
    exact h.trans (by
      have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn
      nlinarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ 4*A by positivity)])
  have hJ : JetBound 2 (S ×ˢ D) (uncurry M) (16*A) :=
    ⟨by positivity,hM,by
      rintro n hn ⟨⟨s,t⟩,y⟩ hp
      exact hBound n hn s y t hp.2 hp.1.2⟩
  exact hJ.affine B.toContinuousAffineMap (hS.prod hD.uniqueDiffOn) hV
    (fun p hp ↦ ⟨⟨hp.1.1,hp.2⟩,hp.1.2⟩) hB

theorem spatial_pair_bound {A : ℝ} (hA : 0 ≤ A) {D : Set ℝ²} (hD : IsOpen D)
    {f : ℝ → ℝ² → E} (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ D))
    (hMixed : ∀ i k, i+k ≤ 2 → ∀ s y, y ∈ D →
      ‖iteratedDeriv k (fun s ↦ iteratedFDeriv ℝ i (f s) y) s‖ ≤ A) :
    JetBound 2 (univ ×ˢ D) (uncurry f) (4*A) := by
  refine ⟨by positivity,hf,?_⟩
  rintro n hn ⟨s,y⟩ ⟨hs,hy⟩
  have H := joint_jet_bound uniqueDiffOn_univ hD hf hs hy n hA (fun j i hji a b ↦ by
    rw [mixed_eval uniqueDiffOn_univ hD hf hs hy a b]
    have H : ‖iteratedFDerivWithin ℝ j (fun s ↦ iteratedFDeriv ℝ i (f s) y) univ s‖ ≤ A := by
      rw [iteratedFDerivWithin_univ,norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact hMixed i j (by omega) s y hy
    exact ContinuousMultilinearMap.le_of_opNorm_le (ContinuousMultilinearMap.le_of_opNorm_le H a) b)
  exact H.trans (mul_le_mul_of_nonneg_right (by
    simpa only [show (2:ℝ)^2 = 4 by norm_num] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn) hA)

end

end GPFilament.LiftBackground
