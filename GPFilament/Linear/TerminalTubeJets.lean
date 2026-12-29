/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TerminalTubeField
import GPFilament.Approximation.ModulationTime
import GPFilament.Approximation.ChartMotionModel
import GPFilament.Phase.Derivatives
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Mixed derivatives and normal rescaling for terminal tube symbols -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.TerminalTube

open PhaseKernel ProfileUpdate

set_option maxHeartbeats 1500000

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem axial_time_bound {T s t : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T)
    {G : ℝ × ℝ → E} (hG : ContDiffOn ℝ ∞ G (uSet (Icc 0 T))) (k q : ℕ) :
    ‖iteratedDerivWithin q (fun t ↦ iteratedDeriv k (fun s ↦ G (s,t)) s) (Icc 0 T) t‖ ≤
      ‖iteratedFDerivWithin ℝ (q + k) G (uSet (Icc 0 T)) (s,t)‖ := by
  let I := Icc (0 : ℝ) T
  let A := LinearIsometryEquiv.prodComm ℝ ℝ ℝ
  have hu := uniqueDiffOn_Icc hT
  have hSwap : ContDiffOn ℝ ∞ (G ∘ A) (I ×ˢ univ) :=
    hG.comp A.contDiff.contDiffOn (fun p hp ↦ ⟨hp.2,hp.1⟩)
  let N (u : ℝ) := iteratedFDeriv ℝ k (fun v ↦ G (v,u)) s
  let ev : (ℝ [×k]→L[ℝ] E) →L[ℝ] E :=
    ContinuousMultilinearMap.apply ℝ _ _ (fun _ ↦ 1)
  have he : ‖ev‖ ≤ 1 := ev.opNorm_le_bound zero_le_one (fun F ↦ by
    change ‖F (fun _ ↦ 1)‖ ≤ _
    simpa only [one_mul, norm_one, Finset.prod_const_one, mul_one] using
      F.le_opNorm (fun _ ↦ 1))
  have hs : ContDiffOn ℝ ∞ N I := by
    let B : ((ℝ × ℝ) [×k]→L[ℝ] E) →L[ℝ] (ℝ [×k]→L[ℝ] E) :=
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _ ↦ ContinuousLinearMap.inr ℝ ℝ ℝ)
    have hD := iterated_smooth (hu.prod uniqueDiffOn_univ) hSwap k
    have hM : MapsTo (freezeRight (H := ℝ) s) I (I ×ˢ univ) := fun _ h ↦ ⟨h,mem_univ _⟩
    refine (B.contDiff.comp_contDiffOn (hD.comp (freezeRight s).contDiff.contDiffOn hM)).congr ?_
    intro u hu'
    exact partial_iterated hu isOpen_univ hu' (mem_univ s) (hSwap.of_le (by simp))
  change ‖iteratedDerivWithin q (ev ∘ N) I t‖ ≤ _
  rw [← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
  calc
    _ ≤ ‖iteratedFDerivWithin ℝ q N I t‖ :=
      (ev.norm_iteratedFDerivWithin_comp_left (hs t ht) hu ht (by simp : (q : ℕ∞ω) ≤ ∞)).trans
        (mul_le_of_le_one_left (norm_nonneg _) he)
    _ ≤ ‖iteratedFDerivWithin ℝ (q+k) (G ∘ A) (I ×ˢ univ) (t,s)‖ :=
      mixed_iterated_bound hu isOpen_univ ht (mem_univ s) hSwap q k
    _ = _ := by
      have hset : A ⁻¹' uSet I = I ×ˢ univ := by
        ext p
        simp [A, uSet]
      have h := A.norm_iteratedFDerivWithin_comp_right G (uniqueDiffOn_univ.prod hu)
        (x := (t,s)) (show (s,t) ∈ uSet I from ⟨mem_univ _,ht⟩) (q+k)
      rwa [hset] at h

private theorem partial_smooth {T : ℝ} (hT : 0 < T) {D : Set ℝ²} (hD : IsOpen D)
    {f : (ℝ × ℝ) → ℝ² → E} (hf : ContDiffOn ℝ ∞ (uncurry f) (uSet (Icc 0 T) ×ˢ D))
    {y : ℝ²} (hy : y ∈ D) (i : ℕ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ iteratedFDeriv ℝ i (f p) y) (uSet (Icc 0 T)) := by
  let U := uSet (Icc 0 T)
  have hU : UniqueDiffOn ℝ U := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  let B : (((ℝ × ℝ) × ℝ²) [×i]→L[ℝ] E) →L[ℝ] (ℝ² [×i]→L[ℝ] E) :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ ↦ ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ²)
  have hJ := iterated_smooth (hU.prod hD.uniqueDiffOn) hf i
  have hA : MapsTo (freezeRight (H := ℝ × ℝ) y) U (U ×ˢ D) :=
    fun p hp ↦ ⟨hp,hy⟩
  exact (B.contDiff.comp_contDiffOn (hJ.comp (freezeRight y).contDiff.contDiffOn hA)).congr
    (fun p hp ↦ partial_iterated hU hD hp hy (hf.of_le (by simp)))

theorem tubeJet_bound {T t s : ℝ} {D : Set ℝ²} {f : (ℝ × ℝ) → ℝ² → E} {y : ℝ²}
    (hT : 0 < T) (hD : IsOpen D) (hf : ContDiffOn ℝ ∞ (uncurry f) (uSet (Icc 0 T) ×ˢ D)) (ht : t ∈ Icc 0 T)
    (hy : y ∈ D) (i k q : ℕ) :
    ‖tubeJet T (fun s y t ↦ f (s,t) y) i k q s y t‖ ≤
      ‖iteratedFDerivWithin ℝ (q + k + i) (uncurry f) (uSet (Icc 0 T) ×ˢ D) ((s,t),y)‖ :=
  (axial_time_bound hT ht (partial_smooth hT hD hf hy i) k q).trans
    (mixed_iterated_bound (f := uncurry f) (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)) hD
      ⟨mem_univ _,ht⟩ hy hf (q+k) i)

theorem symbol_mixed_bound {T t s B a : ℝ} {D : Set ℝ²} {f : (ℝ × ℝ) → ℝ² → E}
    {y : ℝ²} {m i k q : ℕ} (hT : 0 < T) (hD : IsOpen D)
    (hf : IsSymbol m B a (uSet (Icc 0 T)) D f) (ht : t ∈ Icc 0 T)
    (hy : y ∈ D) (hn : i + k + q ≤ m) :
    ‖tubeJet T (fun s y t ↦ f (s,t) y) i k q s y t‖ ≤ B * (1 + ‖y‖) ^ (a - i : ℝ) := by
  let d := 1 + ‖y‖
  have hd : 0 < d := by dsimp [d]; positivity
  have hU : UniqueDiffOn ℝ (uSet (Icc 0 T)) := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have hP : (s,t) ∈ uSet (Icc 0 T) := ⟨mem_univ _,ht⟩
  have hM := scaled_mixed_bound hU hD hP hy hf.smooth (q + k) i hd
  have hb := hf.bound (s,t) hP y hy (q + k + i) (by omega)
  have hax := axial_time_bound (s := s) hT ht (partial_smooth hT hD hf.smooth hy i) k q
  have hh : d ^ i * ‖tubeJet T (fun s y t ↦ f (s,t) y) i k q s y t‖ ≤ B * d ^ a :=
    (mul_le_mul_of_nonneg_left hax (pow_nonneg hd.le _)).trans (hM.trans hb)
  calc
    _ ≤ B * d ^ a / d ^ i := (le_div_iff₀ (pow_pos hd i)).mpr (by rwa [mul_comm _ (d^i)])
    _ = _ := by rw [mul_div_assoc, ← Real.rpow_natCast d i, ← Real.rpow_sub hd]

theorem slow_time_mixed_bound {T T' c t s : ℝ} {D : Set ℝ²} {f : (ℝ × ℝ) → ℝ² → E}
    {y : ℝ²} (hT : 0 < T) (hT' : 0 < T') (hc : 0 < c) (he : c * T' = T)
    (hD : IsOpen D) (hf : ContDiffOn ℝ ∞ (uncurry f) (uSet (Icc 0 T') ×ˢ D)) (ht : t ∈ Icc 0 T)
    (hy : y ∈ D) (i k q : ℕ) :
    ‖tubeJet T (fun s y t ↦ f (s,t/c) y) i k q s y t‖ ≤
      c⁻¹ ^ q * ‖tubeJet T' (fun s y t ↦ f (s,t) y) i k q s y (t/c)‖ := by
  let g (t : ℝ) := iteratedDeriv k (fun s ↦ iteratedFDeriv ℝ i (f (s,t)) y) s
  let A : ℝ →ᴬ[ℝ] ℝ := ((c⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap
  have hm : MapsTo A (Icc 0 T) (Icc 0 T') := fun u hu ↦ by
    change c⁻¹ * u ∈ Icc 0 T'
    rw [← div_eq_inv_mul]
    exact ModulationTime.div_mem hc he hu
  have hsm := ChartMotion.spatial_iterate_smooth (uniqueDiffOn_Icc hT') (partial_smooth hT' hD hf hy i) k
  have hg : ContDiffOn ℝ ∞ g (Icc 0 T') :=
    hsm.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ ht ↦ ⟨mem_univ _,ht⟩)
  change ‖iteratedDerivWithin q (fun u ↦ g (u/c)) (Icc 0 T) t‖ ≤
    c⁻¹ ^ q * ‖iteratedDerivWithin q g (Icc 0 T') (t/c)‖
  have hEq : (fun u ↦ g (u/c)) = g ∘ A := by
    funext u
    change g (u/c) = g (c⁻¹ * u)
    rw [div_eq_inv_mul]
  have hA : ‖A.contLinear‖ ≤ c⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le) (fun u ↦ ?_)
    change ‖c⁻¹ • u‖ ≤ c⁻¹ * ‖u‖
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
  rw [hEq, ← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
    ← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
  have hAt : A t = t/c := by change c⁻¹ * t = t/c; rw [div_eq_inv_mul]
  calc
    _ ≤ ‖iteratedFDerivWithin ℝ q g (Icc 0 T') (A t)‖ * ‖A.contLinear‖ ^ q :=
      affine_iterated_bound A (uniqueDiffOn_Icc hT') (uniqueDiffOn_Icc hT) hm ht (hg.of_le (by simp))
    _ ≤ _ := by
      rw [hAt, mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hA _) (norm_nonneg _)

end GPFilament.TerminalTube
