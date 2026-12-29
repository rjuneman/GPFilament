/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TerminalTubeSpatialOps
import GPFilament.Approximation.CalculusJets
import GPFilament.Approximation.ChartMotionModel
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Sums and normal cutoffs of terminal tube jets -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.TerminalTube

open PhaseKernel ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem time_iter_smooth {T : ℝ} (hT : 0 < T) {D : Set ℝ²} (hD : IsOpen D)
    {f : (ℝ × ℝ) → ℝ² → E} (hf : ContDiffOn ℝ ∞ (uncurry f) (uSet (Icc 0 T) ×ˢ D))
    (q : ℕ) :
    ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ) × ℝ² ↦
      iteratedDerivWithin q (fun t ↦ f (p.1.1,t) p.2) (Icc 0 T) p.1.2) (uSet (Icc 0 T) ×ˢ D) := by
  induction q generalizing f with
  | zero => exact hf
  | succ q ih =>
    simpa only [iteratedDerivWithin_succ', timeOp] using ih (timeOp_smooth hT hD hf)

theorem slice_spatial_smooth {T t s : ℝ} (hT : 0 < T) {D : Set ℝ²} (hD : IsOpen D)
    {f : (ℝ × ℝ) → ℝ² → E} (hf : ContDiffOn ℝ ∞ (uncurry f) (uSet (Icc 0 T) ×ˢ D))
    (ht : t ∈ Icc 0 T) (k q : ℕ) :
    ContDiffOn ℝ ∞ (fun y ↦ iteratedDeriv k
      (fun s ↦ iteratedDerivWithin q (fun t ↦ f (s,t) y) (Icc 0 T) t) s) D := by
  let V := (Icc 0 T) ×ˢ D
  let H (p : ℝ × (ℝ × ℝ²)) := iteratedDerivWithin q (fun u ↦ f (p.1,u) p.2.2)
    (Icc 0 T) p.2.1
  have hc : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ²) ↦ ((p.1,p.2.1),p.2.2)) := by fun_prop
  have hH : ContDiffOn ℝ ∞ H (univ ×ˢ V) :=
    (time_iter_smooth hT hD hf q).comp hc.contDiffOn
      (fun _ hp ↦ ⟨⟨hp.1,hp.2.1⟩,hp.2.2⟩)
  have hS := ChartMotion.spatial_iterate_smooth ((uniqueDiffOn_Icc hT).prod hD.uniqueDiffOn) hH k
  have ha : ContDiff ℝ ∞ (fun y : ℝ² ↦ (s,t,y)) :=
    contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
  exact hS.comp ha.contDiffOn (fun _ hy ↦ ⟨mem_univ _,ht,hy⟩)

theorem tubeJet_add {T t s : ℝ} (hT : 0 < T) {D : Set ℝ²} (hD : IsOpen D)
    {f g : (ℝ × ℝ) → ℝ² → E}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (uSet (Icc 0 T) ×ˢ D))
    (hg : ContDiffOn ℝ ∞ (uncurry g) (uSet (Icc 0 T) ×ˢ D))
    (ht : t ∈ Icc 0 T) {y : ℝ²} (hy : y ∈ D) (i k q : ℕ) :
    tubeJet T (fun s z t ↦ f (s,t) z + g (s,t) z) i k q s y t =
      tubeJet T (fun s z t ↦ f (s,t) z) i k q s y t +
      tubeJet T (fun s z t ↦ g (s,t) z) i k q s y t := by
  rw [tubeJet_spatial_slice (f := fun p z ↦ f p z + g p z) hT hD (hf.add hg) ht hy,
    tubeJet_spatial_slice hT hD hf ht hy, tubeJet_spatial_slice hT hD hg ht hy]
  let F (z : ℝ²) := iteratedDeriv k (fun u ↦ iteratedDerivWithin q
    (fun v ↦ f (u,v) z) (Icc 0 T) t) s
  let G (z : ℝ²) := iteratedDeriv k (fun u ↦ iteratedDerivWithin q
    (fun v ↦ g (u,v) z) (Icc 0 T) t) s
  have hF := slice_spatial_smooth (s := s) hT hD hf ht k q
  have hG := slice_spatial_smooth (s := s) hT hD hg ht k q
  have he : EqOn (fun z ↦ iteratedDeriv k (fun u ↦ iteratedDerivWithin q
      (fun v ↦ f (u,v) z + g (u,v) z) (Icc 0 T) t) s) (F + G) D := by
    intro z hz
    have hF' : ContDiff ℝ ∞ (fun u ↦ iteratedDerivWithin q (fun v ↦ f (u,v) z) (Icc 0 T) t) :=
      contDiffOn_univ.mp ((time_iter_smooth hT hD hf q).comp
        ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const).contDiffOn
        (fun _ _ ↦ ⟨⟨mem_univ _,ht⟩,hz⟩))
    have hG' : ContDiff ℝ ∞ (fun u ↦ iteratedDerivWithin q (fun v ↦ g (u,v) z) (Icc 0 T) t) :=
      contDiffOn_univ.mp ((time_iter_smooth hT hD hg q).comp
        ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const).contDiffOn
        (fun _ _ ↦ ⟨⟨mem_univ _,ht⟩,hz⟩))
    have hline (u : ℝ) : ContDiff ℝ ∞ (fun v : ℝ ↦ ((u,v),z)) :=
      (contDiff_const.prodMk contDiff_id).prodMk contDiff_const
    have htime (u : ℝ) : iteratedDerivWithin q (fun v ↦ f (u,v) z + g (u,v) z) (Icc 0 T) t =
        iteratedDerivWithin q (fun v ↦ f (u,v) z) (Icc 0 T) t +
        iteratedDerivWithin q (fun v ↦ g (u,v) z) (Icc 0 T) t :=
      by
        have hFa : ContDiffOn ℝ ∞ (fun v ↦ f (u,v) z) (Icc 0 T) :=
          hf.comp (hline u).contDiffOn (fun _ hv ↦ ⟨⟨mem_univ _,hv⟩,hz⟩)
        have hGa : ContDiffOn ℝ ∞ (fun v ↦ g (u,v) z) (Icc 0 T) :=
          hg.comp (hline u).contDiffOn (fun _ hv ↦ ⟨⟨mem_univ _,hv⟩,hz⟩)
        exact iteratedDerivWithin_fun_add ht (uniqueDiffOn_Icc hT)
          ((hFa t ht).of_le (by simp)) ((hGa t ht).of_le (by simp))
    change iteratedDeriv k (fun u ↦ iteratedDerivWithin q
      (fun v ↦ f (u,v) z + g (u,v) z) (Icc 0 T) t) s = F z + G z
    rw [funext htime]
    exact iteratedDeriv_add (hF'.contDiffAt.of_le (by simp)) (hG'.contDiffAt.of_le (by simp))
  rw [← iteratedFDerivWithin_of_isOpen i hD hy, he.iteratedFDerivWithin i hy,
    iteratedFDerivWithin_add_apply ((hF y hy).of_le (by simp)) ((hG y hy).of_le (by simp))
      hD.uniqueDiffOn hy, iteratedFDerivWithin_of_isOpen i hD hy,
    iteratedFDerivWithin_of_isOpen i hD hy]

theorem tubeJet_cutoff {T t s : ℝ} (hT : 0 < T) {D : Set ℝ²} (hD : IsOpen D)
    {f : (ℝ × ℝ) → ℝ² → ℝ} {a : ℝ² → ℝ}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (uSet (Icc 0 T) ×ˢ D)) (ha : ContDiffOn ℝ ∞ a D)
    (ht : t ∈ Icc 0 T) {y : ℝ²} (hy : y ∈ D) (i k q : ℕ) {A B : ℝ}
    (hA : ∀ j ≤ i, ‖iteratedFDeriv ℝ j a y‖ ≤ A)
    (hB : ∀ j ≤ i, ‖tubeJet T (fun s y t ↦ f (s,t) y) j k q s y t‖ ≤ B) :
    ‖tubeJet T (fun s y t ↦ a y * f (s,t) y) i k q s y t‖ ≤ (2 : ℝ)^i * A * B := by
  have hAF : ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ) × ℝ² ↦ a p.2 * f p.1 p.2)
      (uSet (Icc 0 T) ×ˢ D) :=
    (ha.comp (s := uSet (Icc 0 T) ×ˢ D) contDiff_snd.contDiffOn (fun _ hp ↦ hp.2)).mul hf
  rw [tubeJet_spatial_slice (f := fun p z ↦ a z * f p z) hT hD hAF ht hy]
  let F (z : ℝ²) := iteratedDeriv k (fun u ↦ iteratedDerivWithin q
    (fun v ↦ f (u,v) z) (Icc 0 T) t) s
  have hF := slice_spatial_smooth (s := s) hT hD hf ht k q
  have he : (fun z ↦ iteratedDeriv k (fun u ↦ iteratedDerivWithin q
      (fun v ↦ a z * f (u,v) z) (Icc 0 T) t) s) = fun z ↦ a z * F z := by
    funext z
    simp only [iteratedDerivWithin_const_mul_field, iteratedDeriv_const_mul_field, F]
  rw [he, ← iteratedFDerivWithin_of_isOpen i hD hy]
  have hAN : 0 ≤ A := (norm_nonneg _).trans (hA 0 (Nat.zero_le _))
  have hBN : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _))
  refine (norm_iteratedFDerivWithin_mul_le (ha.of_le (by simp)) (hF.of_le (by simp))
    hD.uniqueDiffOn hy le_rfl).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range (i+1), (i.choose j : ℝ) * A * B := by
      gcongr with j hj
      · rw [iteratedFDerivWithin_of_isOpen _ hD hy]
        exact hA j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      · rw [iteratedFDerivWithin_of_isOpen _ hD hy]
        rw [← tubeJet_spatial_slice hT hD hf ht hy]
        exact hB _ (Nat.sub_le ..)
    _ = _ := by
      simp only [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]

end GPFilament.TerminalTube
