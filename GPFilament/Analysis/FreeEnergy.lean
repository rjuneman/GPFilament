/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.SchrodingerEnergyScalar
import all GPFilament.Analysis.SchrodingerEnergyScalar
import all GPFilament.Analysis.SchrodingerEnergyIntegral
import all GPFilament.Analysis.SchrodingerJets
import all GPFilament.Analysis.SobolevJets

/-! # The spatial Sobolev energy estimate for the free Schrödinger equation -/

@[expose] public section

open MeasureTheory Set Function Filter
open scoped ContDiff Topology ComplexConjugate Laplacian Interval

noncomputable section

namespace GPFilament

open Sobolev InnerProductSpace

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => ℝ³ × ℝ
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Set.Icc (0 : ℝ) T)

namespace Schrodinger

private theorem free_iff_dir {c T : ℝ} (hT : 0 < T) {F W : ℝ³ → ℝ → ℂ}
    (hW : ContDiffOn ℝ ∞ (uncurry W) (slab T)) :
    IsSchrodingerSolution c T 0 0 F W ↔ ∀ x t, t ∈ Icc 0 T →
      Complex.I * c * dir T timeDir W x t + ∑ i, dir T (spaceDir i) (dir T (spaceDir i) W) x t = F x t := by
  constructor <;> intro h x t ht
  · have hh := h x t ht
    simpa only [(time_hasDeriv hT hW x ht).derivWithin (uniqueDiffOn_Icc hT t ht),
      laplacian_slice hT hW x ht, Pi.zero_apply, zero_mul, add_zero] using hh
  · simpa only [(time_hasDeriv hT hW x ht).derivWithin (uniqueDiffOn_Icc hT t ht),
      laplacian_slice hT hW x ht, Pi.zero_apply, zero_mul, add_zero] using h x t ht

private theorem free_dir {c T : ℝ} (hT : 0 < T) (v : P) {F W : ℝ³ → ℝ → ℂ}
    (hW : ContDiffOn ℝ ∞ (uncurry W) (slab T))
    (he : IsSchrodingerSolution c T 0 0 F W) :
    IsSchrodingerSolution c T 0 0 (dir T v F) (dir T v W) := by
  apply (free_iff_dir hT (dir_smooth hT v hW)).mpr
  intro x t ht
  let p := (x,t)
  have hp : p ∈ slab T := ⟨mem_univ _,ht⟩
  let g (q : P) := Complex.I * c * dir T timeDir W q.1 q.2
  let u (i : Fin 3) (q : P) := dir T (spaceDir i) (dir T (spaceDir i) W) q.1 q.2
  have hg : ContDiffOn ℝ ∞ g (slab T) := contDiffOn_const.mul (dir_smooth hT timeDir hW)
  have hu (i : Fin 3) : ContDiffOn ℝ ∞ (u i) (slab T) :=
    dir_smooth hT (spaceDir i) (dir_smooth hT (spaceDir i) hW)
  have heq : EqOn (fun q ↦ g q + ∑ i, u i q) (uncurry F) (slab T) :=
    fun q hq ↦ (free_iff_dir hT hW).mp he q.1 q.2 hq.2
  have hd := congrArg (fun L : P →L[ℝ] ℂ ↦ L v) (fderivWithin_congr heq (heq hp))
  have hs : DifferentiableWithinAt ℝ (fun q ↦ ∑ i, u i q) (slab T) p :=
    DifferentiableWithinAt.fun_sum fun i _ ↦ (hu i p hp).differentiableWithinAt (by simp)
  have hD (A : ℝ³ → ℝ → ℂ) (hA : ContDiffOn ℝ ∞ (uncurry A) (slab T)) (w : P) :
      dir T v (dir T w A) x t = dir T w (dir T v A) x t := dir_comm hT v w hA x ht
  change fderivWithin ℝ (g + fun q ↦ ∑ i, u i q) (slab T) p v = _ at hd
  rw [fderivWithin_add (slab_uniqueDiff hT p hp) ((hg p hp).differentiableWithinAt (by simp)) hs,
    fderivWithin_fun_sum (slab_uniqueDiff hT p hp) (fun i _ ↦ (hu i p hp).differentiableWithinAt (by simp))] at hd
  let L := ContinuousLinearMap.apply ℝ ℂ v
  change L (fderivWithin ℝ g (slab T) p + ∑ i, fderivWithin ℝ (u i) (slab T) p) = _ at hd
  rw [map_add, map_sum] at hd
  have hd' : fderivWithin ℝ g (slab T) p v =
      (Complex.I * (c:ℂ)) * dir T v (dir T timeDir W) x t := by
    change fderivWithin ℝ (fun y ↦ (Complex.I * (c:ℂ)) * uncurry (dir T timeDir W) y) (slab T) p v = _
    rw [fderivWithin_const_mul (slab_uniqueDiff hT p hp)
      ((dir_smooth hT timeDir hW p hp).differentiableWithinAt (by simp))]
    rfl
  change fderivWithin ℝ g (slab T) p v + ∑ i, fderivWithin ℝ (u i) (slab T) p v = _ at hd
  rw [hd'] at hd
  change Complex.I * c * dir T v (dir T timeDir W) x t +
    ∑ i, dir T v (dir T (spaceDir i) (dir T (spaceDir i) W)) x t = dir T v F x t at hd
  rw [hD W hW timeDir] at hd
  have hsum : (∑ i, dir T v (dir T (spaceDir i) (dir T (spaceDir i) W)) x t) =
      ∑ i, dir T (spaceDir i) (dir T (spaceDir i) (dir T v W)) x t := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hD (dir T (spaceDir i) W) (dir_smooth hT _ hW) (spaceDir i)]
    have hcon : EqOn (uncurry (dir T v (dir T (spaceDir i) W)))
        (uncurry (dir T (spaceDir i) (dir T v W))) (slab T) :=
      fun q hq ↦ dir_comm hT v (spaceDir i) hW q.1 hq.2
    exact congrArg (fun L : P →L[ℝ] ℂ ↦ L (spaceDir i)) (fderivWithin_congr hcon (hcon hp))
  rwa [hsum] at hd

private def component (T : ℝ) : (k : ℕ) → (Fin k → Fin 3) → (ℝ³ → ℝ → ℂ) → ℝ³ → ℝ → ℂ
  | 0, _, F => F
  | k+1, u, F => component T k (Fin.init u) (dir T (spaceDir (u (Fin.last k))) F)

private theorem component_sobolev {T : ℝ} (hT : 0 < T) {F : ℝ³ → ℝ → ℂ} (hF : IsSlabSobolev T F)
    {k : ℕ} (u : Fin k → Fin 3) : IsSlabSobolev T (component T k u F) := by
  induction k generalizing F with
  | zero => exact hF
  | succ k ih => exact ih (dir_sobolev hT _ (spaceDir_norm _).le hF) (Fin.init u)

private theorem component_free {c T : ℝ} (hT : 0 < T) {F W : ℝ³ → ℝ → ℂ}
    (hW : IsSlabSobolev T W) (he : IsSchrodingerSolution c T 0 0 F W)
    {k : ℕ} (u : Fin k → Fin 3) :
    IsSchrodingerSolution c T 0 0 (component T k u F) (component T k u W) := by
  induction k generalizing F W with
  | zero => exact he
  | succ k ih =>
    exact ih (dir_sobolev hT _ (spaceDir_norm _).le hW) (free_dir hT _ hW.1 he) (Fin.init u)

private theorem component_eval {T : ℝ} (hT : 0 < T) {F : ℝ³ → ℝ → ℂ}
    (hF : ContDiffOn ℝ ∞ (uncurry F) (slab T)) {k : ℕ} (u : Fin k → Fin 3)
    (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    component T k u F x t = iteratedFDeriv ℝ k (F · t) x (spaceBasis ∘ u) := by
  induction k generalizing F x with
  | zero => simp [component, iteratedFDeriv_zero_apply]
  | succ k ih =>
    rw [component, ih (dir_smooth hT _ hF), ← iteratedFDerivWithin_univ (n := k+1),
      iteratedFDerivWithin_succ_apply_right uniqueDiffOn_univ (mem_univ x)]
    simp only [iteratedFDerivWithin_univ]
    let w := spaceBasis (u (Fin.last k))
    let L := ContinuousLinearMap.apply ℝ ℂ w
    have hc : ContDiff ℝ ∞ (fun y : ℝ³ ↦ (y,t)) := contDiff_id.prodMk contDiff_const
    have hs : ContDiff ℝ ∞ (F · t) :=
      contDiffOn_univ.mp (hF.comp hc.contDiffOn (fun y _ ↦ ⟨mem_univ y,ht⟩))
    have hj : ContDiff ℝ ∞ (fderiv ℝ (F · t)) := hs.fderiv_right (by simp)
    have he : (dir T (spaceDir (u (Fin.last k))) F · t) = L ∘ fderiv ℝ (F · t) := by
      funext y
      exact (congrArg (fun A : ℝ³ →L[ℝ] ℂ ↦ A w) (space_hasFDeriv hT hF y ht).fderiv).symm
    rw [he, L.iteratedFDeriv_comp_left hj.contDiffAt (by simp)]
    simp_rw [fderivWithin_univ]
    rfl

private theorem norm_jet_sq_le_basis {k : ℕ} (L : ℝ³ [×k]→L[ℝ] ℂ) :
    ‖L‖^2 ≤ (Fintype.card (Fin k → Fin 3) : ℝ)^2 *
      ∑ u : Fin k → Fin 3, ‖L (spaceBasis ∘ u)‖^2 := by
  let S := ∑ u : Fin k → Fin 3, ‖L (spaceBasis ∘ u)‖^2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let M := (Fintype.card (Fin k → Fin 3) : ℝ) * √S
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have h : ‖L‖ ≤ M := by
    refine ContinuousMultilinearMap.opNorm_le_bound hM fun w ↦ ?_
    have he : L w = ∑ u : Fin k → Fin 3, L (fun j ↦ spaceBasis.repr (w j) (u j) • spaceBasis (u j)) := by
      conv_lhs => rw [show w = (fun j ↦ ∑ i, spaceBasis.repr (w j) i • spaceBasis i) from
        funext fun j ↦ (spaceBasis.sum_repr (w j)).symm]
      exact L.toMultilinearMap.map_sum _
    rw [he]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _u : Fin k → Fin 3, (∏ j, ‖w j‖) * √S := by
        apply Finset.sum_le_sum
        intro u _
        rw [L.map_smul_univ, norm_smul, norm_prod]
        have hv : ‖L (spaceBasis ∘ u)‖ ≤ √S := by
          apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
          rw [Real.sq_sqrt hS]
          exact Finset.single_le_sum (f := fun z ↦ ‖L (spaceBasis ∘ z)‖^2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)
        refine mul_le_mul (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ ?_))
          hv (norm_nonneg _) (by positivity)
        exact (PiLp.norm_apply_le _ _).trans_eq (spaceBasis.repr.norm_map _)
      _ = _ := by simp [M]; ring
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by dsimp only [M]; rw [mul_pow, Real.sq_sqrt hS])

private theorem space_slice_smooth {T : ℝ} (hT : 0 < T) {F : ℝ³ → ℝ → ℂ}
    (hF : IsSlabSobolev T F) {t : ℝ} (ht : t ∈ Icc 0 T) : IsSobolevSmooth (F · t) := by
  have hc : ContDiff ℝ ∞ (fun y : ℝ³ ↦ (y,t)) := contDiff_id.prodMk contDiff_const
  have hs : ContDiff ℝ ∞ (F · t) := contDiffOn_univ.mp (hF.1.comp hc.contDiffOn
    (fun y _ ↦ ⟨mem_univ y,ht⟩))
  refine ⟨hs, fun k ↦ ?_⟩
  exact (square_integral_comparison (hs.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
    ((hF.2 k).choose_spec t ht).1 (fun x ↦ pow_le_pow_left₀ (norm_nonneg _)
      (Sobolev.norm_slice_jet hT ht hF.1 k x) 2)).1

private theorem hNorm_continuous {T : ℝ} (hT : 0 < T) {F : ℝ³ → ℝ → ℂ} (hF : IsSlabSobolev T F)
    (m : ℕ) : ContinuousOn (fun t ↦ hNorm m (F · t)) (Icc 0 T) := by
  apply ContinuousOn.sqrt
  apply continuousOn_finsetSum
  intro k _
  have h (u : Fin k → Fin 3) := square_envelope hT (component_sobolev hT hF u)
  choose K hK hb using h
  let D := (Fintype.card (Fin k → Fin 3) : ℝ)^2
  have hi : Integrable (fun x ↦ D * ∑ u, K u x) :=
    (integrable_finsetSum Finset.univ fun u _ ↦ hK u).const_mul D
  intro t ht
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ D * ∑ u, K u x) ?_ ?_ hi ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (((space_slice_smooth hT hF hs).1.continuous_iteratedFDeriv (m := k) (by simp)).norm.pow 2).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact .of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine (norm_jet_sq_le_basis _).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ ?_)
        (sq_nonneg _))
      rw [← component_eval hT hF.1 u x hs]
      exact hb u x s hs
  · refine .of_forall fun x ↦ ?_
    have hc := (hF.1.continuousOn_iteratedFDerivWithin (m := k) (by simp) (slab_uniqueDiff hT)).comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun r hr ↦ show (x,r) ∈ slab T from ⟨mem_univ _,hr⟩)
    let L := (ContinuousLinearMap.id ℝ ℝ³).prod (0 : ℝ³ →L[ℝ] ℝ)
    let A : (P [×k]→L[ℝ] ℂ) →L[ℝ] (ℝ³ [×k]→L[ℝ] ℂ) :=
      (isBoundedLinearMap_continuousMultilinearMap_comp_linear (ι := Fin k) L).toContinuousLinearMap
    have he (r : ℝ) (hr : r ∈ Icc 0 T) :
        iteratedFDeriv ℝ k (F · r) x = A (slabJet T k F x r) := by
      have hh := (hF.1.ftaylorSeriesWithin (slab_uniqueDiff hT)).comp_continuousAffineMap
        (Sobolev.timeSlice r)
      rw [Sobolev.timeSlice_preimage hr] at hh
      exact ((hh.eq_iteratedFDerivWithin_of_uniqueDiffOn (by simp : (k : ℕ∞ω) ≤ ∞)
        uniqueDiffOn_univ (mem_univ x)).trans (congrFun iteratedFDerivWithin_univ x)).symm
    exact (((A.continuous.comp_continuousOn hc).norm.pow 2).congr
      (fun r hr ↦ congrArg (fun L ↦ ‖L‖^2) (he r hr))).continuousWithinAt ht

end Schrodinger

open Schrodinger

/-- The free Schrödinger energy estimate in each spatial Sobolev norm. -/
theorem free_energy (m : ℕ) : ∃ C : ℝ, ∀ {c T : ℝ} {F Φ : ℝ³ → ℝ → ℂ}, 0 < c → 0 < T →
    IsSlabSobolev T F → IsSlabSobolev T Φ → IsSchrodingerSolution c T 0 0 F Φ → ∀ t ∈ Icc 0 T,
      hNorm m (Φ · t) ≤ C * (hNorm m (Φ · 0) + c⁻¹ * ∫ s in (0 : ℝ)..t, hNorm m (F · s)) := by
  let C₀ := (3:ℝ)^(2*m)
  refine ⟨((m:ℝ)+1)*C₀, ?_⟩
  intro c T F W hc hT hF hW he t ht
  let B := hNorm m (W · 0) + c⁻¹ * ∫ s in (0:ℝ)..t, hNorm m (F · s)
  have hB : 0 ≤ B := add_nonneg (hNorm_nonneg _ _)
    (mul_nonneg (inv_nonneg.mpr hc.le) (intervalIntegral.integral_nonneg ht.1 (fun _ _ ↦ hNorm_nonneg _ _)))
  have hb (k : ℕ) (hk : k ≤ m) (u : Fin k → Fin 3) :
      √(energy (component T k u W) t) ≤ B := by
    have hcmp {V : ℝ³ → ℝ → ℂ} (hV : IsSlabSobolev T V) {r : ℝ} (hr : r ∈ Icc 0 T) :
        √(energy (component T k u V) r) ≤ hNorm m (V · r) := by
      have hdom (x : ℝ³) : ‖component T k u V x r‖^2 ≤ ‖iteratedFDeriv ℝ k (V · r) x‖^2 := by
        rw [component_eval hT hV.1 u x hr]
        apply pow_le_pow_left₀ (norm_nonneg _)
        exact (iteratedFDeriv ℝ k (V · r) x).le_opNorm_mul_prod_of_le
          (b := fun _ ↦ 1) (fun i ↦ (spaceBasis.norm_eq_one (u i)).le) |>.trans_eq (by simp)
      have hh := integral_mono (energy_slice_integrable (component_sobolev hT hV u) hr)
        ((space_slice_smooth hT hV hr).2 k) hdom
      exact (Real.sqrt_le_sqrt (hh.trans (jet_integral_le_hNorm_sq hk _))).trans_eq
        (Real.sqrt_sq (hNorm_nonneg _ _))
    refine (scalar_energy hc hT (component_sobolev hT hF u) (component_sobolev hT hW u)
      (component_free hT hW he u) ht).trans (add_le_add (hcmp hW ⟨le_rfl,hT.le⟩) ?_)
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hc.le)
    have hs : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
    exact intervalIntegral.integral_mono_on ht.1
      (((energy_continuous hT (component_sobolev hT hF u)).sqrt.mono hs).intervalIntegrable_of_Icc ht.1)
      (((hNorm_continuous hT hF m).mono hs).intervalIntegrable_of_Icc ht.1)
      (fun s hrs ↦ hcmp hF (hs hrs))
  change hNorm m (W · t) ≤ ((m:ℝ)+1)*C₀*B
  rw [mul_assoc]
  apply hNorm_le_of_jets (m := m) (f := (W · t)) (show 0 ≤ C₀*B by positivity)
  intro k hk
  let N := (Fintype.card (Fin k → Fin 3) : ℝ)
  let Y (u : Fin k → Fin 3) (x : ℝ³) := ‖component T k u W x t‖^2
  have hi (u : Fin k → Fin 3) : Integrable (Y u) := energy_slice_integrable (component_sobolev hT hW u) ht
  have hdom (x : ℝ³) : ‖iteratedFDeriv ℝ k (W · t) x‖^2 ≤ N^2 * ∑ u, Y u x := by
    simpa only [N,Y, component_eval hT hW.1 _ x ht] using norm_jet_sq_le_basis (iteratedFDeriv ℝ k (W · t) x)
  calc
    _ ≤ ∫ x, N^2 * ∑ u, Y u x := integral_mono ((space_slice_smooth hT hW ht).2 k)
      ((integrable_finsetSum Finset.univ fun u _ ↦ hi u).const_mul _) hdom
    _ ≤ N^3 * B^2 := by
      rw [integral_const_mul, integral_finsetSum Finset.univ fun u _ ↦ hi u]
      have hY (u : Fin k → Fin 3) : (∫ x, Y u x) ≤ B^2 :=
        (Real.sq_sqrt (energy_nonneg _ _)).symm.trans_le
          (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hb k hk u) 2)
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ hY u) (sq_nonneg N)).trans_eq ?_
      simp [N]
      ring
    _ ≤ (C₀*B)^2 := by
      have hn : N = (3:ℝ)^k := by simp [N]
      have hpow : (3:ℝ)^(3*k) ≤ (3:ℝ)^(2*(2*m)) := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [hn, ← pow_mul, Nat.mul_comm k 3, mul_pow]
      exact mul_le_mul_of_nonneg_right (by dsimp [C₀]; rwa [← pow_mul, Nat.mul_comm _ 2]) (sq_nonneg _)

end GPFilament

end
