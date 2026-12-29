/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Wave.GlobalEnergy
import all GPFilament.Wave.GlobalEnergy
import all GPFilament.Wave.Energy
import all GPFilament.Wave.Pointwise
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Data.Nat.Choose.Sum

/-! # Initial energies and component estimates for compactly supported waves -/

@[expose] public section

open MeasureTheory Set Metric Function Filter
open scoped ContDiff Topology InnerProductSpace Interval

noncomputable section

namespace GPFilament

namespace Wave

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => ℝ³ × ℝ
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Set.Icc (0 : ℝ) T)

private theorem average_initial_jet {G : ℝ³ → ℝ → ℝ} (hG : ContDiff ℝ ∞ (uncurry G))
    (k : ℕ) (x : ℝ³) : ‖iteratedFDeriv ℝ k (average (uncurry G)) (x,0)‖ ≤
      2 ^ k * averagingMeasure.real averagingSet * ‖iteratedFDeriv ℝ k (uncurry G) (x,0)‖ := by
  let M := averagingMeasure.real averagingSet
  let D := ‖iteratedFDeriv ℝ k (uncurry G) (x,0)‖
  apply ContinuousMultilinearMap.opNorm_le_bound (show 0 ≤ (2:ℝ)^k * M * D by positivity)
  intro v
  rw [show (iteratedFDeriv ℝ k (average (uncurry G)) (x,0)) v = _ from
    jet_integral_apply averaging_compact averaging_subset (average_integrand_smooth hG) k (x,0) v]
  let g (a : ℝ × ℝ³) := (iteratedFDeriv ℝ k (fun p ↦ a.1 * uncurry G (rayMap a p)) (x,0)) v
  change ‖∫ a in averagingSet, g a ∂averagingMeasure‖ ≤ _
  have hs : MeasurableSet averagingSet := measurableSet_Ioc.prod isClosed_sphere.measurableSet
  let B := (2 : ℝ)^k * D * ∏ j, ‖v j‖
  have ha (a : ℝ × ℝ³) (ha : a ∈ averagingSet) : ‖g a‖ ≤ B := by
    have hmap : rayMap a (x,0) = (x,0) := by simp [rayMap_apply]
    have hh : ContDiff ℝ ∞ (uncurry G ∘ rayMap a) := hG.comp (rayMap a).contDiff
    dsimp only [g,B]
    rw [show (fun p ↦ a.1 * uncurry G (rayMap a p)) = a.1 • (uncurry G ∘ rayMap a) from rfl,
      iteratedFDeriv_const_smul_apply (hh.of_le (by simp : (k : ℕ∞ω) ≤ ∞)).contDiffAt,
      smul_apply, norm_smul]
    have hD : ‖iteratedFDeriv ℝ k (uncurry G ∘ rayMap a) (x,0)‖ ≤ D * 2^k := by
      refine (norm_comp_jet (rayMap a) hG k (x,0)).trans ?_
      rw [hmap]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (rayMap_norm ha) k)
        (norm_nonneg _)
    exact (mul_le_mul (by simpa only [Real.norm_of_nonneg ha.1.1.le] using ha.1.2)
      (((iteratedFDeriv ℝ k (uncurry G ∘ rayMap a) (x,0)).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hD (by positivity))) (norm_nonneg _) zero_le_one).trans_eq (by ring)
  let μ := averagingMeasure.restrict averagingSet
  let : IsFiniteMeasure μ := ⟨by
    simp only [μ, Measure.restrict_apply_univ]
    exact (measure_mono averaging_subset).trans_lt averaging_compact.measure_lt_top⟩
  have hb := norm_integral_le_of_norm_le_const (μ := μ) (C := B) (ae_restrict_of_forall_mem hs ha)
  simpa only [μ, B, M, Measure.real, Measure.restrict_apply_univ, mul_assoc, mul_comm, mul_left_comm] using hb

private theorem initial_jet_bound (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {G : ℝ³ → ℝ → ℝ}, ContDiff ℝ ∞ (uncurry G) → ∀ {k}, k ≤ n → ∀ x,
      ‖iteratedFDeriv ℝ k (uncurry (kirchhoff G)) (x,0)‖^2 ≤
        K * ∑ l ∈ Finset.range (n+1), ‖iteratedFDeriv ℝ l (uncurry G) (x,0)‖^2 := by
  let M := averagingMeasure.real averagingSet
  let C := ‖(4 * Real.pi)⁻¹‖ * (4 : ℝ)^n * M
  refine ⟨C^2, sq_nonneg _, ?_⟩
  intro G hG k hk x
  let S := ∑ l ∈ Finset.range (n+1), ‖iteratedFDeriv ℝ l (uncurry G) (x,0)‖^2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hD (j : ℕ) (hj : j ≤ n) : ‖iteratedFDeriv ℝ j (uncurry G) (x,0)‖ ≤ √S := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hS]
    exact Finset.single_le_sum (f := fun l ↦ ‖iteratedFDeriv ℝ l (uncurry G) (x,0)‖^2)
      (fun l _ ↦ sq_nonneg _) (Finset.mem_range.mpr (by omega))
  have hs : ContDiff ℝ ∞ (fun p : P ↦ p.2^2) := by fun_prop
  have hb : ‖iteratedFDeriv ℝ k (uncurry (kirchhoff G)) (x,0)‖ ≤ C * √S := by
    rw [kirchhoff_fixed hG]
    change ‖iteratedFDeriv ℝ k (-(4 * Real.pi)⁻¹ • (fun p ↦ p.2^2 * average (uncurry G) p)) (x,0)‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply (((hs.mul (average_smooth hG)).of_le
      (by simp : (k : ℕ∞ω) ≤ ∞)).contDiffAt), norm_smul, norm_neg]
    rw [show C * √S = ‖(4 * Real.pi)⁻¹‖ * ((4:ℝ)^n * M * √S) by dsimp [C]; ring]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (norm_iteratedFDeriv_mul_le hs (average_smooth hG) (x,0) (n := k) (by simp)).trans
    calc
      _ ≤ ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * (2^k * M * √S) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' : j ≤ k := by simpa using (Finset.mem_range.mp hj)
        rw [show (2 : ℝ)^k = 2^j * 2^(k-j) from by rw [← pow_add, Nat.add_sub_of_le hj'] ]
        calc
          _ ≤ (k.choose j : ℝ) * (2^j) * (2^(k-j) * M * √S) := by
            gcongr
            · simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, mul_one] using square_jet_bound j (x,0)
            · exact (average_initial_jet hG (k-j) x).trans
                (mul_le_mul_of_nonneg_left (hD (k-j) (by omega)) (by positivity))
          _ = _ := by ring
      _ = (4:ℝ)^k * M * √S := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
        push_cast
        rw [show (4:ℝ) = 2*2 by norm_num, mul_pow]
        ring
      _ ≤ _ := by gcongr; norm_num
  exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (by rw [mul_pow, Real.sq_sqrt hS])

/-- The uniform wave energy for a source with fixed compact spatial support. -/
theorem compact_wave_energy (m : ℕ) : ∃ C ≥ 0, ∀ {R T A : ℝ} {G : ℝ³ → ℝ → ℝ}, 0 < T →
    ContDiff ℝ ∞ (uncurry G) → (∀ x t, R < ‖x‖ → G x t = 0) → HasSobolevBound T (m+3) A G →
    ∀ k, 1 ≤ k → k ≤ m+1 → ∀ t ∈ Icc 0 T,
      Integrable (fun x ↦ ‖iteratedFDeriv ℝ k (uncurry (kirchhoff G)) (x,t)‖^2) ∧
      ∫ x, ‖iteratedFDeriv ℝ k (uncurry (kirchhoff G)) (x,t)‖^2 ≤ (C * (1+T) * A)^2 := by
  obtain ⟨K,hK,hinit⟩ := initial_jet_bound (m+1)
  let D := 8*K*(m+2) + 4
  let B := (4 : ℝ)^(3*(m+1)) * D
  have hB : 0 ≤ B := by unfold B D; positivity
  refine ⟨√B,Real.sqrt_nonneg _, ?_⟩
  intro R T A G hT hG hs hg k hk hk' t ht
  let ψ := uncurry (kirchhoff G)
  have hψ := smooth_kirchhoff hG
  have hcone := kirchhoff_cone_support hs
  have hsmooth (k : ℕ) : Continuous (iteratedFDeriv ℝ k ψ) :=
    hψ.continuous_iteratedFDeriv (by simp)
  have hSB (l : ℕ) (hl : l ≤ m+3) (r : ℝ) (hr : r ∈ Icc 0 T) :
      Integrable (fun x ↦ ‖iteratedFDeriv ℝ l (uncurry G) (x,r)‖^2) ∧
      ∫ x, ‖iteratedFDeriv ℝ l (uncurry G) (x,r)‖^2 ≤ A^2 := by
    have he (x : ℝ³) := slab_jet_eq hT (f := uncurry G) hG (fun _ _ ↦ rfl) l (p := (x,r)) ⟨mem_univ _,hr⟩
    have heq : (fun x : ℝ³ ↦ ‖iteratedFDerivWithin ℝ l (uncurry G) (univ ×ˢ Icc 0 T) (x,r)‖^2) =
        (fun x : ℝ³ ↦ ‖iteratedFDeriv ℝ l (uncurry G) (x,r)‖^2) :=
      funext fun x ↦ congrArg (fun L ↦ ‖L‖^2) (he x)
    rw [← heq]
    exact hg.2 l hl r hr
  let J (x : ℝ³) := iteratedFDeriv ℝ k ψ (x,t)
  have hS : HasCompactSupport (fun x ↦ ‖J x‖^2) :=
    ConeSupport.compact_slice (R := R) (w := fun p ↦ ‖iteratedFDeriv ℝ k ψ p‖^2)
      (fun p hp ↦ by
        change ‖iteratedFDeriv ℝ k ψ p‖^2 = 0
        rw [hcone.jet k p hp]
        simp) t
  have hi : Integrable (fun x ↦ ‖J x‖^2) :=
    (((hsmooth k).norm.pow 2).comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport hS
  have hcoord (v : Fin k → Fin 3 ⊕ Unit) :
      Integrable (fun x ↦ J x (energyCoordinates ∘ v)^2) ∧
        ∫ x, J x (energyCoordinates ∘ v)^2 ≤ D*(1+T)^2*A^2 := by
    cases k with
    | zero => omega
    | succ j =>
      let u := Fin.tail (energyCoordinates ∘ v)
      let w := fun p ↦ iteratedFDeriv ℝ j ψ p u
      let g := fun p ↦ iteratedFDeriv ℝ j (uncurry G) p u
      have hw : ContDiff ℝ ∞ w :=
        (ContinuousMultilinearMap.apply ℝ _ ℝ u).contDiff.comp (hψ.iteratedFDeriv_right (by simp))
      have hc : Continuous g := (ContinuousMultilinearMap.apply ℝ _ ℝ u).continuous.comp
        (hG.continuous_iteratedFDeriv (by simp))
      have hwc : ConeSupport R w := fun p hp ↦ by
        change iteratedFDeriv ℝ j ψ p u = 0
        rw [hcone.jet j p hp]
        rfl
      have hgu (i : Fin j) : ‖u i‖ ≤ 1 := (coordinate_norm _).le
      have hup (r : ℝ) (hr : r ∈ Icc 0 T) :
          Integrable (fun x ↦ g (x,r)^2) ∧ ∫ x, g (x,r)^2 ≤ A^2 := by
        obtain ⟨hi',hb⟩ := hSB j (by omega) r hr
        have hl (x : ℝ³) : g (x,r)^2 ≤ ‖iteratedFDeriv ℝ j (uncurry G) (x,r)‖^2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (by
            simpa using (iteratedFDeriv ℝ j (uncurry G) (x,r)).le_opNorm_mul_prod_of_le hgu) 2
        have hj' := hi'.mono' ((hc.comp (continuous_id.prodMk (continuous_const (y := r)))).pow 2).aestronglyMeasurable
          (.of_forall fun x ↦ by
            change ‖g (x,r)^2‖ ≤ _
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact hl x)
        exact ⟨hj', (integral_mono hj' hi' hl).trans hb⟩
      have heq : ∀ p : P, 0 ≤ p.2 → waveOp w p = g p := by
        have hpositive (p : P) (hp : 0 < p.2) := waveOp_jet hψ hG
          (fun q hq ↦ kirchhoff_waveOp hG q hq.le) u p hp
        intro p hp
        have hh : IsClosed {r : ℝ | waveOp w (p.1,r) = g (p.1,r)} :=
          isClosed_eq ((waveOp_smooth hw).continuous.comp (continuous_const.prodMk continuous_id))
            (hc.comp (continuous_const.prodMk continuous_id))
        have hh' := closure_minimal (show Ioi (0 : ℝ) ⊆ {r : ℝ | waveOp w (p.1,r) = g (p.1,r)}
          from fun r hr ↦ hpositive (p.1,r) hr) hh
        exact hh' (by rwa [closure_Ioi] )
      have hI : (∫ x, energyDensity w (x,0)) ≤ 4*K*(m+2)*A^2 := by
        have hpoint (x : ℝ³) (v : P) (hv : ‖v‖ ≤ 1) :
            dir v w (x,0)^2 ≤ K * ∑ l ∈ Finset.range (m+2), ‖iteratedFDeriv ℝ l (uncurry G) (x,0)‖^2 := by
          rw [show dir v w = _ from jet_dir_eq hψ u v, ← sq_abs]
          refine (pow_le_pow_left₀ (abs_nonneg _) ?_ 2).trans (hinit hG (by omega) x)
          exact (iteratedFDeriv ℝ (j+1) ψ (x,0)).le_opNorm_mul_prod_of_le (b := fun _ ↦ 1)
            (Fin.cases hv hgu) |>.trans_eq (by simp [ψ])
        have hmajor := (integrable_finsetSum (Finset.range (m+2)) fun l hl ↦ (hSB l (by have hlt := Finset.mem_range.mp hl; omega)
          0 ⟨le_rfl,hT.le⟩).1).const_mul (4*K)
        have hpoint' (x : ℝ³) : energyDensity w (x,0) ≤
            4*K * ∑ l ∈ Finset.range (m+2), ‖iteratedFDeriv ℝ l (uncurry G) (x,0)‖^2 := by
          unfold energyDensity
          exact (add_le_add (hpoint _ _ (by simp [norm_temporal])) (Finset.sum_le_sum fun i _ ↦
            hpoint _ _ (by simp [norm_spatial]))).trans_eq (by simp; ring)
        have hEa : Continuous (fun x ↦ energyDensity w (x,0)) := by
          unfold energyDensity
          exact (((dir_smooth hw _).continuous.comp (continuous_id.prodMk continuous_const)).pow 2).add
            (continuous_finsetSum _ fun i _ ↦ ((dir_smooth hw _).continuous.comp
              (continuous_id.prodMk continuous_const)).pow 2)
        have hEi := hmajor.mono' hEa.aestronglyMeasurable (.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (by unfold energyDensity; positivity)]
          exact hpoint' x)
        refine (integral_mono hEi hmajor hpoint').trans ?_
        rw [integral_const_mul, integral_finsetSum _ (fun l hl ↦ (hSB l (by have hlt := Finset.mem_range.mp hl; omega)
          0 ⟨le_rfl,hT.le⟩).1)]
        exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l hl ↦ (hSB l
          (by have hlt := Finset.mem_range.mp hl; omega) 0 ⟨le_rfl,hT.le⟩).2) (by positivity)).trans_eq (by simp; ring)
      obtain ⟨hEi,hE⟩ := compact_energy_bound hw hc hwc hT.le heq hup hI t ht
      have hdom (x : ℝ³) : J x (energyCoordinates ∘ v)^2 ≤ energyDensity w (x,t) := by
        rw [show J x (energyCoordinates ∘ v) = dir (energyCoordinates (v 0)) w (x,t) from jet_step hψ _ _]
        cases hv : v 0 with
        | inl i =>
          simp only [energyCoordinates, energyDensity]
          exact (Finset.single_le_sum (f := fun i ↦ dir (spatial i) w (x,t)^2)
            (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left (sq_nonneg _))
        | inr _ =>
          simp only [energyCoordinates, energyDensity]
          exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))
      have hcont : Continuous (fun x ↦ J x (energyCoordinates ∘ v)^2) :=
        ((ContinuousMultilinearMap.apply ℝ _ ℝ (energyCoordinates ∘ v)).continuous.comp
          ((hsmooth (j+1)).comp (continuous_id.prodMk continuous_const))).pow 2
      have hji := hEi.mono' hcont.aestronglyMeasurable (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hdom x)
      refine ⟨hji, ((integral_mono hji hEi hdom).trans hE).trans ?_⟩
      dsimp [D]
      have hh : 1 ≤ (1+T)^2 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hh (show 0 ≤ 8*K*(m+2)*A^2 by positivity)
      nlinarith only [hmul]
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ x, (Fintype.card (Fin k → Fin 3 ⊕ Unit) : ℝ)^2 *
        ∑ v : Fin k → Fin 3 ⊕ Unit, J x (energyCoordinates ∘ v)^2 :=
      integral_mono hi ((integrable_finsetSum _ fun v _ ↦ (hcoord v).1).const_mul _)
        (fun x ↦ norm_jet_sq_le_coordinates (J x))
    _ ≤ (Fintype.card (Fin k → Fin 3 ⊕ Unit) : ℝ)^3 * (D*(1+T)^2*A^2) := by
      rw [integral_const_mul, integral_finsetSum _ (fun v _ ↦ (hcoord v).1)]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦ (hcoord v).2) (sq_nonneg _)).trans_eq ?_
      simp
      ring
    _ ≤ _ := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hB]
      simp only [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, Nat.reduceAdd, Nat.cast_pow, Nat.cast_ofNat]
      have hh : ((4 : ℝ)^k)^3 ≤ (4 : ℝ)^(3*(m+1)) := by
        rw [← pow_mul, Nat.mul_comm 3]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      exact (mul_le_mul_of_nonneg_right hh (show 0 ≤ D*(1+T)^2*A^2 by unfold D; positivity)).trans_eq (by
        dsimp [B]
        ring)

end Wave

end GPFilament

end
