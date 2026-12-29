/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Conclusion.NonlinearBounds
import all GPFilament.Conclusion.NonlinearBounds
import all GPFilament.Conclusion.NonlinearAlgebra
import all GPFilament.Conclusion.HigherCommutation
import all GPFilament.Analysis.Evolution
import all GPFilament.Analysis.FreeSchrodinger
import all GPFilament.Analysis.FreeEnergy
import all GPFilament.Analysis.SchrodingerPicard
import all GPFilament.Analysis.SchrodingerCauchy
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Time-local estimates for the smooth iterates -/

@[expose] public section

open MeasureTheory Set Function Filter
open scoped ContDiff Topology

noncomputable section

namespace GPFilament.Conclusion

open Sobolev Schrodinger

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "U" => ℝ³ → ℝ → ℂ

private theorem linear_sub {c T : ℝ} (hT : 0 < T) {a b F G W V : U}
    (hW : IsSlabSobolev T W) (hV : IsSlabSobolev T V)
    (hF : IsSchrodingerSolution c T a b F W) (hG : IsSchrodingerSolution c T a b G V) :
    IsSchrodingerSolution c T a b (F-G) (W-V) := by
  apply from_free
  have he : F-G-zeroth a b (W-V) = (F-zeroth a b W)-(G-zeroth a b V) := by
    rw [zeroth_sub]
    abel
  rw [he]
  exact solution_sub hT hW hV (as_free hF) (as_free hG)

private theorem coefficient_size {T : ℝ} (hT : 0 < T) {a : U} (ha : IsSlabBounded T a) (m : ℕ) :
    ∃ K ≥ 1, ∀ k ≤ m, ∀ t ∈ Icc 0 T, ∀ x, ‖iteratedFDeriv ℝ k (a · t) x‖ ≤ K := by
  choose B hB using ha.2
  let K := 1+∑ k ∈ Finset.range (m+1), |B k|
  refine ⟨K,le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),fun k hk t ht x ↦ ?_⟩
  exact (Sobolev.norm_slice_jet hT ht ha.1 k x).trans ((hB k x t ht).trans ((le_abs_self _).trans
    ((Finset.single_le_sum (f := fun i ↦ |B i|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.mpr (by omega))).trans (le_add_of_nonneg_left zero_le_one))))

private theorem linear_volterra {c T : ℝ} (hc : 0 < c) (hT : 0 < T) {a b : U}
    (ha : IsSlabBounded T a) (hb : IsSlabBounded T b) (m : ℕ) :
    ∃ L ≥ 0, ∀ {F W : U}, IsSlabSobolev T F → IsSlabSobolev T W → (∀ x, W x 0 = 0) →
      IsSchrodingerSolution c T a b F W → ∀ t ∈ Icc 0 T,
      hNorm m (W · t) ≤ L * ∫ s in 0..t, (hNorm m (F · s) + hNorm m (W · s)) := by
  obtain ⟨D,hD⟩ := free_energy m
  obtain ⟨C,hC,hCb⟩ := zeroth_norm hT ha hb m
  let E := max D 0
  let J := max C 1
  have hE : 0 ≤ E := le_max_right _ _
  have hJ : 0 ≤ J := zero_le_one.trans (le_max_right _ _)
  let L := E*c⁻¹*J
  refine ⟨L,by dsimp [L]; positivity,fun {F W} hF hW h₀ he t ht ↦ ?_⟩
  let G := F-zeroth a b W
  have hZ := zeroth_sobolev hT ha hb hW
  have hG := slab_sub hT hF hZ
  have hh := hD hc hT hG hW (as_free he) t ht
  have hz : (W · 0) = 0 := funext h₀
  have hzero : hNorm m (W · 0) = 0 := by rw [hz]; simp [hNorm]
  rw [hzero,zero_add] at hh
  have hs : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hcomp (s : ℝ) (hst : s ∈ Icc 0 t) :
      hNorm m (G · s) ≤ J*(hNorm m (F · s)+hNorm m (W · s)) := by
    rw [mul_add]
    refine (sub_at hT hF hZ m (hs hst)).trans (add_le_add ?_ ?_)
    · exact le_mul_of_one_le_left (hNorm_nonneg _ _) (le_max_right _ _)
    · exact (hCb hW s (hs hst)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hNorm_nonneg _ _))
  have hi := intervalIntegral.integral_mono_on (μ := volume) ht.1
    (((hNorm_continuous hT hG m).mono hs).intervalIntegrable_of_Icc ht.1)
    (((((hNorm_continuous hT hF m).add (hNorm_continuous hT hW m)).const_mul J).mono hs).intervalIntegrable_of_Icc ht.1)
    hcomp
  rw [intervalIntegral.integral_const_mul] at hi
  change (∫ s in 0..t, hNorm m ((F-zeroth a b W) · s)) ≤
    J*(∫ s in 0..t, (hNorm m (F · s)+hNorm m (W · s))) at hi
  have hi₀ := intervalIntegral.integral_nonneg (μ := volume) ht.1 (fun s _ ↦ hNorm_nonneg m (G · s))
  exact (hh.trans (mul_le_mul (le_max_left _ _) (mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hc.le))
    (mul_nonneg (inv_nonneg.mpr hc.le) hi₀) hE)).trans_eq (by dsimp [L]; ring)

private theorem volterra_majorize {T E J P : ℝ} (_hT : 0 < T) (hE : 0 ≤ E) (_hJ : 0 ≤ J)
    {f x y : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T)) (hx : ContinuousOn x (Icc 0 T))
    (hy : ContinuousOn y (Icc 0 T))
    (hb : ∀ s ∈ Icc 0 T, f s + y s ≤ J*(P+x s+y s))
    (h : ∀ t ∈ Icc 0 T, y t ≤ E * ∫ s in 0..t, (f s+y s)) :
    ∀ t ∈ Icc 0 T, y t ≤ E*J * ∫ s in 0..t, (P+x s+y s) := by
  intro t ht
  have hs : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hI := intervalIntegral.integral_mono_on (μ := volume) ht.1
    (((hf.add hy).mono hs).intervalIntegrable_of_Icc ht.1)
    (((((continuousOn_const.add hx).add hy).const_mul J).mono hs).intervalIntegrable_of_Icc ht.1)
    (fun s hrs ↦ hb s (hs hrs))
  rw [intervalIntegral.integral_const_mul] at hI
  change (∫ s in 0..t, (f s+y s)) ≤ J*(∫ s in 0..t, (P+x s+y s)) at hI
  exact ((h t ht).trans (mul_le_mul_of_nonneg_left hI hE)).trans_eq (by ring)

private theorem volterra_weighted {T L P Q : ℝ} (hT : 0 < T) (hL : 0 ≤ L) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    {f y : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T)) (hy : ContinuousOn y (Icc 0 T))
    (hy₀ : ∀ t ∈ Icc 0 T, 0 ≤ y t)
    (hfb : ∀ t ∈ Icc 0 T, f t ≤ Q * Real.exp ((3*L+1)*t))
    (h : ∀ t ∈ Icc 0 T, y t ≤ L * ∫ s in 0..t, (P+f s+y s)) :
    ∀ t ∈ Icc 0 T, y t ≤ ((P+Q)/2)*Real.exp ((3*L+1)*t) := by
  let rate := 3*L+1
  have hrate : 0 < rate := by dsimp [rate]; linarith
  let u (t : ℝ) := y t / Real.exp (rate*t)
  have he : Continuous (fun t : ℝ ↦ Real.exp (rate*t)) := by fun_prop
  have hu : ContinuousOn u (Icc 0 T) := hy.div he.continuousOn (fun _ _ ↦ (Real.exp_pos _).ne')
  obtain ⟨r,hr,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,le_rfl,hT.le⟩ hu
  let M := u r
  have hM : 0 ≤ M := div_nonneg (hy₀ r hr) (Real.exp_pos _).le
  have hMb (s : ℝ) (hs : s ∈ Icc 0 T) : y s ≤ M * Real.exp (rate*s) :=
    (div_le_iff₀ (Real.exp_pos _)).mp (hmax hs)
  have hMr : y r = M * Real.exp (rate*r) := (div_mul_cancel₀ _ (Real.exp_pos _).ne').symm
  have hdom (s : ℝ) (hs : s ∈ Icc 0 r) : P+f s+y s ≤ (P+Q+M)*Real.exp (rate*s) := by
    have hs' : s ∈ Icc 0 T := ⟨hs.1,hs.2.trans hr.2⟩
    rw [add_mul,add_mul]
    exact add_le_add (add_le_add (le_mul_of_one_le_right hP (Real.one_le_exp (mul_nonneg hrate.le hs.1)))
      (hfb s hs')) (hMb s hs')
  have hs : Icc (0:ℝ) r ⊆ Icc 0 T := Icc_subset_Icc le_rfl hr.2
  have hcomp := intervalIntegral.integral_mono_on (μ := volume) hr.1
    ((((continuousOn_const.add hf).add hy).mono hs).intervalIntegrable_of_Icc hr.1)
    (((continuous_const.mul he).intervalIntegrable 0 r)) hdom
  change (∫ s in 0..r, (P+f s+y s)) ≤ ∫ s in 0..r, (P+Q+M)*Real.exp (rate*s) at hcomp
  rw [intervalIntegral.integral_const_mul] at hcomp
  have hI : (∫ s in (0:ℝ)..r, Real.exp (rate*s)) = (Real.exp (rate*r)-1)/rate := by
    have hd (s : ℝ) : HasDerivAt (fun t ↦ Real.exp (rate*t)/rate) (Real.exp (rate*s)) s := by
      convert (((Real.hasDerivAt_exp (rate*s)).comp s ((hasDerivAt_id s).const_mul rate)).div_const rate) using 1
      · rfl
      · rw [mul_one,mul_div_cancel_right₀ _ hrate.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s) (he.intervalIntegrable _ _),
      mul_zero,Real.exp_zero,sub_div]
  have hQ' : 0 ≤ P+Q+M := by positivity
  have hdiv : L*(P+Q+M)/rate ≤ (P+Q+M)/3 := by
    rw [div_le_div_iff₀ hrate (by norm_num : (0:ℝ) < 3)]
    dsimp [rate]
    nlinarith only [hQ']
  have hMr' : M * Real.exp (rate*r) ≤ ((P+Q+M)/3) * Real.exp (rate*r) := by
    rw [← hMr]
    refine ((h r hr).trans (mul_le_mul_of_nonneg_left hcomp hL)).trans ?_
    rw [hI]
    calc
      _ = (L*(P+Q+M)/rate)*(Real.exp (rate*r)-1) := by ring
      _ ≤ (L*(P+Q+M)/rate)*Real.exp (rate*r) := mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le
  have hM' := (le_of_mul_le_mul_right hMr' (Real.exp_pos _))
  exact fun t ht ↦ (hMb t ht).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)

private theorem spatial_cauchy_of_geometric {T : ℝ} (hT : 0 < T) {W : ℕ → U}
    (hW : ∀ n, IsSlabSobolev T (W n)) (m : ℕ) {B : ℝ}
    (hb : ∀ n t, t ∈ Icc 0 T → hNorm m ((W (n+1)-W n) · t) ≤ B*(1/2:ℝ)^n) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ n' ≥ N, ∀ t ∈ Icc 0 T, hNorm m ((W n-W n') · t) ≤ ε := by
  let z (n : ℕ) := B*(1/2:ℝ)^n
  have hz : Summable z := (summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖ < 1)).mul_left _
  let p (n : ℕ) := ∑ i ∈ Finset.range n, z i
  have hp : CauchySeq p := hz.hasSum.tendsto_sum_nat.cauchySeq
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hp ε hε
  have htel (n j : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) : hNorm m ((W (n+j)-W n) · t) ≤ p (n+j)-p n := by
    induction j with
    | zero => simp [hNorm]
    | succ j ih =>
      have he : W (n+(j+1))-W n = (W (n+j+1)-W (n+j))+(W (n+j)-W n) :=
        (sub_add_sub_cancel _ _ _).symm
      rw [he]
      refine ((add_at hT (slab_sub hT (hW _) (hW _)) (slab_sub hT (hW _) (hW _)) m ht).trans
        (add_le_add (hb (n+j) t ht) ih)).trans_eq ?_
      change _ = p (n+j+1)-p n
      have hsum : p (n+j+1) = p (n+j)+z (n+j) := Finset.sum_range_succ _ _
      rw [hsum]
      change z (n+j)+(p (n+j)-p n) = _
      ring
  refine ⟨N,fun n hn n' hn' t ht ↦ ?_⟩
  wlog hle : n' ≤ n generalizing n n'
  · have hh := this n' hn' n hn (le_of_not_ge hle)
    have he : ((W n-W n') · t) = -((W n'-W n) · t) := funext fun _ ↦ (neg_sub _ _).symm
    rw [he,hNorm_neg]
    exact hh
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hle
  exact (htel n' j t ht).trans ((le_abs_self _).trans_lt (by
    simpa only [Real.dist_eq] using hN (n'+j) hn n' hn')).le

end GPFilament.Conclusion

end
