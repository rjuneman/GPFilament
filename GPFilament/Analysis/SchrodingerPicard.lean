/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.FreeSchrodinger
public import GPFilament.Analysis.SchrodingerNorm
import all GPFilament.Analysis.FreeSchrodinger
import all GPFilament.Analysis.SchrodingerJets
import all GPFilament.Analysis.Sobolev
import all GPFilament.Analysis.SobolevJets
import all GPFilament.Analysis.FreeEnergy
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The spatial Sobolev estimates for the Picard iteration -/

@[expose] public section

open MeasureTheory Set Function Filter
open scoped ContDiff Topology ComplexConjugate Interval Nat

noncomputable section

namespace GPFilament.Schrodinger

open Sobolev

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => ℝ³ × ℝ
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Set.Icc (0 : ℝ) T)

private def zeroth (a b W : ℝ³ → ℝ → ℂ) : ℝ³ → ℝ → ℂ :=
  a*W + b*(fun x t ↦ conj (W x t))

private theorem zero_sobolev (T : ℝ) : IsSlabSobolev T (0 : ℝ³ → ℝ → ℂ) := by
  refine ⟨contDiffOn_const, fun k ↦ ⟨0,fun _ _ ↦ ?_⟩⟩
  simp [slabJet, show uncurry (0 : ℝ³ → ℝ → ℂ) = 0 from rfl]

private theorem slab_add {T : ℝ} (hT : 0 < T) {F G : ℝ³ → ℝ → ℂ}
    (hF : IsSlabSobolev T F) (hG : IsSlabSobolev T G) : IsSlabSobolev T (F+G) := by
  simpa only [zero_sub, sub_neg_eq_add] using slab_sub hT hF (slab_sub hT (zero_sobolev T) hG)

private theorem zeroth_sobolev {T : ℝ} (hT : 0 < T) {a b W : ℝ³ → ℝ → ℂ}
    (ha : IsSlabBounded T a) (hb : IsSlabBounded T b) (hW : IsSlabSobolev T W) :
    IsSlabSobolev T (zeroth a b W) := by
  have hbar := (slab_products hT ha hW hW).2.2.1
  exact slab_add hT (slab_products hT ha hW hW).1 (slab_products hT hb hbar hbar).1

private theorem zeroth_sub (a b U V : ℝ³ → ℝ → ℂ) :
    zeroth a b (U-V) = zeroth a b U - zeroth a b V := by
  funext x t
  change a x t * (U x t - V x t) + b x t * conj (U x t - V x t) =
    (a x t * U x t + b x t * conj (U x t)) - (a x t * V x t + b x t * conj (V x t))
  rw [map_sub]
  ring

private theorem coefficient_multiplier {T : ℝ} (hT : 0 < T) {a : ℝ³ → ℝ → ℂ}
    (ha : IsSlabBounded T a) (m : ℕ) :
    ∃ C ≥ 0, ∀ {W : ℝ³ → ℝ → ℂ}, IsSlabSobolev T W →
      ∀ t ∈ Icc 0 T, hNorm m ((a*W) · t) ≤ C * hNorm m (W · t) := by
  obtain ⟨D,hD⟩ := sobolev_multiplier m
  choose B hB using ha.2
  let A := ∑ j ∈ Finset.range (m+1), |B j|
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨max D 0 * A, mul_nonneg (le_max_right _ _) hA, fun {W} hW t ht ↦ ?_⟩
  have hc : ContDiff ℝ ∞ (fun x : ℝ³ ↦ (x,t)) := contDiff_id.prodMk contDiff_const
  have hsa : ContDiff ℝ ∞ (a · t) := contDiffOn_univ.mp (ha.1.comp hc.contDiffOn
    (fun x _ ↦ ⟨mem_univ x,ht⟩))
  have hs (j : ℕ) (hj : j ≤ m) (x : ℝ³) : ‖iteratedFDeriv ℝ j (a · t) x‖ ≤ A :=
    (Sobolev.norm_slice_jet hT ht ha.1 j x).trans ((hB j x t ht).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i ↦ |B i|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr (by omega)))))
  exact (hD hsa hs (space_slice_smooth hT hW ht)).trans
    ((mul_le_mul_of_nonneg_right (le_max_left D 0) (mul_nonneg hA (hNorm_nonneg _ _))).trans_eq (by ring))

private theorem zeroth_norm {T : ℝ} (hT : 0 < T) {a b : ℝ³ → ℝ → ℂ}
    (ha : IsSlabBounded T a) (hb : IsSlabBounded T b) (m : ℕ) :
    ∃ C ≥ 0, ∀ {W : ℝ³ → ℝ → ℂ}, IsSlabSobolev T W →
      ∀ t ∈ Icc 0 T, hNorm m (zeroth a b W · t) ≤ C * hNorm m (W · t) := by
  obtain ⟨A,hA,h⟩ := coefficient_multiplier hT ha m
  obtain ⟨B,hB,h'⟩ := coefficient_multiplier hT hb m
  refine ⟨A+B, by positivity, fun {W} hW t ht ↦ ?_⟩
  let Z (x : ℝ³) (s : ℝ) := conj (W x s)
  have hZ : IsSlabSobolev T Z := (slab_products hT ha hW hW).2.2.1
  have haW := (slab_products hT ha hW hW).1
  have hbW := (slab_products hT hb hZ hZ).1
  change hNorm m (((a*W) · t) + ((b*Z) · t)) ≤ _
  refine (hNorm_add (space_slice_smooth hT haW ht) (space_slice_smooth hT hbW ht) m).trans ?_
  have hnorm : hNorm m (Z · t) = hNorm m (W · t) := hNorm_conj m _
  rw [add_mul]
  exact add_le_add (h hW t ht) ((h' hZ t ht).trans_eq (by rw [hnorm]))

private theorem picard_sequence {c T : ℝ} (hc : 0 < c) (hT : 0 < T) {a b F : ℝ³ → ℝ → ℂ}
    (ha : IsSlabBounded T a) (hb : IsSlabBounded T b) (hF : IsSlabSobolev T F)
    {f : ℝ³ → ℂ} (hf : IsSobolevSmooth f) :
    ∃ W : ℕ → ℝ³ → ℝ → ℂ, (∀ n, IsSlabSobolev T (W n)) ∧ (∀ n x, W n x 0 = f x) ∧
      ∀ n, IsSchrodingerSolution c T 0 0 (F-zeroth a b (W n)) (W (n+1)) := by
  obtain ⟨W₀,hW₀,h₀,_⟩ := free_schrodinger hc hT hF hf
  let S := {W : ℝ³ → ℝ → ℂ // IsSlabSobolev T W}
  have hw (W : S) : ∃ U : S, (∀ x, U.1 x 0 = f x) ∧
      IsSchrodingerSolution c T 0 0 (F-zeroth a b W.1) U.1 := by
    obtain ⟨U,hU,hin,he⟩ := free_schrodinger hc hT (slab_sub hT hF (zeroth_sobolev hT ha hb W.2)) hf
    exact ⟨⟨U,hU⟩,hin,he⟩
  choose step hstep using hw
  let W : ℕ → S := Nat.rec ⟨W₀,hW₀⟩ (fun _ W ↦ step W)
  refine ⟨fun n ↦ (W n).1,fun n ↦ (W n).2, ?_,fun n ↦ (hstep (W n)).2⟩
  intro n
  cases n with
  | zero => exact h₀
  | succ n => exact (hstep (W n)).1

private theorem picard_spatial_cauchy {c T : ℝ} (hc : 0 < c) (hT : 0 < T) {a b F : ℝ³ → ℝ → ℂ}
    (ha : IsSlabBounded T a) (hb : IsSlabBounded T b)
    {W : ℕ → ℝ³ → ℝ → ℂ} (hW : ∀ n, IsSlabSobolev T (W n))
    (h₀ : ∀ n x, W n x 0 = W 0 x 0)
    (he : ∀ n, IsSchrodingerSolution c T 0 0 (F-zeroth a b (W n)) (W (n+1))) :
    ∀ m η, 0 < η → ∃ N, ∀ n ≥ N, ∀ n' ≥ N, ∀ t ∈ Icc 0 T, hNorm m ((W n-W n') · t) ≤ η := by
  intro m η hη
  obtain ⟨C,hC,h⟩ := zeroth_norm hT ha hb m
  obtain ⟨D,hD⟩ := free_energy m
  let E := max D 0
  have hE : 0 ≤ E := le_max_right _ _
  let L := E*c⁻¹*C
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let U (n : ℕ) := W (n+1)-W n
  have hU (n : ℕ) : IsSlabSobolev T (U n) := slab_sub hT (hW _) (hW _)
  let y (n : ℕ) (t : ℝ) := hNorm m (U n · t)
  have hy (n : ℕ) : ContinuousOn (y n) (Icc 0 T) := hNorm_continuous hT (hU n) m
  have hy₀ (n : ℕ) (t : ℝ) : 0 ≤ y n t := hNorm_nonneg _ _
  have hn (n : ℕ) : y n 0 = 0 := by
    have hh : (U n · 0) = 0 := funext fun x ↦ sub_eq_zero.mpr ((h₀ (n+1) x).trans (h₀ n x).symm)
    change hNorm m (U n · 0) = 0
    rw [hh]
    simp [hNorm]
  have hs (n : ℕ) : IsSchrodingerSolution c T 0 0 (0-zeroth a b (U n)) (U (n+1)) := by
    have heq : (F-zeroth a b (W (n+1))) - (F-zeroth a b (W n)) = 0-zeroth a b (U n) := by
      dsimp [U]
      rw [zeroth_sub]
      abel
    rw [← heq]
    exact solution_sub hT (hW _) (hW _) (he (n+1)) (he n)
  have hz (n : ℕ) : IsSlabSobolev T (0-zeroth a b (U n)) :=
    slab_sub hT (zero_sobolev T) (zeroth_sobolev hT ha hb (hU n))
  have hrec (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      y (n+1) t ≤ L * ∫ s in 0..t, y n s := by
    have hh := hD hc hT (hz n) (hU _) (hs n) t ht
    change y (n+1) t ≤ D*(y (n+1) 0 + c⁻¹ * ∫ s in 0..t, hNorm m ((0-zeroth a b (U n)) · s)) at hh
    rw [hn,zero_add] at hh
    have hs' : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
    have hcomp (s : ℝ) (hs : s ∈ Icc 0 T) :
        hNorm m ((0-zeroth a b (U n)) · s) ≤ C*y n s := by
      have hneg : ((0-zeroth a b (U n)) · s) = -(zeroth a b (U n) · s) :=
        funext fun x ↦ zero_sub _
      rw [hneg, hNorm_neg]
      exact h (hU n) s hs
    have hI := intervalIntegral.integral_mono_on (μ := volume) ht.1
      (((hNorm_continuous hT (hz n) m).mono hs').intervalIntegrable_of_Icc ht.1)
      (((hy n).const_mul C |>.mono hs').intervalIntegrable_of_Icc ht.1) (fun s hrs ↦ hcomp s (hs' hrs))
    rw [intervalIntegral.integral_const_mul] at hI
    have hI₀ : 0 ≤ ∫ s in (0:ℝ)..t, hNorm m ((0-zeroth a b (U n)) · s) :=
      intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ hNorm_nonneg _ _
    exact (hh.trans (mul_le_mul (le_max_left _ _)
      (mul_le_mul_of_nonneg_left hI (inv_nonneg.mpr hc.le)) (by positivity) hE)).trans_eq (by dsimp [L]; ring)
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn (hy 0)
  let B := max M 0
  have hB : 0 ≤ B := le_max_right _ _
  have hfactor (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      y n t ≤ B*(L*t)^n/(n.factorial:ℝ) := by
    induction n generalizing t with
    | zero =>
      have hyB : y 0 t ≤ B := (le_abs_self (y 0 t)).trans ((hM t ht).trans (le_max_left M 0))
      simpa only [pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one,div_one] using hyB
    | succ n ih =>
      have hs' : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
      have hh : (∫ s in (0:ℝ)..t, y n s) ≤ ∫ s in (0:ℝ)..t, B*(L*s)^n/(n.factorial:ℝ) :=
        intervalIntegral.integral_mono_on (μ := volume) ht.1 (((hy n).mono hs').intervalIntegrable_of_Icc ht.1)
          ((by fun_prop : Continuous (fun s : ℝ ↦ B*(L*s)^n/(n.factorial:ℝ))).intervalIntegrable _ _)
          (fun s hs ↦ ih s (hs' hs))
      refine ((hrec n t ht).trans (mul_le_mul_of_nonneg_left hh hL)).trans_eq ?_
      have hform (s : ℝ) : B*(L*s)^n/(n.factorial:ℝ) = (B*L^n/(n.factorial:ℝ))*s^n := by
        rw [mul_pow]
        ring
      simp_rw [hform]
      rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero,
        Nat.factorial_succ]
      push_cast
      field_simp
      ring
  let z (n : ℕ) : ℝ := B*(L*T)^n/(n.factorial:ℝ)
  have hz : Summable z := by
    simpa [z, mul_div_assoc] using (Real.summable_pow_div_factorial (L*T)).mul_left B
  have hz₀ (n : ℕ) : 0 ≤ z n := by dsimp [z]; positivity
  have hyz (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) : y n t ≤ z n :=
    (hfactor n t ht).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg hL ht.1) (mul_le_mul_of_nonneg_left ht.2 hL) n) hB) (by positivity))
  let p (n : ℕ) := ∑ i ∈ Finset.range n, z i
  have hp : CauchySeq p := hz.hasSum.tendsto_sum_nat.cauchySeq
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hp η hη
  have htel (n j : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      hNorm m ((W (n+j)-W n) · t) ≤ p (n+j) - p n := by
    induction j with
    | zero => simp [hNorm]
    | succ j ih =>
      let a := (U (n+j) · t)
      let b := ((W (n+j)-W n) · t)
      have heq : ((W (n+(j+1))-W n) · t) = a+b := by
        funext x
        change W (n+j+1) x t - W n x t = W (n+j+1) x t - W (n+j) x t + (W (n+j) x t-W n x t)
        ring
      rw [heq]
      have htri := hNorm_add (space_slice_smooth hT (hU (n+j)) ht)
        (space_slice_smooth hT (slab_sub hT (hW (n+j)) (hW n)) ht) m
      refine (htri.trans (add_le_add (hyz (n+j) t ht) ih)).trans_eq ?_
      change _ = p (n+j+1)-p n
      simp only [p,Finset.sum_range_succ]
      ring
  refine ⟨N,fun n hn n' hn' t ht ↦ ?_⟩
  wlog hle : n' ≤ n generalizing n n'
  · have hh := this n' hn' n hn (le_of_not_ge hle)
    have heq : ((W n-W n') · t) = -((W n'-W n) · t) := by
      funext x
      exact (neg_sub _ _).symm
    rw [heq,hNorm_neg]
    exact hh
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hle
  exact (htel n' j t ht).trans ((le_abs_self _).trans_lt (by
    simpa only [Real.dist_eq] using hN (n'+j) hn n' hn')).le

end GPFilament.Schrodinger

end
