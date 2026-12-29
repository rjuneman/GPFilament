/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.SchrodingerMixed
import all GPFilament.Analysis.SchrodingerMixed
import all GPFilament.Analysis.SchrodingerCutoff
import all GPFilament.Analysis.SchrodingerJets
import all GPFilament.Analysis.FreeEnergy
import all GPFilament.Analysis.Sobolev
import all GPFilament.Analysis.SobolevCutoff

/-! # Free Schrödinger evolution in the smooth Sobolev class -/

@[expose] public section

open MeasureTheory Set Function Filter InnerProductSpace
open scoped ContDiff Topology Laplacian Interval

noncomputable section

namespace GPFilament

open Sobolev Schrodinger

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => ℝ³ × ℝ
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Set.Icc (0 : ℝ) T)

namespace Schrodinger

private theorem solution_sub {c T : ℝ} (hT : 0 < T) {F G W U : ℝ³ → ℝ → ℂ}
    (hW : IsSlabSobolev T W) (hU : IsSlabSobolev T U)
    (hF : IsSchrodingerSolution c T 0 0 F W) (hG : IsSchrodingerSolution c T 0 0 G U) :
    IsSchrodingerSolution c T 0 0 (F-G) (W-U) := by
  intro x t ht
  have hh := hF x t ht
  have hh' := hG x t ht
  simp only [Pi.zero_apply, zero_mul, add_zero] at hh hh' ⊢
  change Complex.I * c * derivWithin (W x - U x) (Icc 0 T) t +
    (Δ ((W · t) - (U · t))) x = F x t - G x t
  rw [derivWithin_sub (time_hasDeriv hT hW.1 x ht).differentiableWithinAt
    (time_hasDeriv hT hU.1 x ht).differentiableWithinAt]
  rw [ContDiffAt.laplacian_sub (((space_slice_smooth hT hW ht).1.of_le (by simp)).contDiffAt)
    (((space_slice_smooth hT hU ht).1.of_le (by simp)).contDiffAt)]
  linear_combination hh - hh'

private theorem slabBound_sub {T A B : ℝ} (hT : 0 < T) {F G : ℝ³ → ℝ → ℂ}
    (hF : IsSlabSobolev T F) (hG : IsSlabSobolev T G)
    {k : ℕ} (hA : SlabBound T k A F) (hB : SlabBound T k B G) :
    SlabBound T k (2*(A+B)) (F-G) := by
  intro t ht
  have hh (x : ℝ³) : ‖slabJet T k (F-G) x t‖^2 ≤
      2 * (‖slabJet T k F x t‖^2 + ‖slabJet T k G x t‖^2) := by
    rw [slabJet_sub hT hF.1 hG.1 k x ht]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans (by
      nlinarith [sq_nonneg (‖slabJet T k F x t‖ - ‖slabJet T k G x t‖)])
  have hi := ((hA t ht).1.add (hB t ht).1).const_mul 2
  obtain ⟨hj,hj'⟩ := square_integral_comparison
    (slice_continuous (F := F-G) hT (hF.1.sub hG.1) k ht).aestronglyMeasurable hi hh
  refine ⟨hj,hj'.trans ?_⟩
  simp only [Pi.add_apply, integral_const_mul]
  rw [integral_add (hA t ht).1 (hB t ht).1]
  linarith [(hA t ht).2,(hB t ht).2]

private theorem hNorm_sub_le {f g : ℝ³ → ℂ} (hf : IsSobolevSmooth f) (hg : IsSobolevSmooth g) (m : ℕ) :
    hNorm m (f-g) ≤ ((m:ℝ)+1)*(2*(hNorm m f + hNorm m g)) := by
  have hf₀ := hNorm_nonneg m f
  have hg₀ := hNorm_nonneg m g
  apply hNorm_le_of_jets (m := m) (f := f-g) (by positivity)
  intro k hk
  let a (x : ℝ³) := ‖iteratedFDeriv ℝ k f x‖
  let b (x : ℝ³) := ‖iteratedFDeriv ℝ k g x‖
  have hh (x : ℝ³) : ‖iteratedFDeriv ℝ k (f-g) x‖^2 ≤ 2*(a x^2+b x^2) := by
    rw [iteratedFDeriv_sub (hf.1.of_le (by simp)) (hg.1.of_le (by simp))]
    change ‖iteratedFDeriv ℝ k f x - iteratedFDeriv ℝ k g x‖^2 ≤ _
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans (by nlinarith [sq_nonneg (a x-b x)])
  have hi := ((hf.2 k).add (hg.2 k)).const_mul 2
  have hb := (square_integral_comparison
    (((hf.1.sub hg.1).continuous_iteratedFDeriv (m := k) (by simp)).aestronglyMeasurable) hi hh).2
  refine hb.trans ?_
  simp only [Pi.add_apply,integral_const_mul]
  rw [integral_add (hf.2 k) (hg.2 k)]
  nlinarith [jet_integral_le_hNorm_sq hk f,jet_integral_le_hNorm_sq hk g, mul_nonneg hf₀ hg₀]

private theorem cutInit_error_smooth {f : ℝ³ → ℂ} (hf : IsSobolevSmooth f) (n : ℕ) :
    IsSobolevSmooth (GPFilament.weight false n * f) := by
  have h := (GPFilament.weight_smooth false n).mul hf.1
  refine ⟨h, fun k ↦ ?_⟩
  obtain ⟨B,hB,hb⟩ := GPFilament.weight_bound k
  let S (x : ℝ³) := ∑ j ∈ Finset.range (k+1), ‖iteratedFDeriv ℝ j f x‖^2
  let C := (2:ℝ)^k * B
  have hi : Integrable (fun x ↦ C^2*S x) :=
    (integrable_finsetSum (Finset.range (k+1)) fun j _ ↦ hf.2 j).const_mul _
  have hS (x : ℝ³) : 0 ≤ S x := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hp (x : ℝ³) : ‖iteratedFDeriv ℝ k (GPFilament.weight false n * f) x‖ ≤ C * √(S x) := by
    apply (norm_iteratedFDeriv_mul_le (GPFilament.weight_smooth false n) hf.1 x (by simp)).trans
    calc
      _ ≤ ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * (B * √(S x)) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' : j ≤ k := by simpa using Finset.mem_range.mp hj
        rw [← mul_assoc]
        gcongr
        · exact hb false n j hj' x
        · apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
          rw [Real.sq_sqrt (hS x)]
          exact Finset.single_le_sum (f := fun i ↦ ‖iteratedFDeriv ℝ i f x‖^2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (by omega))
      _ = _ := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
        push_cast
        dsimp [C]
        ring
  exact (square_integral_comparison (h.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable hi
    (fun x ↦ (pow_le_pow_left₀ (norm_nonneg _) (hp x) 2).trans_eq (by rw [mul_pow,Real.sq_sqrt (hS x)]))).1

private theorem cutInit_cauchy {f : ℝ³ → ℂ} (hf : IsSobolevSmooth f) (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N, ∀ n ≥ N, ∀ n' ≥ N, hNorm m (GPFilament.cutoff n * f - GPFilament.cutoff n' * f) ≤ δ := by
  let e (n : ℕ) := GPFilament.weight false n * f
  let d := δ / (4*((m:ℝ)+1))
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.mp (GPFilament.cutoff_norm_limit hf false m)).2 d hd)
  refine ⟨N,fun n hn m' hm ↦ ?_⟩
  have he : GPFilament.cutoff n * f - GPFilament.cutoff m' * f = e m' - e n := by
    funext x
    change GPFilament.cutoff n x * f x - GPFilament.cutoff m' x * f x =
      (1 - GPFilament.cutoff m' x) * f x - (1 - GPFilament.cutoff n x) * f x
    ring
  rw [he]
  refine (hNorm_sub_le (cutInit_error_smooth hf m') (cutInit_error_smooth hf n) m).trans ?_
  have h₁ : hNorm m (e n) ≤ d := (hN n hn).le
  have h₂ : hNorm m (e m') ≤ d := (hN m' hm).le
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add h₂ h₁) (by norm_num))
    (by positivity : 0 ≤ (m:ℝ)+1)).trans_eq ?_
  dsimp [d]
  field_simp
  ring

private theorem cutSource_cauchy {T : ℝ} (hT : 0 < T) {F : ℝ³ → ℝ → ℂ}
    (hF : IsSlabSobolev T F) (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N, ∀ n ≥ N, ∀ n' ≥ N, ∀ k ≤ m, SlabBound T k (δ^2) (cutSource n F - cutSource n' F) := by
  have hsmall (k : ℕ) := cutoff_error_uniform hT hF k (show 0 < δ^2/4 by positivity)
  choose N hN using hsmall
  let M := ∑ j ∈ Finset.range (m+1), N j
  refine ⟨M,fun n hn n' hn' k hk ↦ ?_⟩
  have hkn : N k ≤ M := Finset.single_le_sum (f := N) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_range.mpr (by omega))
  have he : cutSource n F - cutSource n' F = (F - cutSource n' F) - (F - cutSource n F) := by abel
  rw [he]
  have h := slabBound_sub hT (slab_sub hT hF (cutSource_sobolev hT n' hF))
    (slab_sub hT hF (cutSource_sobolev hT n hF)) (hN k n' (hkn.trans hn')) (hN k n (hkn.trans hn))
  convert h using 2
  ring

end Schrodinger

/-- Free Schrödinger evolution for smooth Sobolev data on the closed slab. -/
theorem free_schrodinger {c T : ℝ} (hc : 0 < c) (hT : 0 < T) {F : ℝ³ → ℝ → ℂ}
    (hF : IsSlabSobolev T F) {f : ℝ³ → ℂ} (hf : IsSobolevSmooth f) :
    ∃ Φ, IsSlabSobolev T Φ ∧ (∀ x, Φ x 0 = f x) ∧ IsSchrodingerSolution c T 0 0 F Φ := by
  obtain ⟨G,hG,hFG⟩ := extend_slab hT hF.1
  have hsol (n : ℕ) : ∃ W, IsSlabSobolev T W ∧
      (∀ x, W x 0 = GPFilament.cutoff n x * f x) ∧ IsSchrodingerSolution c T 0 0 (cutSource n F) W := by
    let H (p : P) := GPFilament.cutoff n p.1 * G p
    have hh : ContDiff ℝ ∞ H := ((GPFilament.cutoff_smooth n).comp contDiff_fst).mul hG
    let K := tsupport (GPFilament.cutoff n)
    have hK : IsCompact K := GPFilament.cutoff_compact n
    have hs : ∀ x ∉ K, ∀ t, H (x,t) = 0 := by
      intro x hx t
      exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport (f := GPFilament.cutoff n) hx) _
    obtain ⟨W,hW,hin,hEq⟩ := free_compact_schrodinger hc hT hK hh hs
      ((GPFilament.cutoff_smooth n).mul hf.1) (GPFilament.cutoff_compact n).mul_right
    refine ⟨W,hW,hin,fun x t ht ↦ (hEq x t ht).trans ?_⟩
    change GPFilament.cutoff n x * G (x,t) = GPFilament.cutoff n x * F x t
    exact congrArg (GPFilament.cutoff n x * ·) (hFG (x := (x,t)) ⟨mem_univ _,ht⟩).symm
  choose W hW hW₀ hEq using hsol
  have hCau (k : ℕ) (η : ℝ) (hη : 0 < η) : ∃ N, ∀ n ≥ N, ∀ n' ≥ N, SlabBound T k η (W n - W n') := by
    let m := 2*k
    obtain ⟨C,hC,h⟩ := mixed_bound hc hT k
    obtain ⟨D,hD⟩ := free_energy m
    let D' := max D 1
    have hD₀ : 0 ≤ D' := zero_le_one.trans (le_max_right _ _)
    let L := D'*(1+c⁻¹*T*((m:ℝ)+1))
    have hL : 1 ≤ L := by
      dsimp [L]
      have h := le_max_right D (1:ℝ)
      have hh : 0 ≤ c⁻¹*T*((m:ℝ)+1) := by positivity
      nlinarith only [h,hh, mul_nonneg (sub_nonneg.mpr h) hh]
    let δ := √η / ((1+C)*L)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨N,hN⟩ := cutInit_cauchy hf m hδ
    obtain ⟨M,hM⟩ := cutSource_cauchy hT hF m hδ
    refine ⟨max N M,fun n hn n' hn' ↦ ?_⟩
    let V := W n - W n'
    let H := cutSource n F - cutSource n' F
    have hV := slab_sub hT (hW n) (hW n')
    have hH := slab_sub hT (cutSource_sobolev hT n hF) (cutSource_sobolev hT n' hF)
    have he := solution_sub hT (hW n) (hW n') (hEq n) (hEq n')
    have hinit : hNorm m (V · 0) ≤ δ := by
      have hh : (V · 0) = GPFilament.cutoff n * f - GPFilament.cutoff n' * f := by
        funext x
        change W n x 0 - W n' x 0 = _
        rw [hW₀ n,hW₀ n']
        rfl
      rw [hh]
      exact hN n ((le_max_left _ _).trans hn) n' ((le_max_left _ _).trans hn')
    have hHB (j : ℕ) (hj : j ≤ m) := hM n ((le_max_right _ _).trans hn) n' ((le_max_right _ _).trans hn') j hj
    have hHnorm (s : ℝ) (hs : s ∈ Icc 0 T) : hNorm m (H · s) ≤ ((m:ℝ)+1)*δ :=
      hNorm_le_of_jets hδ.le (fun j hj ↦ space_of_slab hT hH hHB j hj s hs)
    have hnorm (t : ℝ) (ht : t ∈ Icc 0 T) : hNorm m (V · t) ≤ L*δ := by
      have hI : (∫ s in (0:ℝ)..t, hNorm m (H · s)) ≤ T*((m:ℝ)+1)*δ := by
        have hI' := intervalIntegral.integral_mono_on (μ := volume) ht.1
          (((hNorm_continuous hT hH m).mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1)
          intervalIntegrable_const (fun s hs ↦ hHnorm s ⟨hs.1,hs.2.trans ht.2⟩)
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hI'
        exact hI'.trans (by nlinarith only [mul_le_mul_of_nonneg_right ht.2 (show 0 ≤ ((m:ℝ)+1)*δ by positivity)])
      have hI₀ : 0 ≤ ∫ s in (0:ℝ)..t, hNorm m (H · s) :=
        intervalIntegral.integral_nonneg ht.1 (fun s _ ↦ hNorm_nonneg m (H · s))
      calc
        _ ≤ D * (hNorm m (V · 0) + c⁻¹ * ∫ s in (0:ℝ)..t, hNorm m (H · s)) := hD hc hT hH hV he t ht
        _ ≤ D' * (δ + c⁻¹ * (T*((m:ℝ)+1)*δ)) := mul_le_mul (le_max_left _ _)
          (add_le_add hinit (mul_le_mul_of_nonneg_left hI (inv_nonneg.mpr hc.le))) (add_nonneg (hNorm_nonneg _ _) (mul_nonneg (inv_nonneg.mpr hc.le) hI₀)) hD₀
        _ = _ := by dsimp [L]; ring
    have hLd : δ ≤ L*δ := by nlinarith only [mul_nonneg (sub_nonneg.mpr hL) hδ.le]
    have hlim := h (show 0 ≤ L*δ by positivity) hH hV he
      (fun j hj t ht ↦ ⟨(hHB j hj t ht).1,(hHB j hj t ht).2.trans (pow_le_pow_left₀ hδ.le hLd 2)⟩)
      (fun j hj t ht ↦ (jet_integral_le_hNorm_sq hj _).trans (pow_le_pow_left₀ (hNorm_nonneg _ _) (hnorm t ht) 2))
    have hsmall : (C*(L*δ))^2 ≤ η := by
      have hLt : 0 < L := zero_lt_one.trans_le hL
      rw [← Real.sq_sqrt hη.le]
      apply pow_le_pow_left₀ (by positivity)
      dsimp [δ]
      rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith only [show 0 ≤ L*√η by positivity]
    exact fun t ht ↦ ⟨(hlim t ht).1, (hlim t ht).2.trans hsmall⟩
  obtain ⟨U,hU,hUj,hU₀⟩ := sobolev_scale hT hW hCau
  refine ⟨U,hU, fun x ↦ ?_, ?_⟩
  · have hh : (fun n ↦ W n x 0) =ᶠ[atTop] (fun _ ↦ f x) := by
      obtain ⟨N,hN⟩ := exists_nat_gt ‖x‖
      filter_upwards [eventually_ge_atTop N] with n hn
      have h' : (N:ℝ) ≤ n := by exact_mod_cast hn
      change W n x 0 = f x
      rw [hW₀ n,GPFilament.cutoff_one (by linarith : ‖x‖ < (n:ℝ)+1),one_mul]
    exact tendsto_nhds_unique (hU₀ x 0 ⟨le_rfl,hT.le⟩) (tendsto_const_nhds.congr' hh.symm)
  refine solution_of_slab_limit hT hW hU hUj (fun x t ht ↦ ?_) hEq
  have hh : (fun n ↦ cutSource n F x t) =ᶠ[atTop] (fun _ ↦ F x t) := by
    obtain ⟨N,hN⟩ := exists_nat_gt ‖x‖
    filter_upwards [eventually_ge_atTop N] with n hn
    have h' : (N:ℝ) ≤ n := by exact_mod_cast hn
    change GPFilament.cutoff n x * F x t = F x t
    rw [GPFilament.cutoff_one (by linarith : ‖x‖ < (n:ℝ)+1),one_mul]
  exact tendsto_const_nhds.congr' hh.symm

end GPFilament

end
