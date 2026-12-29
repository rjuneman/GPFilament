/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.Symbols
public import GPFilament.Phase.Derivatives
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Rules for the derivative bounds in the rescaled normal coordinates -/

@[expose] public noncomputable section

open Set Function Metric
open scoped ContDiff

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {Q E : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace SymbolCalculus

open PhaseKernel

def scale (y : ℝ²) : ℝ := 1 + ‖y‖

theorem scale_pos (y : ℝ²) : 0 < scale y := by unfold scale; positivity

theorem one_le_scale (y : ℝ²) : 1 ≤ scale y := le_add_of_nonneg_right (norm_nonneg _)

def rescale (y : ℝ²) : Q × ℝ² → Q × ℝ² :=
  fun z ↦ (z.1,dilateAt (scale y) y z.2)

def domain (K : Set Q) (D : Set ℝ²) (y : ℝ²) : Set (Q × ℝ²) :=
  K ×ˢ (dilateAt (scale y) y ⁻¹' D)

theorem rescale_contDiff (y : ℝ²) : ContDiff ℝ ∞ (rescale (Q := Q) y) :=
  contDiff_fst.prodMk (((dilateAt (scale y) y).contDiff).comp contDiff_snd)

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
theorem rescale_mapsTo (K : Set Q) (D : Set ℝ²) (y : ℝ²) :
    MapsTo (rescale y) (domain K D y) (K ×ˢ D) :=
  fun _ hz ↦ ⟨hz.1,hz.2⟩

theorem domain_uniqueDiff {K : Set Q} {D : Set ℝ²} (hK : UniqueDiffOn ℝ K)
    (hD : IsOpen D) (y : ℝ²) : UniqueDiffOn ℝ (domain K D y) :=
  hK.prod (hD.preimage (dilateAt (scale y) y).continuous).uniqueDiffOn

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
theorem rescale_zero (v : Q) (y : ℝ²) : rescale y (v,0) = (v,y) := by
  change (v,y + scale y • (0 : ℝ²)) = _
  rw [smul_zero,add_zero]

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
theorem center_mem {K : Set Q} {D : Set ℝ²} {v : Q} {y : ℝ²}
    (hv : v ∈ K) (hy : y ∈ D) : (v,0) ∈ domain K D y := by
  refine ⟨hv,?_⟩
  change y + scale y • (0 : ℝ²) ∈ D
  simpa only [smul_zero,add_zero] using hy

theorem smooth_rescale {K : Set Q} {D : Set ℝ²} {f : Q → ℝ² → E}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (K ×ˢ D)) (y : ℝ²) :
    ContDiffOn ℝ ∞ (uncurry f ∘ rescale y) (domain K D y) :=
  hf.comp (rescale_contDiff y).contDiffOn (rescale_mapsTo K D y)

theorem symbol_bound {m : ℕ} {B p : ℝ} {K : Set Q} {D : Set ℝ²} {f : Q → ℝ² → E}
    (hf : IsSymbol m B p K D f) {v : Q} {y : ℝ²}
    (hv : v ∈ K) (hy : y ∈ D) {n : ℕ} (hn : n ≤ m) :
    ‖iteratedFDerivWithin ℝ n (uncurry f ∘ rescale y) (domain K D y) (v,0)‖ ≤
      B * scale y ^ p :=
  hf.bound v hv y hy n hn

theorem bound_nonneg {m : ℕ} {B p : ℝ} {K : Set Q} {D : Set ℝ²} {f : Q → ℝ² → E}
    (hf : IsSymbol m B p K D f) {v : Q} {y : ℝ²} (hv : v ∈ K) (hy : y ∈ D) :
    0 ≤ B * scale y ^ p := (norm_nonneg _).trans (symbol_bound hf hv hy (Nat.zero_le m))

end SymbolCalculus

open SymbolCalculus

/-- Decreasing the derivative order or increasing the bound preserves a symbol. -/
theorem IsSymbol.mono {m m' : ℕ} {B B' p : ℝ} {K : Set Q} {D : Set ℝ²}
    {f : Q → ℝ² → E} (h : IsSymbol m B p K D f) (hm : m' ≤ m) (hB : B ≤ B') :
    IsSymbol m' B' p K D f := by
  refine ⟨h.smooth,fun v hv y hy n hn ↦ ?_⟩
  exact (h.bound v hv y hy n (hn.trans hm)).trans
    (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg (by positivity) _))

/-- On a disc, weakening an order costs a corresponding power of its radius. -/
theorem IsSymbol.weaken {m : ℕ} {B p p' R : ℝ} {K : Set Q} {D : Set ℝ²}
    {f : Q → ℝ² → E} (h : IsSymbol m B p K D f) (hB : 0 ≤ B) (_hR : 0 ≤ R)
    (hD : D ⊆ Metric.ball 0 R) :
    IsSymbol m (B * (1 + R) ^ max (p - p') 0) p' K D f := by
  refine ⟨h.smooth,fun v hv y hy n hn ↦ ?_⟩
  apply (symbol_bound h hv hy hn).trans
  have hr : scale y ≤ 1 + R := add_le_add_right ((mem_ball_zero_iff.mp (hD hy)).le) 1
  have hs : scale y ^ (p - p') ≤ (1+R) ^ max (p-p') 0 :=
    (Real.rpow_le_rpow_of_exponent_le (one_le_scale y) (le_max_left _ _)).trans
      (Real.rpow_le_rpow (scale_pos y).le hr (le_max_right _ _))
  calc
    B * scale y ^ p = B * scale y ^ (p-p') * scale y ^ p' := by
      rw [mul_assoc, ← Real.rpow_add (scale_pos y)]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hB) (Real.rpow_nonneg (scale_pos y).le _)

theorem IsSymbol.add {m : ℕ} {B B' p : ℝ} {K : Set Q} {D : Set ℝ²}
    {f g : Q → ℝ² → E} (hK : UniqueDiffOn ℝ K) (hD : IsOpen D)
    (hf : IsSymbol m B p K D f) (hg : IsSymbol m B' p K D g) :
    IsSymbol m (B + B') p K D (fun v y ↦ f v y + g v y) := by
  refine ⟨hf.smooth.add hg.smooth,fun v hv y hy n hn ↦ ?_⟩
  have hS := domain_uniqueDiff hK hD y
  have hx := center_mem hv hy
  have hF := ((smooth_rescale hf.smooth y).of_le (by simp : (n : ℕ∞ω) ≤ ∞)) (v,0) hx
  have hG := ((smooth_rescale hg.smooth y).of_le (by simp : (n : ℕ∞ω) ≤ ∞)) (v,0) hx
  change ‖iteratedFDerivWithin ℝ n ((uncurry f ∘ rescale y) + (uncurry g ∘ rescale y))
    (domain K D y) (v,0)‖ ≤ (B+B') * scale y ^ p
  rw [iteratedFDerivWithin_add_apply hF hG hS hx]
  exact (norm_add_le _ _).trans
    ((add_le_add (symbol_bound hf hv hy hn) (symbol_bound hg hv hy hn)).trans_eq (by ring))

/-- Product estimates for a continuous bilinear map. -/
theorem IsSymbol.bilinear {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (A : E →L[ℝ] F →L[ℝ] H) (m : ℕ) :
    ∃ C : ℝ, ∀ {B B' p p' : ℝ} {K : Set Q} {D : Set ℝ²} {f : Q → ℝ² → E}
    {g : Q → ℝ² → F}, UniqueDiffOn ℝ K → IsOpen D → IsSymbol m B p K D f →
    IsSymbol m B' p' K D g →
    IsSymbol m (C * B * B') (p + p') K D (fun v y ↦ A (f v y) (g v y)) := by
  refine ⟨‖A‖*(2:ℝ)^m,fun {B B' p p' K D f g} hK hD hf hg ↦ ?_⟩
  refine ⟨A.isBoundedBilinearMap.contDiff.comp_contDiffOn (hf.smooth.prodMk hg.smooth),
    fun v hv y hy n hn ↦ ?_⟩
  have hS := domain_uniqueDiff hK hD y
  have hx := center_mem hv hy
  have hFB := bound_nonneg hf hv hy
  have hGB := bound_nonneg hg hv hy
  have HH := PhaseKernel.bilinear_iterated_bound A hS hx
    ((smooth_rescale hf.smooth y).of_le (by simp : (n : ℕ∞ω) ≤ ∞))
    ((smooth_rescale hg.smooth y).of_le (by simp : (n : ℕ∞ω) ≤ ∞))
    hFB hGB (fun i hi ↦ symbol_bound hf hv hy (hi.trans hn))
    (fun i hi ↦ symbol_bound hg hv hy (hi.trans hn))
  apply HH.trans
  change _ ≤ ‖A‖ * (2:ℝ)^m * B * B' * scale y ^ (p+p')
  rw [Real.rpow_add (scale_pos y)]
  have hpow : (2:ℝ)^n ≤ (2:ℝ)^m := pow_le_pow_right₀ (by norm_num) hn
  calc
    _ ≤ ‖A‖*(2:ℝ)^m*(B*scale y^p)*(B'*scale y^p') :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (norm_nonneg A)) hFB) hGB
    _ = _ := by ring

/-- Composition with a smooth map on a neighbourhood of a compact range. -/
theorem IsSymbol.comp {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : E → F} {U S : Set E} (hU : IsOpen U) (hh : ContDiffOn ℝ ∞ h U)
    (hS : IsCompact S) (hSU : S ⊆ U) (m : ℕ) :
    ∃ C : ℝ, ∀ {B : ℝ} {K : Set Q} {D : Set ℝ²} {f : Q → ℝ² → E},
      UniqueDiffOn ℝ K → IsOpen D → 1 ≤ B → IsSymbol m B 0 K D f →
      (∀ v ∈ K, ∀ y ∈ D, f v y ∈ S) →
      IsSymbol m (C * B ^ m) 0 K D (fun v y ↦ h (f v y)) := by
  have hb (i : ℕ) : ∃ C ≥ 0, ∀ t ∈ S, ‖iteratedFDerivWithin ℝ i h U t‖ ≤ C := by
    obtain ⟨C,hC⟩ := hS.exists_bound_of_continuousOn
      ((PhaseKernel.iterated_smooth hU.uniqueDiffOn hh i).continuousOn.mono hSU)
    exact ⟨max C 0,le_max_right _ _,fun t ht ↦ (hC t ht).trans (le_max_left _ _)⟩
  choose C hC₀ hC using hb
  let M := ∑ i ∈ Finset.range (m+1), C i
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ hC₀ i
  refine ⟨(m.factorial:ℝ)*M,fun {B K D f} hK hD hB hf hfs ↦ ?_⟩
  have hmap : MapsTo (uncurry f) (K ×ˢ D) U := fun z hz ↦ hSU (hfs z.1 hz.1 z.2 hz.2)
  refine ⟨hh.comp hf.smooth hmap,fun v hv y hy n hn ↦ ?_⟩
  let F₀ := uncurry f ∘ rescale y
  have hmap₀ : MapsTo F₀ (domain K D y) U := hmap.comp (rescale_mapsTo K D y)
  have hc : ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i h U (F₀ (v,0))‖ ≤ M := by
    intro i hi
    have H := hC i (f v y) (hfs v hv y hy)
    have hFi : F₀ (v,0) = f v y := congrArg (uncurry f) (rescale_zero v y)
    rw [hFi]
    exact H.trans (Finset.single_le_sum (f := C) (fun j _ ↦ hC₀ j)
      (Finset.mem_range_succ_iff.mpr (hi.trans hn)))
  have hb' (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i F₀ (domain K D y) (v,0)‖ ≤ B ^ i := by
    have H := symbol_bound hf hv hy (hin.trans hn)
    rw [Real.rpow_zero,mul_one] at H
    exact H.trans (le_self_pow₀ hB (by omega))
  change ‖iteratedFDerivWithin ℝ n (h ∘ F₀) (domain K D y) (v,0)‖ ≤
    ((m.factorial:ℝ)*M * B^m) * scale y ^ (0:ℝ)
  rw [Real.rpow_zero,mul_one]
  exact (norm_iteratedFDerivWithin_comp_le hh (smooth_rescale hf.smooth y)
    (by simp : (n:ℕ∞ω) ≤ ∞) hU.uniqueDiffOn (domain_uniqueDiff hK hD y) hmap₀
    (center_mem hv hy) hc hb').trans
    (mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hn) hM)
      (pow_le_pow_right₀ hB hn) (by positivity) (by positivity))

end GPFilament
