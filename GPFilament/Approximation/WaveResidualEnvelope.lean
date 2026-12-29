/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.UpdateAnalytic

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.WaveResidual

open SymbolCalculus PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {Q E F H : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A bound for the rescaled jets whose size may depend on the normal point. -/
structure Envelope (m : ℕ) (K : Set Q) (D : Set ℝ²) (f : Q → ℝ² → E) (B : ℝ² → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ (uncurry f) (K ×ˢ D)
  bound : ∀ v ∈ K, ∀ y ∈ D, ∀ n ≤ m,
    ‖iteratedFDerivWithin ℝ n (uncurry f ∘ rescale y) (domain K D y) (v,0)‖ ≤ B y

namespace Envelope

variable {m : ℕ} {S : Set Q} {D : Set ℝ²} {f : Q → ℝ² → E} {g : Q → ℝ² → F} {B C : ℝ² → ℝ}

theorem ofSymbol {b p : ℝ} (h : IsSymbol m b p S D f) :
    Envelope m S D f (fun y ↦ b*scale y^p) :=
  ⟨h.smooth,fun _ hv _ hy _ hn ↦ symbol_bound h hv hy hn⟩

theorem toSymbol {b p : ℝ} (h : Envelope m S D f (fun y ↦ b*scale y^p)) : IsSymbol m b p S D f :=
  ⟨h.smooth,h.bound⟩

theorem mono (h : Envelope m S D f B) (hBC : ∀ y ∈ D, B y ≤ C y) : Envelope m S D f C :=
  ⟨h.smooth,fun v hv y hy n hn ↦ (h.bound v hv y hy n hn).trans (hBC y hy)⟩

theorem order {n : ℕ} (h : Envelope m S D f B) (hn : n ≤ m) : Envelope n S D f B :=
  ⟨h.smooth,fun v hv y hy i hi ↦ h.bound v hv y hy i (hi.trans hn)⟩

theorem restrict {V : Set ℝ²} (h : Envelope m S D f B) (hV : IsOpen V) (hle : V ⊆ D) :
    Envelope m S V f B := by
  refine ⟨h.smooth.mono (prod_mono_right hle),fun v hv y hy n hn ↦ ?_⟩
  rw [iteratedFDerivWithin_congr_set (rescale_domain_eventuallyEq hV hle v hy)]
  exact h.bound v hv y (hle hy) n hn

theorem congr (h : Envelope m S D f B) {g : Q → ℝ² → E}
    (he : EqOn (uncurry f) (uncurry g) (S ×ˢ D)) : Envelope m S D g B := by
  refine ⟨h.smooth.congr he.symm,fun v hv y hy n hn ↦ ?_⟩
  have H := he.comp_right (rescale_mapsTo S D y)
  rw [← H.iteratedFDerivWithin n (center_mem hv hy)]
  exact h.bound v hv y hy n hn

theorem const (a : E) : Envelope m S D (fun _ _ ↦ a) (fun _ ↦ ‖a‖) := by
  refine ⟨contDiffOn_const,fun v hv y hy n hn ↦ ?_⟩
  change ‖iteratedFDerivWithin ℝ n (fun _ : Q × ℝ² ↦ a) _ _‖ ≤ _
  by_cases hn₀ : n = 0
  · subst n
    rw [norm_iteratedFDerivWithin_zero]
  · simp [iteratedFDerivWithin_const_of_ne hn₀]

theorem value (h : Envelope m S D f B) {v : Q} (hv : v ∈ S) {y : ℝ²} (hy : y ∈ D) :
    ‖f v y‖ ≤ B y := by
  have H := h.bound v hv y hy 0 (Nat.zero_le _)
  rw [norm_iteratedFDerivWithin_zero,Function.comp_apply,rescale_zero] at H
  exact H

theorem add (hS : UniqueDiffOn ℝ S) (hD : IsOpen D) (hf : Envelope m S D f B)
    {g : Q → ℝ² → E} (hg : Envelope m S D g C) :
    Envelope m S D (fun v y ↦ f v y+g v y) (fun y ↦ B y+C y) := by
  refine ⟨hf.smooth.add hg.smooth,fun v hv y hy n hn ↦ ?_⟩
  have hU := domain_uniqueDiff hS hD y
  have hv₀ := center_mem hv hy
  have hF := ((smooth_rescale hf.smooth y).of_le (by simp : (n:ℕ∞ω) ≤ ∞)) (v,0) hv₀
  have hG := ((smooth_rescale hg.smooth y).of_le (by simp : (n:ℕ∞ω) ≤ ∞)) (v,0) hv₀
  change ‖iteratedFDerivWithin ℝ n ((uncurry f ∘ rescale y)+(uncurry g ∘ rescale y))
    (domain S D y) (v,0)‖ ≤ _
  rw [iteratedFDerivWithin_add_apply hF hG hU hv₀]
  exact (norm_add_le _ _).trans (add_le_add (hf.bound v hv y hy n hn) (hg.bound v hv y hy n hn))

theorem linear (hS : UniqueDiffOn ℝ S) (hD : IsOpen D) (hf : Envelope m S D f B) (L : E →L[ℝ] F) :
    Envelope m S D (fun v y ↦ L (f v y)) (fun y ↦ ‖L‖*B y) := by
  refine ⟨L.contDiff.comp_contDiffOn hf.smooth,fun v hv y hy n hn ↦ ?_⟩
  exact (L.norm_iteratedFDerivWithin_comp_left
    (smooth_rescale hf.smooth y _ (center_mem hv hy)) (domain_uniqueDiff hS hD y) (center_mem hv hy)
    (by simp : (n:ℕ∞ω) ≤ ∞)).trans (mul_le_mul_of_nonneg_left (hf.bound v hv y hy n hn) (norm_nonneg _))

theorem bilinear (hS : UniqueDiffOn ℝ S) (hD : IsOpen D) (L : E →L[ℝ] F →L[ℝ] H)
    (hf : Envelope m S D f B) (hg : Envelope m S D g C) :
    Envelope m S D (fun v y ↦ L (f v y) (g v y)) (fun y ↦ ‖L‖*2^m*B y*C y) := by
  refine ⟨L.isBoundedBilinearMap.contDiff.comp_contDiffOn (hf.smooth.prodMk hg.smooth),
    fun v hv y hy n hn ↦ ?_⟩
  have hB := (norm_nonneg _).trans (hf.value hv hy)
  have hC := (norm_nonneg _).trans (hg.value hv hy)
  refine (bilinear_iterated_bound L (domain_uniqueDiff hS hD y) (center_mem hv hy)
    ((smooth_rescale hf.smooth y).of_le (by simp : (n:ℕ∞ω) ≤ ∞))
    ((smooth_rescale hg.smooth y).of_le (by simp : (n:ℕ∞ω) ≤ ∞))
    hB hC (fun i hi ↦ hf.bound v hv y hy i (hi.trans hn))
    (fun i hi ↦ hg.bound v hv y hy i (hi.trans hn))).trans ?_
  have hpow : (2:ℝ)^n ≤ (2:ℝ)^m := pow_le_pow_right₀ (by norm_num) hn
  gcongr

theorem mul {f g : Q → ℝ² → ℂ} (hS : UniqueDiffOn ℝ S) (hD : IsOpen D)
    (hf : Envelope m S D f B) (hg : Envelope m S D g C) :
    Envelope m S D (fun v y ↦ f v y*g v y) (fun y ↦ 2^m*B y*C y) := by
  have H := bilinear hS hD (ContinuousLinearMap.mul ℝ ℂ) hf hg
  refine ⟨H.smooth,fun v hv y hy n hn ↦ (H.bound v hv y hy n hn).trans ?_⟩
  have hB := (norm_nonneg _).trans (hf.value hv hy)
  have hC := (norm_nonneg _).trans (hg.value hv hy)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (by positivity) (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)) hB) hC

theorem scalar {f : Q → ℝ² → ℂ} (hS : UniqueDiffOn ℝ S) (hD : IsOpen D)
    (hf : Envelope m S D f B) (a : ℂ) :
    Envelope m S D (fun v y ↦ a*f v y) (fun y ↦ ‖a‖*B y) := by
  let L : ℂ →L[ℝ] ℂ := a • ContinuousLinearMap.id ℝ ℂ
  have hL : ‖L‖ ≤ ‖a‖ := by
    rw [show L = a • ContinuousLinearMap.id ℝ ℂ from rfl,norm_smul,ContinuousLinearMap.norm_id,mul_one]
  have H := hf.linear hS hD L
  refine ⟨H.smooth,fun v hv y hy n hn ↦ (H.bound v hv y hy n hn).trans ?_⟩
  exact mul_le_mul_of_nonneg_right hL ((norm_nonneg _).trans (hf.value hv hy))

theorem sum {J : Type} (s : Finset J) (hS : UniqueDiffOn ℝ S) (hD : IsOpen D)
    {f : J → Q → ℝ² → E} {B : J → ℝ² → ℝ} (h : ∀ i ∈ s, Envelope m S D (f i) (B i)) :
    Envelope m S D (fun v y ↦ ∑ i ∈ s, f i v y) (fun y ↦ ∑ i ∈ s, B i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty,norm_zero] using
      (Envelope.const (Q := Q) (m := m) (S := S) (D := D) (0:E))
  | insert j s hj ih =>
    have H := (h j (Finset.mem_insert_self _ _)).add hS hD (ih (fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))
    simpa only [Finset.sum_insert hj] using H

theorem re {f : Q → ℝ² → ℂ} (hS : UniqueDiffOn ℝ S) (hD : IsOpen D) (h : Envelope m S D f B) :
    Envelope m S D (fun v y ↦ (f v y).re) B := by
  have H := h.linear hS hD Complex.reCLM
  simpa only [Complex.reCLM_norm,Complex.reCLM_apply,one_mul] using H

theorem im {f : Q → ℝ² → ℂ} (hS : UniqueDiffOn ℝ S) (hD : IsOpen D) (h : Envelope m S D f B) :
    Envelope m S D (fun v y ↦ (f v y).im) B := by
  have H := h.linear hS hD Complex.imCLM
  simpa only [Complex.imCLM_norm,Complex.imCLM_apply,one_mul] using H

theorem ofReal {f : Q → ℝ² → ℝ} (hS : UniqueDiffOn ℝ S) (hD : IsOpen D) (h : Envelope m S D f B) :
    Envelope m S D (fun v y ↦ (f v y : ℂ)) B := by
  have H := h.linear hS hD Complex.ofRealCLM
  simpa only [Complex.ofRealCLM_norm,Complex.ofRealCLM_apply,one_mul] using H

theorem compUniform {f : Q → ℝ² → E} {U : Set E} {g : E → F} (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g U) {B C : ℝ} (hB : 1 ≤ B) (hC : 0 ≤ C) (hS : UniqueDiffOn ℝ S) (hD : IsOpen D)
    (hf : Envelope m S D f (fun _ ↦ B)) (hmap : MapsTo (uncurry f) (S ×ˢ D) U)
    (hg' : ∀ v ∈ S, ∀ y ∈ D, ∀ n ≤ m, ‖iteratedFDerivWithin ℝ n g U (f v y)‖ ≤ C) :
    Envelope m S D (fun v y ↦ g (f v y)) (fun _ ↦ m.factorial*C*B^m) := by
  refine ⟨hg.comp hf.smooth hmap,fun v hv y hy n hn ↦ ?_⟩
  let F₀ := uncurry f ∘ rescale y
  have hmap' : MapsTo F₀ (domain S D y) U := hmap.comp (rescale_mapsTo S D y)
  have he : F₀ (v,0) = f v y := congrArg (uncurry f) (rescale_zero v y)
  have H := norm_iteratedFDerivWithin_comp_le (g := g) hg (smooth_rescale hf.smooth y)
    (by simp : (n:ℕ∞ω) ≤ ∞) hU.uniqueDiffOn (domain_uniqueDiff hS hD y) hmap' (center_mem hv hy)
    (C := C) (D := B)
    (fun i hi ↦ by change ‖iteratedFDerivWithin ℝ i g U (F₀ (v,0))‖ ≤ C; rw [he]; exact hg' v hv y hy i (hi.trans hn))
    (fun i hi hi' ↦ (hf.bound v hv y hy i (hi'.trans hn)).trans (le_self_pow₀ hB (by omega)))
  refine H.trans ?_
  have hFac : (n.factorial:ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_le hn
  gcongr

end Envelope
end GPFilament.WaveResidual
