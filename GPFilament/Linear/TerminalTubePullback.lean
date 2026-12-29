/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TerminalTubeDilation
public import GPFilament.Approximation.TransferSymbolTube
import GPFilament.Approximation.FarSourceDerivatives
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # The outer phase and amplitude pulled back to a terminal tube -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.TerminalTube

open PhaseKernel ProfileUpdate TransferSymbol ContinuousLinearMap

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "TubePointType" => (ℝ × ℝ²) × ℝ
local notation "Q" => (ℝ × ℝ) × ℝ²
local notation "W" => ℝ³ × ℝ
local notation "Slab" T => Set.prod (univ : Set ℝ³) (Icc (0 : ℝ) T)

set_option maxHeartbeats 1500000

def rearrange : Q →L[ℝ] TubePointType :=
  (((fst ℝ ℝ ℝ).comp (fst ℝ (ℝ × ℝ) ℝ²)).prod (snd ℝ (ℝ × ℝ) ℝ²)).prod
    ((snd ℝ ℝ ℝ).comp (fst ℝ (ℝ × ℝ) ℝ²))

theorem norm_rearrange : ‖rearrange‖ ≤ 1 := by
  refine rearrange.opNorm_le_bound zero_le_one fun p ↦ ?_
  change ‖((p.1.1,p.2),p.1.2)‖ ≤ 1 * ‖p‖
  simp only [one_mul, Prod.norm_def]
  exact max_le (max_le (le_max_of_le_left (le_max_left _ _)) (le_max_right _ _))
    (le_max_of_le_left (le_max_right _ _))

def spacetimeTube (γ e₁ e₂ : ℝ → ℝ → ℝ³) (p : Q) : W :=
  (tubeMap γ e₁ e₂ (rearrange p), p.1.2)

theorem tube_map_family {d : ℝ} (hd : d ≤ 1) (n : ℕ) (M : ℕ → ℝ) :
    ∃ B ≥ 1, ∀ {L m T : ℝ} {ell : ℝ → ℝ} {γ e₁ e₂ : ℝ → ℝ → ℝ³},
      0 < T → IsTubeFamily L n M m (Icc 0 T) ell γ e₁ e₂ →
      let S := uSet (Icc 0 T) ×ˢ ball (0 : ℝ²) d
      let F := spacetimeTube γ e₁ e₂
      ContDiffOn ℝ ∞ F S ∧ MapsTo F S (Slab T) ∧
        ∀ j, 1 ≤ j → j ≤ n → ∀ p ∈ S, ‖iteratedFDerivWithin ℝ j F S p‖ ≤ B ^ j := by
  obtain ⟨B,hB,hTube⟩ := tubeMap_jet (P := ℝ) n M hd
  refine ⟨max 1 B, le_max_left _ _, ?_⟩
  intro L m T ell γ e₁ e₂ hT hF S F
  have hI := uniqueDiffOn_Icc hT
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_univ.prod hI).prod isOpen_ball.uniqueDiffOn
  have hV : UniqueDiffOn ℝ (tubeDomain d ×ˢ Icc 0 T) :=
    (isOpen_univ.prod isOpen_ball).uniqueDiffOn.prod hI
  have hm : MapsTo rearrange S (tubeDomain d ×ˢ Icc 0 T) :=
    fun p hp ↦ ⟨⟨hp.1.1,hp.2⟩,hp.1.2⟩
  have hX := (hTube hI hF).affine rearrange.toContinuousAffineMap hV hS hm norm_rearrange
  let L : Q →L[ℝ] ℝ := (snd ℝ ℝ ℝ).comp (fst ℝ (ℝ × ℝ) ℝ²)
  have hL : ‖L‖ ≤ 1 := by
    refine L.opNorm_le_bound zero_le_one fun p ↦ ?_
    change ‖p.1.2‖ ≤ 1 * ‖p‖
    rw [one_mul]
    exact (_root_.norm_snd_le _).trans (_root_.norm_fst_le _)
  have hTj (j : ℕ) (hj : 1 ≤ j) (p : Q) (hp : p ∈ S) :
      ‖iteratedFDerivWithin ℝ j L S p‖ ≤ 1 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have h : EqOn (fderivWithin ℝ L S) (fun _ ↦ L) S :=
      fun x hx ↦ L.hasFDerivWithinAt.fderivWithin (hS x hx)
    rw [← norm_iteratedFDerivWithin_fderivWithin hS hp, h.iteratedFDerivWithin k hp]
    exact (JetBound.const (N := k) (S := S) L).bound k le_rfl p hp |>.trans hL
  refine ⟨hX.smooth.prodMk L.contDiff.contDiffOn, fun _ hp ↦ ⟨mem_univ _,hp.1.2⟩, ?_⟩
  intro j hj hjn p hp
  change ‖iteratedFDerivWithin ℝ j (fun q ↦ ((tubeMap γ e₁ e₂ ∘ ⇑rearrange.toContinuousAffineMap) q, L q)) S p‖ ≤ _
  rw [iteratedFDerivWithin_prodMk (hX.smooth p hp) (L.contDiff.contDiffWithinAt) hS hp
    (by simp : (j : ℕ∞ω) ≤ ∞), ContinuousMultilinearMap.opNorm_prod]
  exact (max_le_max (hX.bound j hjn p hp) (hTj j hj p hp)).trans
    (by rw [max_comm B 1]; exact le_self_pow₀ (le_max_left (1 : ℝ) B) (by omega))

theorem centered_comp_bound {D T a : ℝ} {n : ℕ} {F : Q → W} {f : W → ℝ}
    (hT : 0 < T) (_ha : 0 ≤ a)
    (hF : ContDiffOn ℝ ∞ F (uSet (Icc 0 T) ×ˢ ball (0 : ℝ²) D))
    (hm : MapsTo F (uSet (Icc 0 T) ×ˢ ball (0 : ℝ²) D) (Slab T))
    (hf : ContDiffOn ℝ ∞ f (Slab T))
    {C : ℝ} (hC : 0 ≤ C)
    (hfb : ∀ i, 1 ≤ i → i ≤ n → ∀ p ∈ Slab T, ‖iteratedFDerivWithin ℝ i f (Slab T) p‖ ≤ C)
    (hFb : ∀ i, 1 ≤ i → i ≤ n → ∀ p ∈ uSet (Icc 0 T) ×ˢ ball (0 : ℝ²) D,
      ‖iteratedFDerivWithin ℝ i F (uSet (Icc 0 T) ×ˢ ball (0 : ℝ²) D) p‖ ≤ a ^ i)
    {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) {p : Q} (hp : p ∈ uSet (Icc 0 T) ×ˢ ball (0 : ℝ²) D) :
    ‖iteratedFDerivWithin ℝ j (f ∘ F) (uSet (Icc 0 T) ×ˢ ball (0 : ℝ²) D) p‖ ≤
      j.factorial * C * a ^ j := by
  let V := uSet (Icc 0 T) ×ˢ ball (0 : ℝ²) D
  have hSlab : UniqueDiffOn ℝ (Slab T) := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have hV : UniqueDiffOn ℝ V := (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)).prod
    isOpen_ball.uniqueDiffOn
  let g (x : W) := f x + (-f (F p))
  have hg : ContDiffOn ℝ ∞ g (Slab T) := hf.add contDiffOn_const
  have hshift (i : ℕ) (hi : 1 ≤ i) :
      iteratedFDerivWithin ℝ i g (Slab T) (F p) =
        iteratedFDerivWithin ℝ i f (Slab T) (F p) := by
    have H := fun_iteratedFDerivWithin_add_apply ((hf _ (hm hp)).of_le
      (by simp : (i : ℕ∞ω) ≤ ∞)) (contDiffWithinAt_const (c := -f (F p))) hSlab (hm hp)
    rw [iteratedFDerivWithin_const_of_ne (by omega : i ≠ 0), Pi.zero_apply, add_zero] at H
    exact H
  have hg₀ (i : ℕ) (hi : i ≤ j) : ‖iteratedFDerivWithin ℝ i g (Slab T) (F p)‖ ≤ C := by
    by_cases hz : i = 0
    · subst i; simpa [g] using hC
    · rw [hshift i (by omega)]
      exact hfb i (by omega) (hi.trans hjn) _ (hm hp)
  have H := norm_iteratedFDerivWithin_comp_le hg hF (by simp : (j : ℕ∞ω) ≤ ∞)
    hSlab hV hm hp hg₀ (fun i hi hi' ↦ hFb i hi (hi'.trans hjn) p hp)
  have he : iteratedFDerivWithin ℝ j (g ∘ F) V p = iteratedFDerivWithin ℝ j (f ∘ F) V p := by
    change iteratedFDerivWithin ℝ j (fun x ↦ (f ∘ F) x + (-f (F p))) V p = _
    have H := fun_iteratedFDerivWithin_add_apply (((hf.comp hF hm) p hp).of_le
      (by simp : (j : ℕ∞ω) ≤ ∞)) (contDiffWithinAt_const (c := -f (F p))) hV hp
    rw [iteratedFDerivWithin_const_of_ne (by omega : j ≠ 0), Pi.zero_apply, add_zero] at H
    exact H
  rwa [he] at H

end GPFilament.TerminalTube
