/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.TubeCutoff
public import GPFilament.Approximation.FarSourceDerivatives

/-! # A single physical cutoff supported in the pure-phase exterior -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.FirstApproximation

open PhaseKernel TubeCutoff FarSource

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

structure IsWaveCutoff (L T ϱ : ℝ) (γ e₁ e₂ : ℝ → ℝ → ℝ³) (ζ : Field) : Prop where
  smooth : Smooth T ζ
  inside : ∀ s t, t ∈ Icc 0 T → ∀ z : ℝ², ‖z‖ < ϱ →
    ζ (tubePoint (γ · t) (e₁ · t) (e₂ · t) s z) t = 1 - matchingCutoff ϱ z
  zero_near : ∀ x t, t ∈ Icc 0 T → (∃ s, ‖x - γ s t‖ ≤ 7/8*ϱ) → ζ x t = 0
  one_far : ∀ x t, t ∈ Icc 0 T → (∀ s, ϱ ≤ ‖x - γ s t‖) → ζ x t = 1

theorem IsWaveCutoff.eqOn {L T ϱ : ℝ} (hL : 0 < L)
    {γ e₁ e₂ : ℝ → ℝ → ℝ³} {ζ ψ : Field}
    (hζ : IsWaveCutoff L T ϱ γ e₁ e₂ ζ) (hψ : IsWaveCutoff L T ϱ γ e₁ e₂ ψ)
    {lam : ℝ → ℝ}
    (hf : ∀ t ∈ Icc 0 T, IsFramedCurve (lam t) (γ · t) (e₁ · t) (e₂ · t))
    (hper : ∀ t ∈ Icc 0 T, Periodic (γ · t) L)
    (hρ : ∀ t ∈ Icc 0 T, IsTubeRadius L (γ · t) ϱ) :
    EqOn (uncurry ζ) (uncurry ψ) (slab T) := by
  intro q hq
  by_cases H : ∀ s, ϱ ≤ ‖q.1 - γ s q.2‖
  · exact (hζ.one_far _ _ hq.2 H).trans (hψ.one_far _ _ hq.2 H).symm
  · push Not at H
    obtain ⟨s,hs⟩ := H
    have D : infDist q.1 (range (γ · q.2)) < ϱ :=
      (infDist_le_dist_of_mem (mem_range_self s)).trans_lt (by rwa [dist_eq_norm])
    obtain ⟨u,hu,he⟩ := (tubePoint_bijOn (hf _ hq.2) hL (hper _ hq.2) (hρ _ hq.2)).surjOn D
    change tubePoint (γ · q.2) (e₁ · q.2) (e₂ · q.2) u.1 u.2 = q.1 at he
    have hz := mem_ball_zero_iff.mp hu.2
    exact (he ▸ hζ.inside u.1 _ hq.2 u.2 hz).trans (he ▸ hψ.inside u.1 _ hq.2 u.2 hz).symm

theorem wave_cutoff {L m₀ : ℝ} (hL : 0 < L) (hm₀ : 0 < m₀) (M : ℕ → ℝ) :
    ∃ d > 0, ∀ {ϱ : ℝ}, 0 < ϱ → ϱ ≤ d → ∀ n : ℕ, ∃ C ≥ 0,
      ∀ {T : ℝ} {γ e₁ e₂ : ℝ → ℝ → ℝ³} {lam : ℝ → ℝ}, 0 < T →
      IsTubeFamily L (n+3) M m₀ (Icc 0 T) lam γ e₁ e₂ →
      ∃ ζ : Field, IsWaveCutoff L T ϱ γ e₁ e₂ ζ ∧ Bounded T n C ζ ∧
        ∀ t ∈ Icc 0 T, IsTubeRadius L (γ · t) ϱ := by
  obtain ⟨d,hd,h⟩ := tube_cutoff (P := ℝ) hL hm₀ M
  obtain ⟨r,hr,hTube⟩ := uniform_radius (P := ℝ) hL hm₀ M
  refine ⟨min d r,lt_min hd hr,?_⟩
  intro ϱ hϱ hϱd n
  obtain ⟨C,h⟩ := h n
  let D := 1 + ∑ k ∈ Finset.range (n+1), |C| * (ϱ^k)⁻¹
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D,hD,?_⟩
  intro T γ e₁ e₂ lam hT hG
  have hK := uniqueDiffOn_Icc hT
  obtain ⟨χ,hχ,hpull,hval,hb⟩ := h hϱ (hϱd.trans (min_le_left _ _)) (convex_Icc 0 T) hK hG
  let ζ : Field := 1 - χ
  have hζS : Smooth T ζ := contDiffOn_const.sub hχ
  refine ⟨ζ,⟨hζS,?_,?_,?_⟩,⟨hζS,hD,?_⟩,
    fun t ht ↦ hTube (by omega : 2 ≤ n+3) hK hG t ht ϱ ⟨hϱ,hϱd.trans (min_le_right _ _)⟩⟩
  · intro s t ht z hz
    exact congrArg (fun a : ℝ ↦ 1-a) (hpull t ht s z (hz.trans_le (hϱd.trans (min_le_left _ _))))
  · rintro x t ht ⟨s,hs⟩
    change 1 - χ x t = 0
    rw [(hval t ht x).2.2 s hs,sub_self]
  · intro x t ht hs
    change 1 - χ x t = 1
    rw [(hval t ht x).2.1 hs,sub_zero]
  · intro k hk x t ht
    have hCk := hb k hk x t ht
    have hbound : C*(ϱ^k)⁻¹ ≤ D-1 := by
      have hh := Finset.single_le_sum (f := fun k ↦ |C| * (ϱ^k)⁻¹)
        (fun k _ ↦ by positivity) (Finset.mem_range.mpr (by omega : k < n+1))
      have hc := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity : 0 ≤ (ϱ^k)⁻¹)
      dsimp [D]
      linarith
    have hU : UniqueDiffOn ℝ (slab T) := uniqueDiffOn_univ.prod hK
    change ‖iteratedFDerivWithin ℝ k ((fun _ : ℝ³ × ℝ ↦ (1:ℝ)) - uncurry χ)
      (slab T) (x,t)‖ ≤ D*1
    rw [iteratedFDerivWithin_sub_apply (g := uncurry χ)
      (f := fun _ : ℝ³ × ℝ ↦ (1:ℝ)) (contDiffWithinAt_const) ((hχ (x,t) ⟨mem_univ _,ht⟩).of_le (by simp))
      hU ⟨mem_univ _,ht⟩,mul_one]
    have hOne := (JetBound.const (N := n) (S := slab T) (1:ℝ)).bound k hk (x,t) ⟨mem_univ _,ht⟩
    rw [norm_one] at hOne
    exact (norm_sub_le (iteratedFDerivWithin ℝ k (fun _ : ℝ³ × ℝ ↦ (1:ℝ))
      (slab T) (x,t)) (iteratedFDerivWithin ℝ k (uncurry χ) (slab T) (x,t))).trans
      (by linarith)

end GPFilament.FirstApproximation
