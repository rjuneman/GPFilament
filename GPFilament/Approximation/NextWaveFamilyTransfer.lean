/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.ParamJetCalculus
public import GPFilament.Approximation.NextWave

/-! # Transfer of the single-wave bounds along equality on the slab -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff Laplacian

namespace GPFilament.NextWaveFamily

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Set.Icc (0 : ℝ) T)

variable {T : ℝ} {a b : ℝ³ → ℝ → ℝ}

private theorem slabBound_congr {m : ℕ} {B : ℝ} (h : HasSlabBound T m B a)
    (he : ∀ x t, t ∈ Icc 0 T → a x t = b x t) : HasSlabBound T m B b := by
  have he' : EqOn (uncurry a) (uncurry b) (slab T) := fun z hz ↦ he z.1 z.2 hz.2
  refine ⟨h.1,fun k hk x t ht ↦ ?_⟩
  change ‖iteratedFDerivWithin ℝ k (uncurry b) (slab T) (x,t)‖ ≤ B
  rw [← iteratedFDerivWithin_congr (𝕜 := ℝ) he' (show (x,t) ∈ slab T from ⟨mem_univ _,ht⟩) k]
  exact h.2 k hk x t ht

private theorem sobolevBound_congr {m : ℕ} {B : ℝ} (h : HasSobolevBound T m B a)
    (he : ∀ x t, t ∈ Icc 0 T → a x t = b x t) : HasSobolevBound T m B b := by
  have he' : EqOn (uncurry a) (uncurry b) (slab T) := fun z hz ↦ he z.1 z.2 hz.2
  refine ⟨h.1,fun k hk t ht ↦ ?_⟩
  have hEq : (fun x ↦ ‖iteratedFDerivWithin ℝ k (uncurry b) (slab T) (x,t)‖^2) =
      fun x ↦ ‖iteratedFDerivWithin ℝ k (uncurry a) (slab T) (x,t)‖^2 := by
    funext x
    rw [iteratedFDerivWithin_congr he' (show (x,t) ∈ slab T from ⟨mem_univ _,ht⟩) k]
  rw [hEq]
  exact h.2 k hk t ht

theorem rate_congr (he : ∀ x t, t ∈ Icc 0 T → a x t = b x t) (x : ℝ³)
    (t : ℝ) (ht : t ∈ Icc 0 T) : slabRate T a x t = slabRate T b x t :=
  derivWithin_congr (he x) (he x t ht)

theorem outerWave_congr {ε A B B' : ℝ} {m : ℕ} {F H a' b' : ℝ³ → ℝ → ℝ}
    (hT : 0 < T) (h : IsOuterWave ε T m A B B' F H a b)
    (ha : ∀ x t, t ∈ Icc 0 T → a x t = a' x t) (hb : ∀ x t, t ∈ Icc 0 T → b x t = b' x t) :
    IsOuterWave ε T m A B B' F H a' b' := by
  have har := rate_congr ha
  have hbr := rate_congr hb
  have harr := rate_congr har
  have hspace (t : ℝ) (ht : t ∈ Icc 0 T) : (a · t) = (a' · t) := funext fun x ↦ ha x t ht
  have hderiv (j : Fin 3) (x : ℝ³) (t : ℝ) (ht : t ∈ Icc 0 T) :
      slabDeriv a j x t = slabDeriv a' j x t := by unfold slabDeriv; rw [hspace t ht]
  refine ⟨⟨h.smooth.1.congr (fun z hz ↦ (ha z.1 z.2 hz.2).symm),
      h.smooth.2.congr (fun z hz ↦ (hb z.1 z.2 hz.2).symm)⟩,?_,?_,?_,
    slabBound_congr h.value ha,fun j ↦ ⟨slabBound_congr (h.gradient j).1 (hderiv j),
      sobolevBound_congr (h.gradient j).2 (hderiv j)⟩,
    ⟨slabBound_congr h.rate.1 har,sobolevBound_congr h.rate.2 har⟩,
    ⟨slabBound_congr h.size.1 hb,sobolevBound_congr h.size.2 hb⟩,
    ⟨slabBound_congr h.size_rate.1 hbr,sobolevBound_congr h.size_rate.2 hbr⟩⟩
  · intro x
    have ht : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
    rw [← ha x 0 ht,← har x 0 ht]
    exact h.initial x
  · intro x t ht
    rw [← harr x t ht,← hspace t ht]
    exact h.wave x t ht
  · intro x t ht
    rw [← hb x t ht,← har x t ht]
    exact h.amplitude x t ht

end GPFilament.NextWaveFamily

end
