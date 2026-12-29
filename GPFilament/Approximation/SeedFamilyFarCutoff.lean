/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.SeedFamilyFarGeometry
public import GPFilament.Approximation.SlowSourceCutoff
import GPFilament.Approximation.FarSourceAnalytic

/-! # The compact correction to the dipole terms of the seed wave -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.SeedFamily

open FarSource FarPhase
open SlowExterior (dipole)

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

def dipoleSum (d : Fin 3 → Q → ℝ) : ℝ³ → Q → ℝ := fun x t ↦ ∑ j, d j t * dipole j x

def cutoffCorrection (ζ : ℝ³ → Q → ℝ) (d : Fin 3 → Q → ℝ) : ℝ³ → Q → ℝ :=
  (ζ-1) * dipoleSum d

theorem cutoffCorrection_cubic {R : ℝ} (_hR : 0 < R) (n : ℕ) :
    ∃ C ≥ 0, ∀ {S₀ : Set Q} {A B : ℝ} {ζ : ℝ³ → Q → ℝ} {d : Fin 3 → Q → ℝ}, Convex ℝ S₀ → UniqueDiffOn ℝ S₀ → 0 ≤ A → 0 ≤ B →
      Bounds n (univ ×ˢ S₀) (uncurry ζ) (fun _ ↦ A) → (∀ j, Bounds n ((univ : Set ℝ³) ×ˢ S₀) (fun z ↦ d j z.2) (fun _ ↦ B)) →
      (∀ x, ∀ t ∈ S₀, R ≤ ‖x‖ → ζ x t = 1) →
      Bounds n (univ ×ˢ S₀) (uncurry (cutoffCorrection ζ d)) (fun z ↦ C*(A+1)*B*Wave.weight z.1) := by
  let R₀ := max 1 R
  have hR₀ : 1 ≤ R₀ := le_max_left _ _
  let W := ball (0:ℝ³) (R₀+1)
  have hW : IsOpen W := isOpen_ball
  obtain ⟨D,hD,h⟩ := dipole_local_bounds (Q := Q) (by linarith : 1 ≤ R₀+1) n
  let I := ContinuousLinearMap.mul ℝ ℝ
  let Dmul := ‖I‖*(2:ℝ)^n
  let C := (2*R₀)^3*Dmul*(3*(Dmul*D))
  have hC : 0 ≤ C := by dsimp [C,Dmul]; positivity
  refine ⟨C,hC,?_⟩
  intro S₀ A B ζ d hKC hKu hA hB hζ hd hcut
  have hS := hW.uniqueDiffOn.prod hKu
  have hD₀ : ContDiffOn ℝ ∞ (uncurry (dipoleSum d)) (univ ×ˢ S₀) := by
    change ContDiffOn ℝ ∞ (fun z : ℝ³ × Q ↦ ∑ j, d j z.2*dipole j z.1) (univ ×ˢ S₀)
    exact ContDiffOn.sum (fun j _ ↦ (hd j).smooth.mul
      ((potential_gradient_smooth (EuclideanSpace.single j 1)).comp contDiff_fst).contDiffOn)
  have hcutS : ContDiffOn ℝ ∞ (uncurry (cutoffCorrection ζ d)) (univ ×ˢ S₀) :=
    (hζ.smooth.sub contDiffOn_const).mul hD₀
  have hζ₁ : Bounds n (W ×ˢ S₀) (uncurry (ζ-1)) (fun _ ↦ A+1) := by
    have H := (hζ.seedRestrict hW).add (Bounds.ofJetBound
      (PhaseKernel.JetBound.const (N := n) (S := W ×ˢ S₀) (-1:ℝ))) hS
    exact (H.congr (fun _ _ ↦ sub_eq_add_neg _ _)).mono (fun _ _ ↦ by simp)
  have hp (j : Fin 3) : Bounds n (W ×ˢ S₀) (fun z ↦ d j z.2*dipole j z.1) (fun _ ↦ Dmul*B*D) :=
    ((hd j).seedRestrict hW).bilinear I (h hKC hKu j) hS
  have hs (J : Finset (Fin 3)) :
      Bounds n (W ×ˢ S₀) (fun z ↦ ∑ j ∈ J, d j z.2*dipole j z.1)
        (fun _ ↦ (J.card:ℝ)*(Dmul*B*D)) := by
    classical
    induction J using Finset.induction_on with
    | empty => simpa using Bounds.ofJetBound (PhaseKernel.JetBound.const (N := n) (S := W ×ˢ S₀) (0:ℝ))
    | insert j J hj ih =>
      simpa only [Finset.sum_insert hj,Finset.card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
        using (hp j).add ih hS
  have hN : Bounds n (W ×ˢ S₀) (uncurry (cutoffCorrection ζ d))
      (fun _ ↦ Dmul*(A+1)*(3*(Dmul*B*D))) := by
    have H := hζ₁.bilinear I (hs Finset.univ) hS
    refine (H.congr (g := uncurry (cutoffCorrection ζ d)) (fun _ _ ↦ rfl)).mono (fun _ _ ↦ ?_)
    simp [Dmul]
  let W' : Set ℝ³ := {x | R₀ < ‖x‖}
  have hW' : IsOpen W' := isOpen_lt continuous_const continuous_norm
  have hF : Bounds n (W' ×ˢ S₀) (uncurry (cutoffCorrection ζ d)) (fun _ ↦ 0) := by
    refine ((Bounds.ofJetBound (PhaseKernel.JetBound.const (N := n) (S := W' ×ˢ S₀) (0:ℝ))).congr
      (fun z hz ↦ ?_)).mono (fun _ _ ↦ by simp)
    have hx : R < ‖z.1‖ := (le_max_right 1 R).trans_lt hz.1
    change (ζ z.1 z.2-1)*dipoleSum d z.1 z.2 = 0
    rw [hcut z.1 z.2 hz.2 hx.le,sub_self,zero_mul]
  have H := family_weighted_bound (d := 3) (f := uncurry (cutoffCorrection ζ d))
    (B := Dmul*(A+1)*(3*(Dmul*B*D))) (by dsimp [Dmul]; positivity) hR₀
    (fun k hk x hx t ht ↦ family_local_bound hW hN (mem_ball_zero_iff.mpr (by linarith)) ht hk)
    (fun k hk x hx t ht ↦ (family_local_bound hW' hF hx ht hk).trans (by dsimp [Dmul]; positivity))
  refine ⟨hcutS,fun k hk x hx ↦ (H k hk x.1 x.2 hx.2).trans_eq ?_⟩
  change _ = C*(A+1)*B*(√(1+‖x.1‖^2)^3)⁻¹
  dsimp [C]
  ring

end GPFilament.SeedFamily

end
