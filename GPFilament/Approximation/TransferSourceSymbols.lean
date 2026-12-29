/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.TransferSourceTime
public import GPFilament.Approximation.TransferSourceMetric
public import GPFilament.Approximation.UpdateBackground
public import GPFilament.Approximation.UpdateProfiles

/-! # Symbols of the tube source and its coefficient pairing -/

@[expose] public noncomputable section

open Set Function Metric ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.TransferSource

open ProfileUpdate SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

def shell (d : Input) : Set ℝ² := annulus d.R

theorem shell_open (d : Input) : IsOpen (shell d) := annulus_open d.R

theorem shell_full (d : Input) : shell d ⊆ full d := fun _ h ↦ mem_ball_zero_iff.mpr h.2

theorem shell_outer (d : Input) : shell d ⊆ outer d := fun _ h ↦ ⟨(by norm_num : (3:ℝ) < 5).trans h.1,h.2⟩

structure SourceData (w : ℝ → ℝ) (N : ℕ) (D b : ℝ) (d : Input) : Prop where
  operator : IsSmallOperator N (D*d.G) d.ε d.K d.R d.T
  bg : IsSmallBackground w N d.G d.ε d.K d.R d.κ d.Ξ
  source : IsSymbol N d.B b (uSet d.K) (shell d) d.φ

abbrev gPower (j : ℕ) : Rate := fun d ↦ d.G^j
abbrev sourceRate (j : ℕ) : Rate := fun d ↦ d.G^j*d.B

variable {w : ℝ → ℝ} {D b : ℝ} {N n : ℕ}
local notation "Source" => SourceData w N D b

private theorem small_nonneg (d : Input) : 0 ≤ small d := mul_nonneg d.eps_pos.le d.G_pos.le
private theorem power_nonneg (d : Input) (j : ℕ) : 0 ≤ gPower j d := pow_nonneg d.G_pos.le j
theorem sourceRate_nonneg (d : Input) (j : ℕ) : 0 ≤ sourceRate j d :=
  mul_nonneg (power_nonneg d j) d.nonneg_B

theorem source_log (hn : n ≤ N) : Estimate Source n shell small 0 (logBackground w) := by
  have hRe : Estimate Source n shell small 0 (fun d v y ↦ (psiFamily w d.Ξ v y).re) :=
    Estimate.of_symbol (fun d hd ↦ restrict_normal (hd.bg.correction.phase.mono hn le_rfl) (shell_open d)
      (fun _ hy ↦ ⟨(by norm_num : (1:ℝ) < 5).trans hy.1,hy.2⟩))
  have hIm : Estimate Source n shell small (-1) (fun d v y ↦ (psiFamily w d.Ξ v y).im) :=
    Estimate.of_symbol (fun d hd ↦ restrict_normal (hd.bg.correction.amplitude.mono hn le_rfl) (shell_open d)
      (fun _ hy ↦ ⟨(by norm_num : (1:ℝ) < 5).trans hy.1,hy.2⟩))
  have h := from_components shell_open hRe (hIm.order (by norm_num) (fun d _ ↦ small_nonneg d))
  exact (h.scalar shell_open Complex.I).congr (fun d _ z hz ↦
    (logFamily_outer (V := shell d) (fun _ hy ↦ (by norm_num : (2:ℝ) ≤ 5).trans hy.1.le) d.K w d.Ξ hz).symm)

theorem source_exponent_smooth (d : Input) (hd : Source d) : Smooth d.K (shell d) (exponent w d) := by
  obtain ⟨_,_,h⟩ := source_log (w := w) (D := D) (b := b) (n := N) (N := N) le_rfl
  exact (hd.bg.smooth.mono (prod_mono_right (shell_full d))).add (h d hd).smooth

private theorem source_tau (d : Input) (hd : Source d) : ‖d.T.τ‖ ≤ 1 := hd.operator.time.2

theorem exponent_normal (hn : n+1 ≤ N) (j : Fin 2) :
    Estimate Source n shell small 0 (J (.normal j) (exponent w)) := by
  have h := (source_log (w := w) (D := D) (b := b) hn)
  have hκ : Estimate Source n shell small 0 (J (.normal j) (fun d ↦ d.κ)) :=
    ((Estimate.of_symbol (V := full) (fun d (hd : Source d) ↦ (hd.bg.normal j).mono
      (Nat.le_succ n |>.trans hn) le_rfl)).restrict shell_open shell_full).congr (fun _ _ _ _ ↦ rfl)
  have hD := (Estimate.derivative shell_open h (fun d _ ↦ small_nonneg d) source_tau (.normal j)).order
    (q := 0) (by simp [Direction.normalCount]) (fun d _ ↦ small_nonneg d)
  refine (hκ.add shell_open hD).congr ?_
  intro d hd z hz
  obtain ⟨_,_,hl⟩ := h
  exact (D_add d.scale.unique (shell_open d) (hd.bg.smooth.mono (prod_mono_right (shell_full d)))
    (hl d hd).smooth hz.1 hz.2 d.T.τ _).symm

theorem exponent_along (hn : n+1 ≤ N) : Estimate Source n shell bgG 0 (J .along (exponent w)) := by
  have h := (source_log (w := w) (D := D) (b := b) hn)
  have hκ : Estimate Source n shell bgG 0 (J .along (fun d ↦ d.κ)) :=
    ((Estimate.of_symbol (V := full) (fun d (hd : Source d) ↦ hd.bg.along.mono
      (Nat.le_succ n |>.trans hn) le_rfl)).restrict shell_open shell_full).congr (fun _ _ _ _ ↦ rfl)
  have hD := Estimate.derivative shell_open h (fun d _ ↦ small_nonneg d) source_tau .along
  have hD' : Estimate Source n shell bgG 0 (J .along (logBackground w)) :=
    hD.mono le_rfl (by simp [Direction.normalCount]) (fun d _ ↦ small_nonneg d)
      (fun d _ ↦ mul_le_of_le_one_left d.G_pos.le d.eps_le_one)
  refine (hκ.add shell_open hD').congr ?_
  intro d hd z hz
  obtain ⟨_,_,hl⟩ := h
  exact (D_add d.scale.unique (shell_open d) (hd.bg.smooth.mono (prod_mono_right (shell_full d)))
    (hl d hd).smooth hz.1 hz.2 d.T.τ _).symm

def vortexJet (w : ℝ → ℝ) (j : Fin 2) : ProfileUpdate.Field ℂ := fun d v y ↦
  ProfileUpdate.D d.K d.T.τ (.normal j) (vortexFamily w) v y / GLSolvability.vortex w y

theorem vortexJet_bound (hw : IsVortexProfile w) (j : Fin 2) : Estimate Source n shell uniform (-1) (vortexJet w j) := by
  have hW := (outerW_bound (S := Source) (m := n+1) hw).restrict shell_open shell_outer
  have hInv := (outerWinv_bound (S := Source) (m := n) hw).restrict shell_open shell_outer
  have hD := Estimate.derivative shell_open hW (fun _ _ ↦ zero_le_one) source_tau (.normal j)
  have h := (Estimate.mul shell_open hD hInv).reindex (B := uniform) (fun _ _ ↦ by simp only [uniform,mul_one])
    (show (0:ℝ)-(.normal j : Direction).normalCount + 0 = -1 by simp [Direction.normalCount])
  exact h.congr (fun _ _ _ _ ↦ (div_eq_mul_inv _ _).symm)

def totalNormal (w : ℝ → ℝ) (j : Fin 2) : ProfileUpdate.Field ℂ := fun d v y ↦
  J (.normal j) (exponent w) d v y + vortexJet w j d v y

theorem totalNormal_bound (hw : IsVortexProfile w) (hn : n+1 ≤ N) (j : Fin 2) :
    Estimate Source n shell (gPower 2) (-1) (totalNormal w j) := by
  have h := (exponent_normal (w := w) (D := D) (b := b) hn j).reindex
    (B := fun d ↦ d.ε^1*d.G) (fun d _ ↦ by rw [pow_one]) rfl
  have h₁ := (h.trade shell_full).reindex (B := gPower 2)
    (fun d _ ↦ by dsimp [gPower]; ring) (show (0:ℝ)-(1:ℕ) = -1 by norm_num)
  have h₂ := (vortexJet_bound (D := D) (b := b) (N := N) (n := n) hw j).mono (B := gPower 2) le_rfl le_rfl
    (fun _ _ ↦ zero_le_one) (fun d _ ↦ one_le_pow₀ d.scale.scales.1)
  exact h₁.add shell_open h₂

theorem source_deriv (hn : n+1 ≤ N) (j : Direction) :
    Estimate Source n shell amp (b-j.normalCount) (J j (fun d ↦ d.φ)) :=
  Estimate.derivative shell_open (Estimate.of_symbol (fun d (hd : Source d) ↦ hd.source.mono hn le_rfl))
    (fun d _ ↦ d.nonneg_B) source_tau j

def pairing (w : ℝ → ℝ) (d : Input) (v : ℝ × d.P) (y : ℝ²) : ℝ :=
  ((∑ j, totalNormal w j d v y * J (.normal j) (fun d ↦ d.φ) d v y) +
    metricTail d.T v y (J .along (exponent w) d v y) (J .along (fun d ↦ d.φ) d v y)
      (fun j ↦ totalNormal w j d v y) (fun j ↦ J (.normal j) (fun d ↦ d.φ) d v y)).im

end GPFilament.TransferSource

end
