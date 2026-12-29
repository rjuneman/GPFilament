/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.TransferSourceSymbols

/-! # Bounds for the pulled-back source -/

@[expose] public noncomputable section

open Set Function Metric ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.TransferSource

open ProfileUpdate SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ} {D b : ℝ} {N n : ℕ}
local notation "Source" => SourceData w N D b

abbrev metricRate : Rate := fun d ↦ d.ε^2*d.G
abbrev normalRate : Rate := fun d ↦ d.G^2*d.B
abbrev tailRate : Rate := fun d ↦ d.ε^2*(d.G^3*d.B)

private theorem metric_nonneg (d : Input) : 0 ≤ metricRate d := mul_nonneg (sq_nonneg _) d.G_pos.le
private theorem tail_nonneg (d : Input) : 0 ≤ tailRate d := by
  dsimp only [tailRate]
  positivity [d.G_pos,d.nonneg_B]
private theorem normal_nonneg (d : Input) : 0 ≤ normalRate d := mul_nonneg (sq_nonneg _) d.nonneg_B

private theorem a_bound (hD : 0 ≤ D) (hn : n ≤ N) :
    Estimate Source n shell metricRate 0 (fun d v y ↦ (d.T.a v y : ℂ)) := by
  have h : Estimate Source n shell metricRate 0 (fun d ↦ d.T.a) := by
    refine ⟨D,hD,fun d hd ↦ ?_⟩
    simpa only [metricRate,mul_assoc,mul_left_comm (d.ε^2) D] using
      restrict_normal (hd.operator.along.mono hn le_rfl) (shell_open d) (shell_full d)
  exact h.linear shell_open Complex.ofRealCLM

private theorem a₁_bound (hD : 0 ≤ D) (hn : n ≤ N) (j : Fin 2) :
    Estimate Source n shell metricRate 1 (fun d v y ↦ ((d.T.a₁ j v y/2 : ℝ) : ℂ)) := by
  have h : Estimate Source n shell metricRate 1 (fun d ↦ d.T.a₁ j) := by
    refine ⟨D,hD,fun d hd ↦ ?_⟩
    simpa only [metricRate,mul_assoc,mul_left_comm (d.ε^2) D] using
      restrict_normal ((hd.operator.mixed j).mono hn le_rfl) (shell_open d) (shell_full d)
  exact ((h.linear shell_open Complex.ofRealCLM).scalar shell_open (1/2)).congr (fun _ _ z _ ↦ by
    simp only [uncurry,Complex.ofRealCLM_apply,Complex.ofReal_div,Complex.ofReal_ofNat]; ring)

private theorem a₂_bound (hD : 0 ≤ D) (hn : n ≤ N) (j l : Fin 2) :
    Estimate Source n shell metricRate 2 (fun d v y ↦ (d.T.a₂ j l v y : ℂ)) := by
  have h : Estimate Source n shell metricRate 2 (fun d ↦ d.T.a₂ j l) := by
    refine ⟨D,hD,fun d hd ↦ ?_⟩
    simpa only [metricRate,mul_assoc,mul_left_comm (d.ε^2) D] using
      restrict_normal ((hd.operator.normal j l).mono hn le_rfl) (shell_open d) (shell_full d)
  exact h.linear shell_open Complex.ofRealCLM

private theorem tail_order (hw : IsVortexProfile w) (hD : 0 ≤ D) (hn : n+1 ≤ N) :
    Estimate Source n shell tailRate b
      (fun d v y ↦ metricTail d.T v y (J .along (exponent w) d v y) (J .along (fun d ↦ d.φ) d v y)
        (fun j ↦ totalNormal w j d v y) (fun j ↦ J (.normal j) (fun d ↦ d.φ) d v y)) := by
  have hAlong := exponent_along (w := w) (D := D) (b := b) hn
  have hNormal (j : Fin 2) := totalNormal_bound (D := D) (b := b) hw hn j
  have hf := source_deriv (w := w) (D := D) (b := b) hn .along
  have hg (j : Fin 2) := source_deriv (w := w) (D := D) (b := b) hn (.normal j)
  have hf₀ : Estimate Source n shell amp b (J .along (fun d ↦ d.φ)) := by
    simpa only [Direction.normalCount,Nat.cast_zero,sub_zero] using hf
  have hf₁ (j : Fin 2) : Estimate Source n shell amp (b-1) (J (.normal j) (fun d ↦ d.φ)) := by
    simpa only [Direction.normalCount,Nat.cast_one] using hg j
  have hAlong' := hAlong.mono (B := gPower 2) le_rfl le_rfl (fun d _ ↦ d.G_pos.le)
    (fun d _ ↦ by dsimp [bgG,gPower]; exact le_self_pow₀ d.scale.scales.1 (by decide : (2:ℕ) ≠ 0))
  have q₀ := (Estimate.mul shell_open hAlong' hf₀).reindex (B := normalRate)
    (fun _ _ ↦ rfl) (zero_add b)
  have q₁ (j : Fin 2) := ((Estimate.mul shell_open hAlong' (hf₁ j)).reindex (B := normalRate)
    (fun _ _ ↦ rfl) (zero_add (b-1))).add shell_open
      ((Estimate.mul shell_open (hNormal j) hf₀).reindex (B := normalRate) (fun _ _ ↦ rfl) (show -1+b = b-1 by ring))
  have q₂ (j l : Fin 2) := (Estimate.mul shell_open (hNormal j) (hf₁ l)).reindex (B := normalRate)
    (fun _ _ ↦ rfl) (show -1+(b-1) = b-2 by ring)
  have a₀ := (Estimate.mul shell_open (a_bound hD (by omega)) q₀).reindex (B := tailRate)
    (fun d _ ↦ by dsimp only [tailRate,metricRate,normalRate]; ring) (zero_add b)
  have a₁ (j : Fin 2) := (Estimate.mul shell_open (a₁_bound hD (by omega) j) (q₁ j)).reindex (B := tailRate)
    (fun d _ ↦ by dsimp only [tailRate,metricRate,normalRate]; ring) (show 1+(b-1) = b by ring)
  have a₂ (j l : Fin 2) := (Estimate.mul shell_open (a₂_bound hD (by omega) j l) (q₂ j l)).reindex (B := tailRate)
    (fun d _ ↦ by dsimp only [tailRate,metricRate,normalRate]; ring) (show 2+(b-2) = b by ring)
  have h₁ := Estimate.sum shell_open (s := Finset.univ) (fun j _ ↦ a₁ j) (fun d _ ↦ tail_nonneg d)
  have h₂ := Estimate.sum shell_open (s := Finset.univ) (fun j _ ↦
    Estimate.sum shell_open (s := Finset.univ) (fun l _ ↦ a₂ j l) (fun d _ ↦ tail_nonneg d)) (fun d _ ↦ tail_nonneg d)
  refine ((a₀.add shell_open h₁).add shell_open h₂).congr ?_
  intro d _ z _
  simp only [uncurry,metricTail,Pi.mul_apply,Fin.sum_univ_two]
  ring

/-- All three parts of the pairing have order `b - 2` after trading powers of
`ε` against the radial scale. This lets the whole pairing transfer as one symbol. -/
theorem pairing_bound (hw : IsVortexProfile w) (hD : 0 ≤ D) (hn : n+1 ≤ N) :
    Estimate Source n shell (sourceRate 5) (b-2) (pairing w) := by
  have hR (j : Fin 2) : Estimate Source n shell amp (b-1) (J (.normal j) (fun d ↦ d.φ)) := by
    simpa only [Direction.normalCount,Nat.cast_one] using source_deriv (w := w) (D := D) (b := b) hn (.normal j)
  have hLeading (j : Fin 2) := ((Estimate.mul shell_open (vortexJet_bound hw j) (hR j)).reindex
    (B := amp) (fun d _ ↦ one_mul d.B) (show -1+(b-1) = b-2 by ring))
  have hLead := (Estimate.sum shell_open (s := Finset.univ) (fun j _ ↦ hLeading j) (fun d _ ↦ d.nonneg_B)).mono
    (B := sourceRate 5) le_rfl le_rfl (fun d _ ↦ d.nonneg_B) (fun d _ ↦
      le_mul_of_one_le_left d.nonneg_B (one_le_pow₀ d.scale.scales.1))
  have hReg (j : Fin 2) := (Estimate.mul shell_open (exponent_normal (w := w) (D := D) (b := b) hn j) (hR j)).reindex
    (B := fun d ↦ d.ε^1*(d.G*d.B)) (fun d _ ↦ by dsimp [small,amp]; ring) (zero_add (b-1))
  have hReg' := (Estimate.sum shell_open (s := Finset.univ) (fun j _ ↦ hReg j) (fun d _ ↦ by
    positivity [d.eps_pos,d.G_pos,d.nonneg_B])).trade shell_full
  have hReg'' := hReg'.reindex (B := sourceRate 2) (fun d _ ↦ by dsimp only [sourceRate]; ring)
    (show b-1-(1:ℕ) = b-2 by norm_num; ring)
  have hRegular := hReg''.mono (B := sourceRate 5) le_rfl le_rfl (fun d _ ↦ sourceRate_nonneg d 2)
    (fun d _ ↦ mul_le_mul_of_nonneg_right (pow_le_pow_right₀ d.scale.scales.1 (by decide : 2 ≤ 5)) d.nonneg_B)
  have hTail' := (tail_order hw hD hn : Estimate Source n shell (fun d ↦ d.ε^2*(d.G^3*d.B)) b _).trade shell_full
  have hTail := hTail'.reindex (B := sourceRate 5) (fun d _ ↦ by dsimp only [sourceRate]; ring)
    (show b-(2:ℕ) = b-2 by norm_num)
  have H := ((hLead.add shell_open hRegular).add shell_open hTail).linear shell_open Complex.imCLM
  refine H.congr ?_
  intro d _ z _
  simp only [uncurry,pairing,totalNormal,Pi.mul_apply,add_mul,Finset.sum_add_distrib,Complex.imCLM_apply]
  rw [add_comm (∑ j, _) (∑ j, _)]

end GPFilament.TransferSource

end
