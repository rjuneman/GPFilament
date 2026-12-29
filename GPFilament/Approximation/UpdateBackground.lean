/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.UpdateVortex
public import GPFilament.Approximation.UpdateProfiles

/-! # Bounds for the differentiated background exponent -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.ProfileUpdate

variable {w : ℝ → ℝ} {a b : ℝ} {N m : ℕ} {V : Region}
variable {A : Rate} {p : ℝ}

abbrev okSmall (d : Input) : 0 ≤ small d := mul_nonneg d.eps_pos.le d.G_pos.le
abbrev okAmp (d : Input) : 0 ≤ amp d := d.nonneg_B
abbrev okG2 (d : Input) : 0 ≤ bgG2 d := sq_nonneg _

def logCorrection (w : ℝ → ℝ) : Field ℂ := fun d ↦ logFamily w d.φ
def logBackground (w : ℝ → ℝ) : Field ℂ := fun d ↦ logFamily w d.Ξ
def exponent (w : ℝ → ℝ) : Field ℂ := fun d ↦ d.κ + logBackground w d

theorem kappa_normal (hV : ∀ d, IsOpen (V d)) (hsub : ∀ d, V d ⊆ full d)
    (hm : m ≤ N) (j : Fin 2) :
    Estimate (Good w N a b) m V small 0 (J (.normal j) (fun d ↦ d.κ)) := by
  exact ((Estimate.of_symbol (fun d hd ↦ (hd.2.1.normal j).mono hm le_rfl)).restrict hV hsub).congr
    (fun _ _ _ _ ↦ rfl)

theorem kappa_modulus (hV : ∀ d, IsOpen (V d)) (hsub : ∀ d, V d ⊆ full d) (hm : m ≤ N) :
    Estimate (Good w N a b) m V small (-1) (fun d v y ↦ (d.κ v y).re) :=
  (Estimate.of_symbol (fun _ hd ↦ hd.2.1.modulus.mono hm le_rfl)).restrict hV hsub

theorem kappa_jet (hV : ∀ d, IsOpen (V d)) (hsub : ∀ d, V d ⊆ full d)
    (hm : m ≤ N) (i : Direction) :
    Estimate (Good w N a b) m V bgG2 (0-i.normalCount) (J i (fun d ↦ d.κ)) := by
  cases i with
  | normal j =>
    have H := (kappa_normal (w := w) (a := a) (b := b) hV hsub hm j).reindex
      (B := fun d ↦ d.ε^1*d.G) (fun d _ ↦ by rw [pow_one]) rfl
    exact (H.trade hsub).reindex (fun d _ ↦ by simp [bgG2,pow_two]) (by simp [Direction.normalCount])
  | along =>
    have H := (Estimate.of_symbol (fun d (hd : Good w N a b d) ↦ hd.2.1.along.mono hm le_rfl)).restrict hV hsub
    have H' := H.scale (B := bgG2) (c := 1) zero_le_one
      (fun d _ ↦ by simpa only [one_mul] using le_self_pow₀ d.scale.scales.1 (by decide : 2 ≠ 0))
    simp only [Direction.normalCount,Nat.cast_zero,sub_zero]
    exact H'.congr (fun _ _ _ _ ↦ rfl)
  | time =>
    have H := (Estimate.of_symbol (fun d (hd : Good w N a b d) ↦
      (hd.2.1.param d.T.τ (good_tau d hd)).mono hm le_rfl)).restrict hV hsub
    have H' := H.scale (B := bgG2) (c := 1) zero_le_one
      (fun d _ ↦ by simpa only [one_mul] using le_self_pow₀ d.scale.scales.1 (by decide : 2 ≠ 0))
    simp only [Direction.normalCount,Nat.cast_zero,sub_zero]
    exact H'.congr (fun _ _ _ _ ↦ rfl)

theorem kappa_smooth (hsub : ∀ d, V d ⊆ full d) (d : Input) (hd : Good w N a b d) :
    Smooth d.K (V d) d.κ :=
  hd.2.1.smooth.mono (prod_mono_right (hsub d))

theorem log_outer {f : Field ℂ} (w : ℝ → ℝ)
    (h : Estimate (Good w N a b) m outer A p (fun d ↦ psiFamily w (f d))) :
    Estimate (Good w N a b) m outer A p (fun d ↦ logFamily w (f d)) :=
  (h.scalar outer_open Complex.I).congr (fun d _ z hz ↦
    (logFamily_outer (fun y hy ↦ by linarith [hy.1]) d.K w (f d) hz).symm)

theorem log_outer_re {f : Field ℂ} (w : ℝ → ℝ)
    (h : Estimate (Good w N a b) m outer A p (fun d v y ↦ (psiFamily w (f d) v y).im)) :
    Estimate (Good w N a b) m outer A p (fun d v y ↦ (logFamily w (f d) v y).re) := by
  have H := h.linear outer_open (-ContinuousLinearMap.id ℝ ℝ)
  refine H.congr (fun d _ z hz ↦ ?_)
  change -(psiFamily w (f d) z.1 z.2).im = (logFamily w (f d) z.1 z.2).re
  have H := logFamily_outer (V := outer d) (fun y hy ↦ by linarith [hy.1]) d.K w (f d) hz
  change logFamily w (f d) z.1 z.2 = _ at H
  rw [H]
  simp [uncurry,Complex.mul_re]

theorem exponent_jet (_hw : IsVortexProfile w) (hV : ∀ d, IsOpen (V d))
    (hsub : ∀ d, V d ⊆ full d) (hm : m ≤ N)
    (h : Estimate (Good w N a b) (m+1) V small 0 (logBackground w)) (i : Direction) :
    Estimate (Good w N a b) m V bgG2 (0-i.normalCount) (J i (exponent w)) := by
  have h₁ := kappa_jet (w := w) (a := a) (b := b) hV hsub hm i
  have h₂ := (Estimate.derivative hV h (fun d _ ↦ okSmall d) good_tau i).scale
    (B := bgG2) (c := 1) zero_le_one (fun d _ ↦ by
      rw [one_mul]
      exact d.scale.scales.2.2.1.trans (one_le_pow₀ d.scale.scales.1))
  refine (h₁.add hV h₂).congr (fun d hd z hz ↦ ?_)
  obtain ⟨C,hC,H⟩ := h
  exact (D_add d.scale.unique (hV d) (kappa_smooth hsub d hd) (H d hd).smooth hz.1 hz.2 d.T.τ _).symm

theorem exponent_normal_core (hw : IsVortexProfile w) (hm : m+1 ≤ N) (j : Fin 2) :
    Estimate (Good w N a b) m core small 0 (J (.normal j) (exponent w)) := by
  have h := logPart_bound hw (core_hyp_Ξ (w := w) (a := a) (b := b) hm)
  have h₁ := kappa_normal (w := w) (a := a) (b := b) core_open core_full (Nat.le_succ m |>.trans hm) j
  have h₂ := (Estimate.derivative core_open h (fun d _ ↦ okSmall d) good_tau (.normal j)).order
    (q := 0) (by simp [Direction.normalCount]) (fun d _ ↦ okSmall d)
  refine (h₁.add core_open h₂).congr (fun d hd z hz ↦ ?_)
  obtain ⟨C,hC,H⟩ := h
  exact (D_add d.scale.unique (core_open d) (kappa_smooth core_full d hd) (H d hd).smooth hz.1 hz.2 d.T.τ _).symm

theorem exponent_re_core (hw : IsVortexProfile w) (hm : m ≤ N) :
    Estimate (Good w N a b) m core small 0 (fun d v y ↦ (exponent w d v y).re) := by
  have h₁ := (kappa_modulus (w := w) (a := a) (b := b) core_open core_full hm).order
    (q := 0) (by norm_num) (fun d _ ↦ okSmall d)
  have h₂ := (logPart_bound hw (core_hyp_Ξ (w := w) (a := a) (b := b) hm)).linear core_open Complex.reCLM
  exact (h₁.add core_open h₂).congr (fun _ _ _ _ ↦ rfl)

theorem exponent_re_outer (hm : m ≤ N) :
    Estimate (Good w N a b) m outer small (-1) (fun d v y ↦ (exponent w d v y).re) := by
  have h₁ := kappa_modulus (w := w) (a := a) (b := b) outer_open outer_full hm
  have h₂ := log_outer_re w (outer_Ξ_amp (w := w) (a := a) (b := b) hm)
  exact (h₁.add outer_open h₂).congr (fun _ _ _ _ ↦ rfl)

end GPFilament.ProfileUpdate
