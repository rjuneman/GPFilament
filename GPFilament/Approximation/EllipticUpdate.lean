/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.UpdateVortex
public import GPFilament.Approximation.EllipticCommutator

/-! # Updating the stage with an elliptic correction -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.EllipticBatch

open ProfileUpdate SymbolCalculus

local notation "Fields" => ProfileUpdate.Field

def residual (w : ℝ → ℝ) (Ξ : Fields ℂ) : Fields ℂ :=
  fun d ↦ stageResidual w d.T d.K d.κ (Ξ d)

def cutCorrection (g : Fields ℂ) : Fields ℂ := fun d ↦ cutProfile d.R (g d)

def baseProfile : Fields ℂ := Input.Ξ

def increment (w : ℝ → ℝ) (Ξ g : Fields ℂ) : Fields ℂ :=
  fun d v y ↦ residual w (Ξ+cutCorrection g) d v y - residual w Ξ d v y -
    GLSolvability.linearizedOp w (cutCorrection g d v) y

def SmoothCentered (S : Input → Prop) (g : Fields ℂ) : Prop :=
  ∀ d, S d → Smooth d.K univ (g d) ∧ ∀ v, g d v 0 = 0

def PeriodicFamily (S : Input → Prop) (Ξ g : Fields ℂ) : Prop :=
  ∀ d, S d → ∀ u, IsStagePeriodic d.T d.K d.R u d.κ (Ξ d) → PeriodicOn d.K univ u (g d)

theorem cutCorrection_periodic {S : Input → Prop} {Ξ f : Fields ℂ}
    (h : PeriodicFamily S Ξ f) {d : Input} (hd : S d) {u : ℝ}
    (hu : IsStagePeriodic d.T d.K d.R u d.κ (Ξ d)) :
    PeriodicOn d.K (full d) u (cutCorrection f d) := by
  intro z hz
  have H := h d hd u hu (x := z) ⟨hz.1,mem_univ _⟩
  exact congrArg (fun c : ℂ ↦ (matchingCutoff (d.R/2) z.2 : ℂ)*c) H

theorem SmoothCentered.add {S : Input → Prop} {f g : Fields ℂ}
    (h : SmoothCentered S f) (hg : SmoothCentered S g) :
    SmoothCentered S (f+g) := by
  intro d hd
  refine ⟨(h d hd).1.add (hg d hd).1,fun v ↦ ?_⟩
  change f d v 0 + g d v 0 = 0
  rw [(h d hd).2 v,(hg d hd).2 v,add_zero]

theorem SmoothCentered.neg {S : Input → Prop} {f : Fields ℂ}
    (h : SmoothCentered S f) : SmoothCentered S (-f) := by
  intro d hd
  refine ⟨(h d hd).1.neg,fun v ↦ ?_⟩
  change -f d v 0 = 0
  rw [(h d hd).2 v,neg_zero]

theorem PeriodicFamily.add {S : Input → Prop} {Ξ f g : Fields ℂ}
    (h : PeriodicFamily S Ξ f) (hg : PeriodicFamily S (Ξ+cutCorrection f) g) :
    PeriodicFamily S Ξ (f+g) := by
  intro d hd u hu
  exact (h d hd u hu).add (hg d hd u (periodic_update hu (cutCorrection_periodic h hd hu)))

theorem stageScale_large {d : Input} {G : ℝ} (hG : d.G ≤ G) (hε : d.ε*G ≤ 1) :
    IsStageScale G d.ε d.R d.K := by
  obtain ⟨h₁,h₂,_,h₄,h₅,h₆,h₇⟩ := d.scale.scales
  exact ⟨d.scale.convex,d.scale.unique,h₁.trans hG,h₂,hε,h₄,h₅.trans hG,
    h₆.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hG d.eps_pos.le) (radius_pos d).le),
    h₇.trans hG⟩

theorem smallOperator_large {d : Input} {G : ℝ} {M N : ℕ} (hm : M ≤ N) (hG : d.G ≤ G)
    (h : IsSmallOperator N d.G d.ε d.K d.R d.T) : IsSmallOperator M G d.ε d.K d.R d.T := by
  have h₁ := mul_le_mul_of_nonneg_left hG (sq_nonneg d.ε)
  have h₂ := mul_le_mul_of_nonneg_left hG d.eps_pos.le
  exact ⟨h.time,h.along.mono hm h₁,fun j ↦ (h.mixed j).mono hm h₁,
    fun j k ↦ (h.normal j k).mono hm h₁,fun i ↦ (h.params i).mono hm h₁,fun j ↦ (h.drift j).mono hm h₂⟩

theorem field_mono_pointwise {w : ℝ → ℝ} {d : Input} {m n : ℕ} {a b : ℝ}
    {B B' : ℝ} {f : Family d.P} (h : IsFieldSymbol w m B a b (uSet d.K) d.R f)
    (hn : n ≤ m) (hB : B ≤ B') : IsFieldSymbol w n B' a b (uSet d.K) d.R f :=
  ⟨h.core.mono hn hB,h.phase.mono hn hB,h.amplitude.mono hn hB⟩

theorem smallBackground_large {w : ℝ → ℝ} {d : Input} {G : ℝ} {M N : ℕ} {Ξ : Family d.P}
    (hm : M ≤ N) (hG : d.G ≤ G) (h : IsSmallBackground w N d.G d.ε d.K d.R d.κ Ξ) :
    IsSmallBackground w M G d.ε d.K d.R d.κ Ξ := by
  have hε := mul_le_mul_of_nonneg_left hG d.eps_pos.le
  exact ⟨h.smooth,h.modulus.mono hm hε,fun j ↦ (h.normal j).mono hm hε, h.along.mono hm hG,
    fun u hu ↦ (h.param u hu).mono hm hG,field_mono_pointwise h.correction hm hε⟩

theorem smallBackground_replace {w : ℝ → ℝ} {d : Input} {G H : ℝ} {M N : ℕ} {Ξ f : Family d.P}
    (hm : M ≤ N) (hG : G ≤ H) (h : IsSmallBackground w N G d.ε d.K d.R d.κ Ξ)
    (hf : IsFieldSymbol w M (d.ε*H) 0 (-1) (uSet d.K) d.R f) :
    IsSmallBackground w M H d.ε d.K d.R d.κ f := by
  have hε := mul_le_mul_of_nonneg_left hG d.eps_pos.le
  exact ⟨h.smooth,h.modulus.mono hm hε,fun j ↦ (h.normal j).mono hm hε,h.along.mono hm hG,
    fun u hu ↦ (h.param u hu).mono hm hG,hf⟩

theorem update_rule {w : ℝ → ℝ} (hw : IsVortexProfile w) (a b p q : ℝ) (m : ℕ)
    (ha : a-1 ≤ p) (hb : b-1 ≤ p) (ha' : a-1 ≤ q) (hb' : b-1 ≤ q) :
    ∃ (M k : ℕ), ∀ {S : Input → Prop} {G A : Rate} {Ξ f : Fields ℂ},
      (∀ d, S d → IsStageScale (G d) d.ε d.R d.K) →
      (∀ d, S d → IsSmallOperator M (G d) d.ε d.K d.R d.T) →
      (∀ d, S d → IsSmallBackground w M (G d) d.ε d.K d.R d.κ (Ξ d)) →
      (∀ d, S d → d.T.σ = 0 ∨ b ≤ p ∧ a ≤ q) →
      (∀ d, S d → 0 ≤ A d) →
      (∀ d, S d → IsFieldSymbol w M (d.ε*G d) 0 (-1) (uSet d.K) d.R (cutCorrection f d)) →
      FieldBound w S M A a b radius (cutCorrection f) →
      FieldBound w S m (fun d ↦ d.ε*G d^k*A d) p q radius (increment w Ξ f) := by
  obtain ⟨M,k,C,H⟩ := profile_update hw a b p q m
  refine ⟨M,k,?_⟩
  intro S G A Ξ f hs hT hbkg ht hA hsmall hbig
  obtain ⟨B,hB,HB⟩ := hbig
  refine ⟨max C 0*B,by positivity,fun d hd ↦ ?_⟩
  have H₀ := H (hs d hd) (hT d hd) (hbkg d hd) (mul_nonneg hB (hA d hd))
    (hsmall d hd) (HB d hd) ha hb ha' hb' (ht d hd)
  have hε : 0 ≤ G d := zero_le_one.trans (hs d hd).scales.1
  have hB' : C*G d^k*d.ε*(B*A d) ≤ max C 0*B*(d.ε*G d^k*A d) := by
    calc
      _ = C*(B*(d.ε*G d^k*A d)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (mul_nonneg hB (mul_nonneg (mul_nonneg d.eps_pos.le (pow_nonneg hε _)) (hA d hd)))).trans_eq (by ring)
  exact field_mono_pointwise H₀ le_rfl hB'

end GPFilament.EllipticBatch
