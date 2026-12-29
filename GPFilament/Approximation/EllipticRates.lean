/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.UpdateVortex
public import GPFilament.Approximation.EllipticInverse

/-! # Trading powers of the normal radius against the stage scale -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.EllipticBatch

open ProfileUpdate SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Fields" => ProfileUpdate.Field

def shell : Region := fun d ↦ {y | d.R/4 < ‖y‖ ∧ ‖y‖ < d.R}

def inside : Region := fun d ↦ ball 0 (d.R/3)

theorem shell_open (d : Input) : IsOpen (shell d) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem shell_outer (d : Input) : shell d ⊆ outer d := by
  intro y hy
  exact ⟨by linarith [hy.1,radius_ge_twenty d],hy.2⟩

theorem shell_annulus (d : Input) : shell d ⊆ annulus radius d :=
  fun _ hy ↦ ⟨by linarith [hy.1,radius_ge_twenty d],hy.2⟩

theorem inside_shell_cover (d : Input) :
    (inside d ∩ annulus radius d) ∪ shell d = annulus radius d := by
  ext y
  constructor
  · rintro (hy|hy)
    · exact hy.2
    · exact shell_annulus d hy
  · intro hy
    by_cases H : y ∈ inside d
    · exact Or.inl ⟨H,hy⟩
    · have hR : d.R/3 ≤ ‖y‖ := le_of_not_gt (fun h ↦ H (mem_ball_zero_iff.mpr h))
      exact Or.inr ⟨by linarith [radius_pos d],hy.2⟩

theorem FieldBound.trade {w : ℝ → ℝ} {S : Input → Prop} {m k : ℕ} {A : Rate} {a b : ℝ} {f : Fields ℂ}
    (h : FieldBound w S m (fun d ↦ d.ε^k*A d) a b radius f) (hA : ∀ d, S d → 0 ≤ A d) :
    FieldBound w S m (fun d ↦ d.G^k*A d) (a-k) (b-k) radius f := by
  obtain ⟨hc,h₁,h₂⟩ := h.components
  have ha (d : Input) (hd : S d) : 0 ≤ d.G^k*A d := mul_nonneg (pow_nonneg d.G_pos.le _) (hA d hd)
  have hc' := hc.mono le_rfl le_rfl (fun d hd ↦ mul_nonneg (pow_nonneg d.eps_pos.le _) (hA d hd))
    (fun d hd ↦ mul_le_mul_of_nonneg_right (pow_le_pow_left₀ d.eps_pos.le
      (d.eps_le_one.trans d.scale.scales.1) k) (hA d hd))
  have sub (d : Input) : annulus radius d ⊆ full d := fun _ hy ↦ mem_ball_zero_iff.mpr hy.2
  exact FieldBound.assemble hc' (h₁.trade sub) (h₂.trade sub) ha

theorem shell_trade {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Input → Prop} {m : ℕ} {A : Rate} {p : ℝ} {f : Fields E}
    (h : Estimate S m shell A p f) (hA : ∀ d, S d → 0 ≤ A d) :
    Estimate S m shell (fun d ↦ d.ε*d.G*A d) (p+1) f := by
  obtain ⟨C,hC,H⟩ := h
  refine ⟨4*C,by positivity,fun d hd ↦ ⟨(H d hd).smooth,?_⟩⟩
  intro v hv y hy n hn
  refine (symbol_bound (H d hd) hv hy hn).trans ?_
  have hscale : 1 ≤ 4*(d.ε*d.G)*scale y := by
    have H := mul_le_mul_of_nonneg_left (show d.R ≤ 4*scale y by unfold scale; linarith [hy.1])
      (mul_nonneg d.eps_pos.le d.G_pos.le)
    exact (by simpa only [mul_comm d.ε d.G] using d.scale.scales.2.2.2.2.2.1 : 1 ≤ d.ε*d.G*d.R)
      |>.trans (H.trans_eq (by ring))
  change C*A d*scale y^p ≤ 4*C*(d.ε*d.G*A d)*scale y^(p+1)
  rw [Real.rpow_add (scale_pos y),Real.rpow_one]
  calc
    _ ≤ (4*(d.ε*d.G)*scale y)*(C*A d*scale y^p) :=
      le_mul_of_one_le_left (mul_nonneg (mul_nonneg hC (hA d hd)) (Real.rpow_nonneg (scale_pos y).le _)) hscale
    _ = _ := by ring

theorem join_zero_inside {w : ℝ → ℝ} {S : Input → Prop} {m : ℕ} {A : Rate}
    {a b : ℝ} {f : Fields ℂ}
    (h₁ : Estimate S m shell A a (fun d v y ↦ (psiFamily w (f d) v y).re))
    (h₂ : Estimate S m shell A b (fun d v y ↦ (psiFamily w (f d) v y).im))
    (hz : ∀ d, S d → ∀ v ∈ uSet d.K, ∀ y ∈ inside d, f d v y = 0) (hA : ∀ d, S d → 0 ≤ A d) :
    FieldBound w S m A a b radius f := by
  obtain ⟨C₁,hC₁,H₁⟩ := h₁
  obtain ⟨C₂,hC₂,H₂⟩ := h₂
  let C := max C₁ C₂
  have hC : 0 ≤ C := hC₁.trans (le_max_left _ _)
  refine ⟨C,hC,fun d hd ↦ ⟨?_,?_,?_⟩⟩
  · exact symbol_congr (zero_symbol (mul_nonneg hC (hA d hd)))
      (fun z hz' ↦ (hz d hd z.1 hz'.1 z.2
        (mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hz'.2,radius_ge_twenty d]))).symm)
  · change IsSymbol m (C*A d) a (uSet d.K) (annulus radius d) _
    rw [← inside_shell_cover d]
    refine union_normal (symbol_congr (zero_symbol (mul_nonneg hC (hA d hd))) ?_)
      ((H₁ d hd).mono le_rfl (mul_le_mul_of_nonneg_right (le_max_left _ _) (hA d hd)))
      (isOpen_ball.inter (annulus_open radius d)) (shell_open d)
    intro z h
    change 0 = (f d z.1 z.2/(Complex.I*GLSolvability.vortex w z.2)).re
    rw [hz d hd z.1 h.1 z.2 h.2.1,zero_div,Complex.zero_re]
  · change IsSymbol m (C*A d) b (uSet d.K) (annulus radius d) _
    rw [← inside_shell_cover d]
    refine union_normal (symbol_congr (zero_symbol (mul_nonneg hC (hA d hd))) ?_)
      ((H₂ d hd).mono le_rfl (mul_le_mul_of_nonneg_right (le_max_right _ _) (hA d hd)))
      (isOpen_ball.inter (annulus_open radius d)) (shell_open d)
    intro z h
    change 0 = (f d z.1 z.2/(Complex.I*GLSolvability.vortex w z.2)).im
    rw [hz d hd z.1 h.1 z.2 h.2.1,zero_div,Complex.zero_im]

end GPFilament.EllipticBatch
