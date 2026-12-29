/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.UpdateDifferential
import GPFilament.Phase.Quantitative

/-! # Uniform symbol estimates for a stage -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open SymbolCalculus PhaseKernel

structure Input where
  P : Type
  [normedP : NormedAddCommGroup P]
  [spaceP : NormedSpace ℝ P]
  K : Set P
  (G ε R B : ℝ)
  T : TubeCoefficients P
  (κ Ξ φ : Family P)
  scale : IsStageScale G ε R K
  nonneg_B : 0 ≤ B

attribute [instance] Input.normedP Input.spaceP

abbrev Region := Input → Set ℝ²
abbrev Rate := Input → ℝ
abbrev Field (E : Type) := ∀ d : Input, ℝ × d.P → ℝ² → E

def core : Region := fun _ ↦ ball 0 5
def outer : Region := fun d ↦ {y | 3 < ‖y‖ ∧ ‖y‖ < d.R}
def full : Region := fun d ↦ ball 0 d.R

def Good (w : ℝ → ℝ) (N : ℕ) (a b : ℝ) (d : Input) : Prop :=
  IsSmallOperator N d.G d.ε d.K d.R d.T ∧
  IsSmallBackground w N d.G d.ε d.K d.R d.κ d.Ξ ∧
  IsFieldSymbol w N (d.ε*d.G) 0 (-1) (uSet d.K) d.R d.φ ∧
  IsFieldSymbol w N d.B a b (uSet d.K) d.R d.φ

theorem Input.unique (d : Input) : UniqueDiffOn ℝ (uSet d.K) :=
  uniqueDiffOn_univ.prod d.scale.unique

theorem Input.G_pos (d : Input) : 0 < d.G := zero_lt_one.trans_le d.scale.scales.1
theorem Input.eps_pos (d : Input) : 0 < d.ε := d.scale.scales.2.1
theorem Input.eps_le_one (d : Input) : d.ε ≤ 1 :=
  (le_mul_of_one_le_right d.eps_pos.le d.scale.scales.1).trans d.scale.scales.2.2.1

theorem core_open (d : Input) : IsOpen (core d) := isOpen_ball
theorem outer_open (d : Input) : IsOpen (outer d) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
theorem full_open (d : Input) : IsOpen (full d) := isOpen_ball

theorem core_full (d : Input) : core d ⊆ full d :=
  ball_subset_ball ((by norm_num : (5:ℝ) ≤ 20).trans d.scale.scales.2.2.2.1)

theorem outer_full (d : Input) : outer d ⊆ full d :=
  fun _ hy ↦ mem_ball_zero_iff.mpr hy.2

def Estimate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : Input → Prop)
    (m : ℕ) (V : Region) (A : Rate) (p : ℝ) (f : Field E) : Prop :=
  ∃ C ≥ 0, ∀ d, S d → IsSymbol m (C*A d) p (uSet d.K) (V d) (f d)

theorem symbol_congr {Q E : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} {B p : ℝ} {K : Set Q} {V : Set ℝ²}
    {f g : Q → ℝ² → E} (h : IsSymbol m B p K V f)
    (he : EqOn (uncurry f) (uncurry g) (K ×ˢ V)) : IsSymbol m B p K V g := by
  refine ⟨h.smooth.congr (fun z hz ↦ (he hz).symm),fun v hv y hy n hn ↦ ?_⟩
  have H : EqOn (uncurry f ∘ rescale y) (uncurry g ∘ rescale y)
      (domain K V y) := fun z hz ↦ he (rescale_mapsTo K V y hz)
  change ‖iteratedFDerivWithin ℝ n (uncurry g ∘ rescale y) (domain K V y) (v,0)‖ ≤ _
  rw [← H.iteratedFDerivWithin n (center_mem hv hy)]
  exact symbol_bound h hv hy hn

namespace Estimate

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {S : Input → Prop} {m n : ℕ} {V U : Region} {A B : Rate} {p q : ℝ}

theorem of_symbol {f : Field E}
    (h : ∀ d, S d → IsSymbol m (A d) p (uSet d.K) (V d) (f d)) : Estimate S m V A p f :=
  ⟨1,zero_le_one,fun d hd ↦ by simpa only [one_mul] using h d hd⟩

theorem congr {f g : Field E} (h : Estimate S m V A p f)
    (he : ∀ d, S d → EqOn (uncurry (f d)) (uncurry (g d)) (uSet d.K ×ˢ V d)) :
    Estimate S m V A p g := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun d hd ↦ symbol_congr (h d hd) (he d hd)⟩

theorem mono {f : Field E} (h : Estimate S m V A p f) (hn : n ≤ m) (hp : p ≤ q)
    (hA : ∀ d, S d → 0 ≤ A d)
    (hAB : ∀ d, S d → A d ≤ B d) : Estimate S n V B q f := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun d hd ↦ ⟨(h d hd).smooth,fun v hv y hy i hi ↦ ?_⟩⟩
  refine (symbol_bound (h d hd) hv hy (hi.trans hn)).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hAB d hd) hC)
    (Real.rpow_le_rpow_of_exponent_le (one_le_scale y) hp)
    (Real.rpow_nonneg (scale_pos y).le _) (mul_nonneg hC ((hA d hd).trans (hAB d hd)))

theorem restrict {f : Field E} (h : Estimate S m V A p f)
    (hU : ∀ d, IsOpen (U d)) (hs : ∀ d, U d ⊆ V d) : Estimate S m U A p f := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun d hd ↦ restrict_normal (h d hd) (hU d) (hs d)⟩

theorem linear {f : Field E} (h : Estimate S m V A p f)
    (hV : ∀ d, IsOpen (V d)) (L : E →L[ℝ] F) :
    Estimate S m V A p (fun d v y ↦ L (f d v y)) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨‖L‖*C,by positivity,fun d hd ↦ ?_⟩
  simpa only [mul_assoc] using SymbolCalculus.linear L d.unique (hV d) (h d hd)

theorem add {f g : Field E} (hV : ∀ d, IsOpen (V d)) (h : Estimate S m V A p f)
    (h' : Estimate S m V A p g) : Estimate S m V A p (fun d v y ↦ f d v y + g d v y) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨C',hC',h'⟩ := h'
  refine ⟨C+C',by positivity,fun d hd ↦ ?_⟩
  simpa only [add_mul,Pi.add_apply] using IsSymbol.add d.unique (hV d) (h d hd) (h' d hd)

theorem const (a : E) : Estimate S m V (fun _ ↦ 1) 0 (fun _ _ _ ↦ a) := by
  refine ⟨‖a‖,norm_nonneg _,fun d hd ↦ ⟨contDiffOn_const,?_⟩⟩
  intro v hv y hy n hn
  cases n with
  | zero => simp [norm_iteratedFDerivWithin_zero]
  | succ n =>
    rw [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero _),Pi.zero_apply,norm_zero,Real.rpow_zero,mul_one,mul_one]
    exact norm_nonneg _

theorem bilinear {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : Field E} {g : Field F} (hV : ∀ d, IsOpen (V d))
    (L : E →L[ℝ] F →L[ℝ] H) (h : Estimate S m V A p f) (h' : Estimate S m V B q g) :
    Estimate S m V (fun d ↦ A d * B d) (p+q) (fun d v y ↦ L (f d v y) (g d v y)) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨C',hC',h'⟩ := h'
  refine ⟨‖L‖*(2:ℝ)^m*C*C',by positivity,fun d hd ↦ ?_⟩
  let f₀ := f d
  let g₀ := g d
  have hf := h d hd
  have hg := h' d hd
  refine ⟨L.isBoundedBilinearMap.contDiff.comp_contDiffOn (hf.smooth.prodMk hg.smooth),fun v hv y hy n hn ↦ ?_⟩
  have hu := domain_uniqueDiff d.unique (hV d) y
  have hx := center_mem hv hy
  have hA := bound_nonneg hf hv hy
  have hB := bound_nonneg hg hv hy
  have HH := bilinear_iterated_bound L hu hx
    ((smooth_rescale hf.smooth y).of_le (by simp : (n : ℕ∞ω) ≤ ∞))
    ((smooth_rescale hg.smooth y).of_le (by simp : (n : ℕ∞ω) ≤ ∞))
    hA hB (fun i hi ↦ symbol_bound hf hv hy (hi.trans hn))
    (fun i hi ↦ symbol_bound hg hv hy (hi.trans hn))
  apply HH.trans
  change _ ≤ (‖L‖*(2:ℝ)^m*C*C'*(A d*B d))*scale y^(p+q)
  rw [Real.rpow_add (scale_pos y)]
  have hpow : (2:ℝ)^n ≤ (2:ℝ)^m := pow_le_pow_right₀ (by norm_num) hn
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow (norm_nonneg L)) hA) hB).trans_eq (by ring)

theorem mul {f g : Field ℂ} (hV : ∀ d, IsOpen (V d)) (h : Estimate S m V A p f)
    (h' : Estimate S m V B q g) :
    Estimate S m V (fun d ↦ A d*B d) (p+q) (fun d ↦ f d*g d) :=
  bilinear hV (ContinuousLinearMap.mul ℝ ℂ) h h'

theorem mul_real {f g : Field ℝ} (hV : ∀ d, IsOpen (V d)) (h : Estimate S m V A p f)
    (h' : Estimate S m V B q g) :
    Estimate S m V (fun d ↦ A d*B d) (p+q) (fun d ↦ f d*g d) :=
  bilinear hV (ContinuousLinearMap.mul ℝ ℝ) h h'

theorem sum {J : Type} {s : Finset J} {f : J → Field E}
    (hV : ∀ d, IsOpen (V d)) (h : ∀ j ∈ s, Estimate S m V A p (f j))
    (_hA : ∀ d, S d → 0 ≤ A d) :
    Estimate S m V A p (fun d v y ↦ ∑ j ∈ s, f j d v y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h₀ : Estimate S m V A p (fun _ _ _ ↦ (0:E)) := by
      refine ⟨0,le_rfl,fun d hd ↦ ⟨contDiffOn_const,?_⟩⟩
      intro v hv y hy n hn
      cases n with
      | zero => simp
      | succ n =>
        rw [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero _),Pi.zero_apply,norm_zero,zero_mul,zero_mul]
    simpa only [Finset.sum_empty] using h₀
  | insert j s hj ih =>
    have hh := (h j (Finset.mem_insert_self _ _)).add hV
      (ih (fun l hl ↦ h l (Finset.mem_insert_of_mem hl)))
    simpa only [Finset.sum_insert hj] using hh

theorem trade {f : Field E} {e : ℕ}
    (h : Estimate S m V (fun d ↦ d.ε^e * A d) p f)
    (hV : ∀ d, V d ⊆ full d) :
    Estimate S m V (fun d ↦ d.G^e * A d) (p-e) f := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun d hd ↦ ⟨(h d hd).smooth,fun v hv y hy n hn ↦ ?_⟩⟩
  refine (symbol_bound (h d hd) hv hy hn).trans ?_
  have hρ : d.ε*scale y ≤ d.G :=
    (mul_le_mul_of_nonneg_left (add_le_add_right ((mem_ball_zero_iff.mp (hV d hy)).le) 1) d.eps_pos.le).trans
      d.scale.scales.2.2.2.2.1
  have hA : 0 ≤ C*A d := by
    have H := bound_nonneg (h d hd) hv hy
    rw [show C*(d.ε^e*A d)*scale y^p = (C*A d)*(d.ε^e*scale y^p) by ring] at H
    exact nonneg_of_mul_nonneg_left H (mul_pos (pow_pos d.eps_pos _) (Real.rpow_pos_of_pos (scale_pos y) _))
  change C*(d.ε^e*A d)*scale y^p ≤ C*(d.G^e*A d)*scale y^(p-(e:ℝ))
  have hs : scale y^p = scale y^e * scale y^(p-(e:ℝ)) := by
    rw [← Real.rpow_natCast,← Real.rpow_add (scale_pos y)]
    congr 1
    ring
  calc
    _ = (C*A d)*(d.ε*scale y)^e*scale y^(p-(e:ℝ)) := by rw [hs,mul_pow]; ring
    _ ≤ (C*A d)*(d.G^e)*scale y^(p-(e:ℝ)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity [d.eps_pos,scale_pos y]) hρ _) hA)
        (Real.rpow_nonneg (scale_pos y).le _)
    _ = _ := by ring

end Estimate
end GPFilament.ProfileUpdate
