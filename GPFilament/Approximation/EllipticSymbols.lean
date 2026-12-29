/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.UpdateVortex
public import GPFilament.Approximation.Update
public import GPFilament.Approximation.FamilyInverse
import GPFilament.Inner.MatchingOrders

/-! # Symbol operations for the matching cutoffs -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament.EllipticBatch

open ProfileUpdate SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

def annulus (r : Rate) : Region := fun d ↦ {y | 1 < ‖y‖ ∧ ‖y‖ < r d}

def radius : Rate := Input.R

def extended : Rate := fun d ↦ 2*d.R

def FieldBound (w : ℝ → ℝ) (S : Input → Prop) (m : ℕ) (A : Rate)
    (a b : ℝ) (r : Rate) (f : ProfileUpdate.Field ℂ) : Prop :=
  ∃ C ≥ 0, ∀ d, S d → IsFieldSymbol w m (C*A d) a b (uSet d.K) (r d) (f d)

theorem annulus_open (r : Rate) (d : Input) : IsOpen (annulus r d) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

namespace FieldBound

variable {w : ℝ → ℝ} {S : Input → Prop} {m n : ℕ} {A B r : Rate}
variable {a b a' b' : ℝ} {f g : ProfileUpdate.Field ℂ}

theorem components (h : FieldBound w S m A a b r f) :
    Estimate S m core A 0 f ∧
    Estimate S m (annulus r) A a (fun d v y ↦ (psiFamily w (f d) v y).re) ∧
    Estimate S m (annulus r) A b (fun d v y ↦ (psiFamily w (f d) v y).im) := by
  obtain ⟨C,hC,H⟩ := h
  exact ⟨⟨C,hC,fun d hd ↦ (H d hd).core⟩,⟨C,hC,fun d hd ↦ (H d hd).phase⟩,
    ⟨C,hC,fun d hd ↦ (H d hd).amplitude⟩⟩

theorem assemble (h : Estimate S m core A 0 f)
    (h₁ : Estimate S m (annulus r) A a (fun d v y ↦ (psiFamily w (f d) v y).re))
    (h₂ : Estimate S m (annulus r) A b (fun d v y ↦ (psiFamily w (f d) v y).im))
    (hA : ∀ d, S d → 0 ≤ A d) : FieldBound w S m A a b r f := by
  obtain ⟨C,hC,H⟩ := h
  obtain ⟨C₁,hC₁,H₁⟩ := h₁
  obtain ⟨C₂,hC₂,H₂⟩ := h₂
  refine ⟨max C (max C₁ C₂),hC.trans (le_max_left _ _),fun d hd ↦ ⟨?_,?_,?_⟩⟩
  · exact (H d hd).mono le_rfl (mul_le_mul_of_nonneg_right (le_max_left _ _) (hA d hd))
  · exact (H₁ d hd).mono le_rfl
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (hA d hd))
  · exact (H₂ d hd).mono le_rfl
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (hA d hd))

theorem of_symbol (h : ∀ d, S d → IsFieldSymbol w m (A d) a b (uSet d.K) (r d) (f d)) :
    FieldBound w S m A a b r f :=
  ⟨1,zero_le_one,fun d hd ↦ by simpa only [one_mul] using h d hd⟩

theorem mono (h : FieldBound w S m A a b r f) (hn : n ≤ m) (ha : a ≤ a') (hb : b ≤ b')
    (hA : ∀ d, S d → 0 ≤ A d) (hAB : ∀ d, S d → A d ≤ B d) :
    FieldBound w S n B a' b' r f := by
  obtain ⟨h,h₁,h₂⟩ := h.components
  exact assemble (h.mono hn le_rfl hA hAB) (h₁.mono hn ha hA hAB) (h₂.mono hn hb hA hAB)
    (fun d hd ↦ (hA d hd).trans (hAB d hd))

theorem scale (h : FieldBound w S m A a b r f) {c : ℝ} (hc : 0 ≤ c)
    (hAB : ∀ d, S d → A d ≤ c*B d) : FieldBound w S m B a b r f := by
  obtain ⟨C,hC,H⟩ := h
  have H' (d : Input) (hd : S d) : C*A d ≤ (C*c)*B d := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hAB d hd) hC
  exact ⟨C*c,mul_nonneg hC hc,fun d hd ↦
    ⟨(H d hd).core.mono le_rfl (H' d hd),(H d hd).phase.mono le_rfl (H' d hd),
      (H d hd).amplitude.mono le_rfl (H' d hd)⟩⟩

theorem reindex (h : FieldBound w S m A a b r f) (he : ∀ d, S d → A d = B d)
    (ha : a = a') (hb : b = b') : FieldBound w S m B a' b' r f := by
  subst a' b'
  obtain ⟨C,hC,H⟩ := h
  exact ⟨C,hC,fun d hd ↦ he d hd ▸ H d hd⟩

theorem congr (h : FieldBound w S m A a b r f)
    (he : ∀ d, S d → EqOn (uncurry (f d)) (uncurry (g d)) (uSet d.K ×ˢ core d))
    (he' : ∀ d, S d → EqOn (uncurry (f d)) (uncurry (g d)) (uSet d.K ×ˢ annulus r d)) :
    FieldBound w S m A a b r g := by
  obtain ⟨C,hC,H⟩ := h
  refine ⟨C,hC,fun d hd ↦ ⟨symbol_congr (H d hd).core (he d hd),?_,?_⟩⟩
  · exact symbol_congr (H d hd).phase (fun z hz ↦ congrArg (fun c : ℂ ↦
      (c/(Complex.I*GLSolvability.vortex w z.2)).re) (he' d hd hz))
  · exact symbol_congr (H d hd).amplitude (fun z hz ↦ congrArg (fun c : ℂ ↦
      (c/(Complex.I*GLSolvability.vortex w z.2)).im) (he' d hd hz))

theorem add (h : FieldBound w S m A a b r f) (h' : FieldBound w S m A a b r g)
    (hA : ∀ d, S d → 0 ≤ A d) :
    FieldBound w S m A a b r (fun d ↦ f d+g d) := by
  obtain ⟨H,H₁,H₂⟩ := h.components
  obtain ⟨G,G₁,G₂⟩ := h'.components
  exact assemble ((H.add core_open G).congr (fun _ _ _ _ ↦ rfl))
    ((H₁.add (annulus_open r) G₁).congr (fun d hd z hz ↦ by simp [uncurry,psiFamily,GLSolvability.psi,add_div]))
    ((H₂.add (annulus_open r) G₂).congr (fun d hd z hz ↦ by simp [uncurry,psiFamily,GLSolvability.psi,add_div])) hA

theorem neg (h : FieldBound w S m A a b r f) (hA : ∀ d, S d → 0 ≤ A d) :
    FieldBound w S m A a b r (fun d ↦ -f d) := by
  obtain ⟨H,H₁,H₂⟩ := h.components
  exact assemble ((H.scalar core_open (-1)).congr (fun _ _ _ _ ↦ by simp [uncurry]))
    ((H₁.linear (annulus_open r) (-ContinuousLinearMap.id ℝ ℝ)).congr
      (fun _ _ _ _ ↦ by simp [uncurry,psiFamily,GLSolvability.psi,neg_div]))
    ((H₂.linear (annulus_open r) (-ContinuousLinearMap.id ℝ ℝ)).congr
      (fun _ _ _ _ ↦ by simp [uncurry,psiFamily,GLSolvability.psi,neg_div])) hA

theorem realMul {c : ProfileUpdate.Field ℝ} {D : Rate}
    (hc : Estimate S m core D 0 c) (hc' : Estimate S m (annulus r) D 0 c)
    (h : FieldBound w S m A a b r f) (hDA : ∀ d, S d → 0 ≤ D d*A d) :
    FieldBound w S m (fun d ↦ D d*A d) a b r (fun d v y ↦ (c d v y : ℂ)*f d v y) := by
  obtain ⟨H,H₁,H₂⟩ := h.components
  have hp := Estimate.mul core_open (hc.linear core_open Complex.ofRealCLM) H
  refine assemble (hp.reindex (fun _ _ ↦ rfl) (zero_add _)) ?_ ?_ hDA
  · exact ((Estimate.mul_real (annulus_open r) hc' H₁).reindex (fun _ _ ↦ rfl) (zero_add _)).congr
      (fun _ _ _ _ ↦ by simp [uncurry,psiFamily,GLSolvability.psi,div_eq_mul_inv,mul_assoc,Complex.mul_re]; ring)
  · exact ((Estimate.mul_real (annulus_open r) hc' H₂).reindex (fun _ _ ↦ rfl) (zero_add _)).congr
      (fun _ _ _ _ ↦ by simp [uncurry,psiFamily,GLSolvability.psi,div_eq_mul_inv,mul_assoc,Complex.mul_im]; ring)

end FieldBound

theorem radius_pos (d : Input) : 0 < d.R :=
  (by norm_num : (0:ℝ) < 20).trans_le d.scale.scales.2.2.2.1

theorem radius_ge_twenty (d : Input) : 20 ≤ d.R := d.scale.scales.2.2.2.1

theorem cutoff_bound {S : Input → Prop} {m : ℕ} {V : Region}
    (hV : ∀ d, IsOpen (V d)) (hsub : ∀ d y, y ∈ V d → ‖y‖ ≤ 2*d.R)
    (t : ℝ) (ht : 0 < t) :
    Estimate S m V uniform 0 (fun d _ y ↦ matchingCutoff (t*d.R) y) := by
  obtain ⟨D,hD,H⟩ := Matching.cutoff_jets m
  let L : ℝ := max (3/t) 1
  have hL : 1 ≤ L := le_max_right _ _
  refine ⟨(2:ℝ)^m*(D*L^m),by positivity,fun d hd ↦ ?_⟩
  rw [mul_one]
  refine symbol_of_mixed_bounds d.unique (hV d)
    ((Matching.cutoff_smooth _).comp contDiff_snd).contDiffOn ?_
  intro j k hjk v hv y hy
  cases j with
  | zero =>
    rw [norm_iteratedFDerivWithin_zero]
    refine (H (mul_pos ht (radius_pos d)) k (by omega) y).trans ?_
    have hs : (t*d.R)⁻¹ ≤ L * (1+‖y‖)⁻¹ := by
      have hR := radius_pos d
      have hR1 : 1 ≤ d.R := (by norm_num : (1:ℝ) ≤ 20).trans (radius_ge_twenty d)
      rw [inv_eq_one_div,← div_eq_mul_inv,div_le_div_iff₀ (mul_pos ht hR) (by positivity)]
      have hh := mul_le_mul_of_nonneg_right (le_max_left (3/t) 1) (mul_nonneg ht.le hR.le)
      have hh' : 3/t*(t*d.R) = 3*d.R := by field_simp
      rw [hh'] at hh
      linarith [hsub d y hy]
    have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr (mul_nonneg ht.le (radius_pos d).le)) hs k) hD
    rw [mul_pow] at hb
    refine hb.trans ?_
    rw [zero_sub,Real.rpow_neg (by positivity),Real.rpow_natCast,← inv_pow]
    calc
      _ = D * L^k * (1+‖y‖)⁻¹^k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (show k ≤ m by omega)) hD) (by positivity)
  | succ j =>
    rw [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero _),Pi.zero_apply,norm_zero]
    positivity

theorem cut_half_bound {w : ℝ → ℝ} {S : Input → Prop} {m : ℕ} {A : Rate} {a b : ℝ} {f : ProfileUpdate.Field ℂ}
    (h : FieldBound w S m A a b radius f) (hA : ∀ d, S d → 0 ≤ A d) :
    FieldBound w S m A a b radius (fun d ↦ cutProfile d.R (f d)) := by
  have hc := cutoff_bound (S := S) (m := m) core_open
    (fun d y hy ↦ by linarith [mem_ball_zero_iff.mp hy,radius_ge_twenty d])
    (1/2) (by norm_num)
  have hc' := cutoff_bound (S := S) (m := m) (annulus_open radius)
    (fun d y hy ↦ by have H : ‖y‖ < d.R := hy.2; linarith [radius_pos d])
    (1/2) (by norm_num)
  have H := h.realMul hc hc' (fun d hd ↦ by simpa only [uniform,one_mul] using hA d hd)
  exact (H.reindex (fun _ _ ↦ one_mul _) rfl rfl).congr
    (fun d _ z _ ↦ by simp [uncurry,cutProfile,div_eq_mul_inv,mul_comm (d.R)])
    (fun d _ z _ ↦ by simp [uncurry,cutProfile,div_eq_mul_inv,mul_comm (d.R)])

end GPFilament.EllipticBatch
