/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.UpdateVortex
public import GPFilament.Approximation.EllipticUpdate

/-! # Polynomial factors in the common stage parameter -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.EllipticBatch

open ProfileUpdate SymbolCalculus

local notation "Fields" => ProfileUpdate.Field

def epsPower (n : ℕ) (A : Rate) : Rate := fun d ↦ d.ε^n*A d

def gPower (k : ℕ) (A : Rate) : Rate := fun d ↦ d.G^k*A d

def PolyField (w : ℝ → ℝ) (S : Input → Prop) (m : ℕ) (A : Rate)
    (a b : ℝ) (r : Rate) (f : Fields ℂ) : Prop :=
  ∃ k : ℕ, FieldBound w S m (gPower k A) a b r f

def Size (C : ℝ) (k : ℕ) : Rate := fun d ↦ C*d.G^k

def Gate (C : ℝ) (k : ℕ) (d : Input) : Prop := d.ε*Size C k d ≤ 1

theorem size_mono {C D : ℝ} {k l : ℕ} (hC : 0 ≤ C) (hCD : C ≤ D) (hkl : k ≤ l) (d : Input) :
    Size C k d ≤ Size D l d :=
  mul_le_mul hCD (pow_le_pow_right₀ d.scale.scales.1 hkl) (pow_nonneg d.G_pos.le _) (hC.trans hCD)

theorem gate_mono {C D : ℝ} {k l : ℕ} (hC : 0 ≤ C) (hCD : C ≤ D) (hkl : k ≤ l) (d : Input) :
    Gate D l d → Gate C k d :=
  fun h ↦ (mul_le_mul_of_nonneg_left (size_mono hC hCD hkl d) d.eps_pos.le).trans h

theorem size_large {C : ℝ} {k : ℕ} (hC : 1 ≤ C) (hk : 1 ≤ k) (d : Input) :
    d.G ≤ Size C k d := (by simpa only [Size,one_mul,pow_one] using size_mono zero_le_one hC hk d)

theorem epsPower_nonneg (d : Input) (n : ℕ) {A : Rate} (hA : 0 ≤ A d) :
    0 ≤ epsPower n A d := mul_nonneg (pow_nonneg d.eps_pos.le _) hA

theorem gPower_nonneg (d : Input) (k : ℕ) {A : Rate} (hA : 0 ≤ A d) :
    0 ≤ gPower k A d := mul_nonneg (pow_nonneg d.G_pos.le _) hA

theorem absorb_log (d : Input) (L : ℕ) :
    (1+Real.log d.R)^L ≤ (2:ℝ)^L*d.G^L := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by linarith [Real.log_nonneg ((by norm_num : (1:ℝ) ≤ 20).trans (radius_ge_twenty d))])
    (by linarith [d.scale.scales.1,d.scale.scales.2.2.2.2.2.2]) L

namespace FieldBound

variable {w : ℝ → ℝ} {S S' : Input → Prop} {m : ℕ} {a b : ℝ} {A r : Rate} {f : Fields ℂ}

theorem narrow (h : FieldBound w S m A a b r f) (hSS : ∀ d, S' d → S d) :
    FieldBound w S' m A a b r f := by
  obtain ⟨C,hC,H⟩ := h
  exact ⟨C,hC,fun d hd ↦ H d (hSS d hd)⟩

theorem poly (h : FieldBound w S m A a b r f) : PolyField w S m A a b r f :=
  ⟨0,h.reindex (fun d _ ↦ by simp [gPower]) rfl rfl⟩

theorem log_to_poly {L : ℕ} (h : FieldBound w S m (fun d ↦ (1+Real.log d.R)^L*A d) a b r f)
    (hA : ∀ d, S d → 0 ≤ A d) : PolyField w S m A a b r f := by
  refine ⟨L,h.scale (c := (2:ℝ)^L) (by positivity) (fun d hd ↦ ?_)⟩
  exact (mul_le_mul_of_nonneg_right (absorb_log d L) (hA d hd)).trans_eq (by dsimp [gPower]; ring)

end FieldBound

namespace PolyField

variable {w : ℝ → ℝ} {S S' : Input → Prop} {m n : ℕ} {a b a' b' : ℝ} {A B r : Rate}
variable {f g : Fields ℂ}

theorem narrow (h : PolyField w S m A a b r f) (hSS : ∀ d, S' d → S d) :
    PolyField w S' m A a b r f := by
  obtain ⟨k,h⟩ := h
  exact ⟨k,h.narrow hSS⟩

theorem mono (h : PolyField w S m A a b r f) (hn : n ≤ m) (ha : a ≤ a') (hb : b ≤ b')
    (hA : ∀ d, S d → 0 ≤ A d) (hAB : ∀ d, S d → A d ≤ B d) :
    PolyField w S n B a' b' r f := by
  obtain ⟨k,h⟩ := h
  exact ⟨k,h.mono hn ha hb (fun d hd ↦ gPower_nonneg d k (hA d hd))
    (fun d hd ↦ mul_le_mul_of_nonneg_left (hAB d hd) (pow_nonneg d.G_pos.le _))⟩

theorem reindex (h : PolyField w S m A a b r f) (he : ∀ d, S d → A d = B d)
    (ha : a = a') (hb : b = b') : PolyField w S m B a' b' r f := by
  obtain ⟨k,h⟩ := h
  exact ⟨k,h.reindex (fun d hd ↦ congrArg (fun x ↦ d.G^k*x) (he d hd)) ha hb⟩

theorem add (h : PolyField w S m A a b r f) (h' : PolyField w S m A a b r g)
    (hA : ∀ d, S d → 0 ≤ A d) : PolyField w S m A a b r (f+g) := by
  obtain ⟨k,h⟩ := h
  obtain ⟨l,h'⟩ := h'
  let j := max k l
  have H (i : ℕ) (hi : i ≤ j) (d : Input) (hd : S d) : gPower i A d ≤ gPower j A d :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ d.scale.scales.1 hi) (hA d hd)
  exact ⟨j,(h.mono le_rfl le_rfl le_rfl (fun d hd ↦ gPower_nonneg d k (hA d hd)) (H k (le_max_left _ _))).add
    (h'.mono le_rfl le_rfl le_rfl (fun d hd ↦ gPower_nonneg d l (hA d hd)) (H l (le_max_right _ _)))
    (fun d hd ↦ gPower_nonneg d j (hA d hd))⟩

theorem neg (h : PolyField w S m A a b r f) (hA : ∀ d, S d → 0 ≤ A d) :
    PolyField w S m A a b r (-f) := by
  obtain ⟨k,h⟩ := h
  exact ⟨k,h.neg (fun d hd ↦ gPower_nonneg d k (hA d hd))⟩

theorem cut (h : PolyField w S m A a b radius f) (hA : ∀ d, S d → 0 ≤ A d) :
    PolyField w S m A a b radius (cutCorrection f) := by
  obtain ⟨k,h⟩ := h
  exact ⟨k,cut_half_bound h (fun d hd ↦ gPower_nonneg d k (hA d hd))⟩

theorem trade {j : ℕ} (h : PolyField w S m (epsPower j A) a b radius f)
    (hA : ∀ d, S d → 0 ≤ A d) :
    PolyField w S m A (a-j) (b-j) radius f := by
  obtain ⟨k,h⟩ := h
  have H := FieldBound.trade (k := j)
    (h.reindex (B := fun d ↦ d.ε^j*gPower k A d) (fun d hd ↦ by dsimp [gPower,epsPower]; ring) rfl rfl)
    (fun d hd ↦ gPower_nonneg d k (hA d hd))
  exact ⟨j+k,H.reindex (fun d hd ↦ by dsimp [gPower]; rw [pow_add]; ring) rfl rfl⟩

theorem trade_partial {j n : ℕ} (hj : j ≤ n) (h : PolyField w S m (epsPower n A) a b radius f)
    (hA : ∀ d, S d → 0 ≤ A d) :
    PolyField w S m (epsPower (n-j) A) (a-j) (b-j) radius f := by
  have H := h.reindex (B := epsPower j (epsPower (n-j) A)) (fun d hd ↦ by
    dsimp [epsPower]
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hj]) rfl rfl
  exact H.trade (fun d hd ↦ epsPower_nonneg d _ (hA d hd))

end PolyField

end GPFilament.EllipticBatch
