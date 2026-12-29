/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FarSourceFamilyJets
public import GPFilament.Approximation.FarSourceTerms

/-! # Weighted and square-integrable bounds for products of parameter jets -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament.FarSourceFamily

open FarSource

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {V : Set P} {T : ℝ} {f g : P → Field}

/-- A jointly smooth family whose parameter jets satisfy a common slab bound. -/
def JetBound (V : Set P) (T : ℝ) (q : ℕ) (Q : Field → Prop) (f : P → Field) : Prop :=
  IsSmoothSlabFamily V T f ∧ OnJets V q f Q

theorem JetBound.restrict {q j : ℕ} {Q : Field → Prop} (hf : JetBound V T q Q f) (hj : j ≤ q) :
    JetBound V T j Q f :=
  ⟨hf.1,fun k hk ↦ hf.2 k (hk.trans hj)⟩

theorem JetBound.mono {q : ℕ} {Q Q' : Field → Prop} (hf : JetBound V T q Q f)
    (h : ∀ F, Q F → Q' F) : JetBound V T q Q' f :=
  ⟨hf.1,fun j hj p hp v hv ↦ h _ (hf.2 j hj p hp v hv)⟩

theorem JetBound.congr {q : ℕ} {Q : Field → Prop} (hf : JetBound V T q Q f)
    (hQ : ∀ {F H : Field}, Q F → (∀ x t, t ∈ Icc 0 T → H x t = F x t) → Q H)
    (he : ∀ p ∈ V, ∀ x t, t ∈ Icc 0 T → g p x t = f p x t) : JetBound V T q Q g :=
  ⟨hf.1.congr (fun z hz ↦ he z.1 hz.1 z.2.1 z.2.2 hz.2.2),
    fun j hj p hp v hv ↦ hQ (hf.2 j hj p hp v hv)
      (fun x _t ht ↦ jet_congr hp j v he x ht)⟩

theorem JetBound.add {q : ℕ} {Q Q' Q'' : Field → Prop}
    (hV : IsOpen V) (hf : JetBound V T q Q f) (hg : JetBound V T q Q' g)
    (hadd : ∀ {F H}, Q F → Q' H → Q'' (F+H))
    (hQ : ∀ {F H : Field}, Q'' F → (∀ x t, t ∈ Icc 0 T → H x t = F x t) → Q'' H) :
    JetBound V T q Q'' (f+g) :=
  ⟨hf.1.add hg.1,fun j hj p hp v hv ↦ hQ (hadd (hf.2 j hj p hp v hv) (hg.2 j hj p hp v hv))
    (fun x _ ht ↦ jet_add hV hf.1 hg.1 hp j v x ht)⟩

theorem JetBound.pdir {q : ℕ} {Q : Field → Prop} (hV : IsOpen V) (hT : 0 < T)
    (hf : JetBound V T (q+1) Q f) {h : P} (hh : ‖h‖ ≤ 1)
    (hQ : ∀ {F H : Field}, Q F → (∀ x t, t ∈ Icc 0 T → H x t = F x t) → Q H) :
    JetBound V T q Q (pdir V f h) := by
  refine ⟨pdir_smooth hV hT hf.1 h,?_⟩
  intro j hj p hp u hu
  have hv : ∀ i, ‖Fin.snoc (α := fun _ ↦ P) u h i‖ ≤ 1 := by
    intro i
    refine Fin.lastCases (motive := fun k ↦ ‖Fin.snoc (α := fun _ ↦ P) u h k‖ ≤ 1) ?_ ?_ i
    · simpa only [Fin.snoc_last] using hh
    · intro k
      simpa only [Fin.snoc_castSucc] using hu k
  apply hQ (hf.2 (j+1) (by omega) p hp (Fin.snoc (α := fun _ ↦ P) u h) hv)
  intro x t ht
  symm
  simpa only [Fin.init_snoc,Fin.snoc_last] using jet_pdir hV hf.1 hp j (Fin.snoc (α := fun _ ↦ P) u h) x ht

/-- The last parameter direction splits the product into two terms. Each term
uses the same factor bounds at one lower order. -/
theorem jet_product {L M : Field → Prop} {N : ℝ → Field → Prop}
    (hV : IsOpen V) (hT : 0 < T) {b growth : ℝ} (hgrowth : 1 ≤ growth)
    (hL : ∀ {F H}, L F → (∀ x t, t ∈ Icc 0 T → H x t = F x t) → L H)
    (hM : ∀ {F H}, M F → (∀ x t, t ∈ Icc 0 T → H x t = F x t) → M H)
    (hN : ∀ {c F H}, N c F → (∀ x t, t ∈ Icc 0 T → H x t = F x t) → N c H)
    (hadd : ∀ {c F H}, N c F → N c H → N (growth*c) (F+H))
    (hmono : ∀ {c d F}, c ≤ d → N c F → N d F)
    (hmul : ∀ {F H}, L F → M H → N b (F*H))
    (hb : 0 ≤ b) (q : ℕ) :
    JetBound V T q L f → JetBound V T q M g → JetBound V T q (N (growth^q*b)) (f*g) := by
  induction q generalizing f g with
  | zero =>
    intro hf hg
    refine ⟨hf.1.mul hg.1,?_⟩
    intro j hj p hp u hu
    have hj' : j = 0 := by omega
    subst j
    rw [pow_zero,one_mul]
    apply hN (hmul (hf.2 0 le_rfl p hp u hu) (hg.2 0 le_rfl p hp u hu))
    intro x t ht
    simp only [paramJet,iteratedFDerivWithin_zero_apply,Pi.mul_apply]
  | succ q ih =>
    intro hf hg
    have hf' := hf.restrict (Nat.le_succ q)
    have hg' := hg.restrict (Nat.le_succ q)
    refine ⟨hf.1.mul hg.1,?_⟩
    intro j hj p hp u hu
    by_cases hj' : j ≤ q
    · exact hmono (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hgrowth (Nat.le_succ q)) hb)
        ((ih hf' hg').2 j hj' p hp u hu)
    · have he : j = q+1 := by omega
      subst j
      let h := u (Fin.last q)
      have hd₁ := hf.pdir hV hT (hu (Fin.last q)) hL
      have hd₂ := hg.pdir hV hT (hu (Fin.last q)) hM
      have hd := JetBound.add hV (ih hd₁ hg') (ih hf' hd₂) hadd hN
      have he := hd.congr hN (fun a ha x t ht ↦ pdir_mul hV hf.1 hg.1 ha h x ht)
      have hv : ∀ i, ‖Fin.init u i‖ ≤ 1 := fun i ↦ hu i.castSucc
      have hh := he.2 q le_rfl p hp (Fin.init u) hv
      have hsize : growth ^ (q+1) * b = growth * (growth^q*b) := by rw [pow_succ]; ring
      rw [hsize]
      apply hN hh
      intro x t ht
      exact jet_pdir (f := f*g) hV (hf.1.mul hg.1) hp q u x ht

theorem weighted_product (hV : IsOpen V) (hT : 0 < T) {m q : ℕ} {A B : ℝ}
    {w z : ℝ³ → ℝ} (hw : ∀ x, 0 ≤ w x) (hz : ∀ x, 0 ≤ z x) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : JetBound V T q (Weighted T m A w) f) (hg : JetBound V T q (Weighted T m B z) g) :
    JetBound V T q (Weighted T m ((2:ℝ)^q*((2:ℝ)^m*A*B)) (w*z)) (f*g) := by
  have hW (x : ℝ³) : 0 ≤ (w*z) x := mul_nonneg (hw x) (hz x)
  refine jet_product (N := fun c ↦ Weighted T m c (w*z)) (growth := 2) hV hT (by norm_num) (fun h e ↦ h.congr e) (fun h e ↦ h.congr e) (fun h e ↦ h.congr e)
    (fun h₁ h₂ ↦ ?_) (fun h h₁ ↦ h₁.mono le_rfl h hW)
    (fun h₁ h₂ ↦ weighted_mul hT h₁ h₂ hw hz) (by positivity) q hf hg
  simpa only [two_mul] using weighted_add hT h₁ h₂

theorem square_product (hV : IsOpen V) (hT : 0 < T) {m q : ℕ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : JetBound V T q (Bounded T m A) f) (hg : JetBound V T q (Square T m B) g) :
    JetBound V T q (Square T m ((4:ℝ)^q*((2:ℝ)^m*A*B))) (f*g) := by
  refine jet_product (N := Square T m) (growth := 4) hV hT (by norm_num) (fun h e ↦ h.congr e) (fun h e ↦ h.congr e) (fun h e ↦ h.congr e)
    (fun h₁ h₂ ↦ ?_) (fun h h₁ ↦ h₁.mono le_rfl h)
    (fun h₁ h₂ ↦ square_mul hT h₁ h₂) (by positivity) q hf hg
  convert square_add hT h₁ h₂ using 1; ring

end GPFilament.FarSourceFamily

end
