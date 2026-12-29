/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageResidualFamilySquare

/-! # Products of parameter-differentiated complex residual terms -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament.StageResidualFamily

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Set.Icc (0 : ℝ) T)
local notation "ComplexField" => ℝ³ → ℝ → ℂ

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {V : Set P} {T : ℝ} {f g : P → ComplexField}

theorem jet_add (hV : IsOpen V) (hf : Smooth V T f) (hg : Smooth V T g)
    {p : P} (hp : p ∈ V) (j : ℕ) (u : Fin j → P) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    jet V (f + g) j u p x t = jet V f j u p x t + jet V g j u p x t := by
  have hh := iteratedFDerivWithin_add_apply (i := j)
    ((hf.parameter x ht p hp).of_le (by simp))
    ((hg.parameter x ht p hp).of_le (by simp)) hV.uniqueDiffOn hp
  exact congrArg (fun A : P [×j]→L[ℝ] ℂ ↦ A u) hh

def pdir (V : Set P) (f : P → ℝ³ → ℝ → ℂ) (h : P) (p : P) (x : ℝ³) (t : ℝ) : ℂ :=
  fderivWithin ℝ (fun a ↦ f a x t) V p h

theorem pdir_smooth (hV : IsOpen V) (hT : 0 < T) (hf : Smooth V T f) (h : P) :
    Smooth V T (pdir V f h) := by
  have hh := hf.jet hV.uniqueDiffOn hT 1 ![h]
  refine hh.congr fun z hz ↦ ?_
  unfold pdir jet
  rw [iteratedFDerivWithin_one_apply (hV.uniqueDiffOn z.1 hz.1)]
  rfl

theorem jet_pdir (hV : IsOpen V) (hf : Smooth V T f)
    {p : P} (hp : p ∈ V) (j : ℕ) (u : Fin (j+1) → P) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    jet V f (j+1) u p x t =
      jet V (pdir V f (u (Fin.last j))) j (Fin.init u) p x t := by
  let L : (P →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (u (Fin.last j))
  have hd : ContDiffWithinAt ℝ (j : ℕ∞ω)
      (fun a ↦ fderivWithin ℝ (fun b ↦ f b x t) V a) V p :=
    ((hf.parameter x ht).fderivWithin hV.uniqueDiffOn (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)
      p hp).of_le (by simp)
  have he := L.iteratedFDerivWithin_comp_left hd hV.uniqueDiffOn hp le_rfl
  change iteratedFDerivWithin ℝ j (fun a ↦ pdir V f (u (Fin.last j)) a x t) V p =
    _ at he
  unfold jet
  rw [he,iteratedFDerivWithin_succ_apply_right hV.uniqueDiffOn hp]
  rfl

theorem pdir_mul (hV : IsOpen V) (hf : Smooth V T f) (hg : Smooth V T g)
    {p : P} (hp : p ∈ V) (h : P) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    pdir V (f*g) h p x t = (pdir V f h*g + f*pdir V g h) p x t := by
  have ha := ((hf.parameter x ht p hp).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hb := ((hg.parameter x ht p hp).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hh := (ha.mul' hb).fderivWithin (hV.uniqueDiffOn p hp)
  change fderivWithin ℝ (fun z ↦ f z x t * g z x t) V p = _ at hh
  unfold pdir
  change (fderivWithin ℝ (fun z ↦ f z x t * g z x t) V p) h = _
  rw [hh]
  simp [mul_comm,add_comm]

/-- A jointly smooth family whose parameter jets satisfy a common slab bound. -/
def ComplexJetBound (V : Set P) (T : ℝ) (q : ℕ) (Q : ComplexField → Prop) (f : P → ComplexField) : Prop :=
  Smooth V T f ∧ ∀ j ≤ q, ∀ p ∈ V, ∀ v : Fin j → P, (∀ l, ‖v l‖ ≤ 1) → Q (jet V f j v p)

theorem ComplexJetBound.restrict {q j : ℕ} {Q : ComplexField → Prop} (hf : ComplexJetBound V T q Q f) (hj : j ≤ q) :
    ComplexJetBound V T j Q f :=
  ⟨hf.1,fun k hk ↦ hf.2 k (hk.trans hj)⟩

theorem ComplexJetBound.mono {q : ℕ} {Q Q' : ComplexField → Prop} (hf : ComplexJetBound V T q Q f)
    (h : ∀ F, Q F → Q' F) : ComplexJetBound V T q Q' f :=
  ⟨hf.1,fun j hj p hp v hv ↦ h _ (hf.2 j hj p hp v hv)⟩

theorem ComplexJetBound.congr {q : ℕ} {Q : ComplexField → Prop} (hf : ComplexJetBound V T q Q f)
    (hQ : ∀ {F H : ComplexField}, Q F → (∀ x t, t ∈ Icc 0 T → H x t = F x t) → Q H)
    (he : ∀ p ∈ V, ∀ x t, t ∈ Icc 0 T → g p x t = f p x t) : ComplexJetBound V T q Q g :=
  ⟨hf.1.congr (fun z hz ↦ he z.1 hz.1 z.2.1 z.2.2 hz.2.2),
    fun j hj p hp v hv ↦ hQ (hf.2 j hj p hp v hv)
      (fun x _t ht ↦ jet_congr_family hp j v he x ht)⟩

theorem ComplexJetBound.add {q : ℕ} {Q Q' Q'' : ComplexField → Prop}
    (hV : IsOpen V) (hf : ComplexJetBound V T q Q f) (hg : ComplexJetBound V T q Q' g)
    (hadd : ∀ {F H}, Q F → Q' H → Q'' (F+H))
    (hQ : ∀ {F H : ComplexField}, Q'' F → (∀ x t, t ∈ Icc 0 T → H x t = F x t) → Q'' H) :
    ComplexJetBound V T q Q'' (f+g) :=
  ⟨hf.1.add hg.1,fun j hj p hp v hv ↦ hQ (hadd (hf.2 j hj p hp v hv) (hg.2 j hj p hp v hv))
    (fun x _ ht ↦ jet_add hV hf.1 hg.1 hp j v x ht)⟩

theorem ComplexJetBound.pdir {q : ℕ} {Q : ComplexField → Prop} (hV : IsOpen V) (hT : 0 < T)
    (hf : ComplexJetBound V T (q+1) Q f) {h : P} (hh : ‖h‖ ≤ 1)
    (hQ : ∀ {F H : ComplexField}, Q F → (∀ x t, t ∈ Icc 0 T → H x t = F x t) → Q H) :
    ComplexJetBound V T q Q (pdir V f h) := by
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
theorem complex_jet_product {L M : ComplexField → Prop} {N : ℝ → ComplexField → Prop}
    (hV : IsOpen V) (hT : 0 < T) {b growth : ℝ} (hgrowth : 1 ≤ growth)
    (hL : ∀ {F H}, L F → (∀ x t, t ∈ Icc 0 T → H x t = F x t) → L H)
    (hM : ∀ {F H}, M F → (∀ x t, t ∈ Icc 0 T → H x t = F x t) → M H)
    (hN : ∀ {c F H}, N c F → (∀ x t, t ∈ Icc 0 T → H x t = F x t) → N c H)
    (hadd : ∀ {c F H}, N c F → N c H → N (growth*c) (F+H))
    (hmono : ∀ {c d F}, c ≤ d → N c F → N d F)
    (hmul : ∀ {F H}, L F → M H → N b (F*H))
    (hb : 0 ≤ b) (q : ℕ) :
    ComplexJetBound V T q L f → ComplexJetBound V T q M g → ComplexJetBound V T q (N (growth^q*b)) (f*g) := by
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
    simp only [jet,iteratedFDerivWithin_zero_apply,Pi.mul_apply]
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
      have hd := ComplexJetBound.add hV (ih hd₁ hg') (ih hf' hd₂) hadd hN
      have he := hd.congr hN (fun a ha x t ht ↦ pdir_mul hV hf.1 hg.1 ha h x ht)
      have hv : ∀ i, ‖Fin.init u i‖ ≤ 1 := fun i ↦ hu i.castSucc
      have hh := he.2 q le_rfl p hp (Fin.init u) hv
      have hsize : growth ^ (q+1) * b = growth * (growth^q*b) := by rw [pow_succ]; ring
      rw [hsize]
      apply hN hh
      intro x t ht
      exact jet_pdir (f := f*g) hV (hf.1.mul hg.1) hp q u x ht

end GPFilament.StageResidualFamily

end
