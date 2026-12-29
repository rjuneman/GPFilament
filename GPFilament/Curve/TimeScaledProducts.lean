/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.TimeScaledCalculus

/-! # Leibniz expansions with scaled Sobolev bounds -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function BigOperators
open scoped Topology ContDiff InnerProductSpace

namespace GPFilament.TimeScaled

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
variable {T : ℝ}

/-- Spatial decay and Sobolev bounds uniformly on the time interval. -/
def UniformSeq (T : ℝ) (V : ℝ → ℤ → F) : Prop :=
  ∀ s : ℝ, ∃ R, ∀ t ∈ Icc 0 T, IsRapid (V t) ∧ seqNorm s (V t) ≤ R

omit [FiniteDimensional ℂ F] in
omit [FiniteDimensional ℂ F] [NormedSpace ℂ F] in
theorem uniformSup {V : ℝ → ℤ → F} (h : UniformSeq T V) :
    ∃ R : ℝ, ∀ k t, t ∈ Icc 0 T → ‖V t k‖ ≤ R := by
  obtain ⟨R,H⟩ := h 0
  exact ⟨R,fun k t ht ↦ (by simpa only [Real.rpow_zero,one_mul] using
    (((H t ht).1.square 0).pointwise k).trans (H t ht).2)⟩

omit [FiniteDimensional ℂ F] in
omit [FiniteDimensional ℂ F] [NormedSpace ℂ F] in
theorem uniformRapid {V : ℝ → ℤ → F} (h : UniformSeq T V) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IsRapid (V t) := (Classical.choose_spec (h 0) t ht).1

/-- All assignments of `j` derivatives to the two factors, with repetitions. -/
def orders : ℕ → List (ℕ × ℕ)
  | 0 => [(0,0)]
  | j+1 => (orders j).map (fun p ↦ (p.1+1,p.2)) ++ (orders j).map (fun p ↦ (p.1,p.2+1))

theorem orders_weight (j : ℕ) {p : ℕ × ℕ} (hp : p ∈ orders j) : p.1+p.2 = j := by
  induction j generalizing p with
  | zero => simp [orders] at hp; simp [hp]
  | succ j ih =>
    simp only [orders,List.mem_append,List.mem_map] at hp
    rcases hp with ⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩ <;> have h := ih ha <;> omega

/-- A Leibniz sum, with one summand per assignment of derivatives. -/
def actionJet (B : ℝ → OpMatrix F) (V : ℝ → ℤ → F) (j : ℕ) (t : ℝ) : ℤ → F :=
  ((orders j).map fun p ↦ (matJet T B p.1 t).apply (seqJet T V p.2 t)).sum

theorem list_deriv {ι G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {s : Set ℝ}
    (l : List ι) (f g : ι → ℝ → G) {t : ℝ}
    (h : ∀ i ∈ l, HasDerivWithinAt (f i) (g i t) s t) :
    HasDerivWithinAt (fun x ↦ (l.map fun i ↦ f i x).sum) (l.map fun i ↦ g i t).sum s t := by
  induction l with
  | nil => exact hasDerivWithinAt_const _ _ _
  | cons i l ih =>
    exact (h i (by simp)).add (ih fun k hk ↦ h k (by simp [hk]))

theorem list_continuous {ι G : Type*} [NormedAddCommGroup G] {s : Set ℝ}
    (l : List ι) (f : ι → ℝ → G) (h : ∀ i ∈ l, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ (l.map fun i ↦ f i x).sum) s := by
  induction l with
  | nil => exact continuousOn_const
  | cons i l ih => exact (h i (by simp)).add (ih fun k hk ↦ h k (by simp [hk]))

theorem list_sum_eval {ι G : Type*} [AddMonoid G] (l : List ι) (f : ι → ℤ → G) (n : ℤ) :
    (l.map f).sum n = (l.map fun i ↦ f i n).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,Pi.add_apply,ih]

theorem list_sum_pair {ι G : Type*} [AddCommMonoid G] (l : List ι) (f g : ι → G) :
    (l.map fun i ↦ f i + g i).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons,List.sum_cons,ih]; ac_rfl

theorem contDiff_action (hT : 0 < T) {B : ℝ → OpMatrix F} {V : ℝ → ℤ → F} {m : ℕ}
    (hB : IsSmoothMatrix T B) (hV : ∀ k, ContDiffOn ℝ m (V · k) (Icc 0 T))
    (hU : ∀ j ≤ m, UniformSeq T (seqJet T V j)) :
    (∀ n, ContDiffOn ℝ m (fun t ↦ (B t).apply (V t) n) (Icc 0 T)) ∧
    ∀ j ≤ m, ∀ t ∈ Icc (0:ℝ) T, seqJet T (fun x ↦ (B x).apply (V x)) j t = actionJet (T := T) B V j t := by
  classical
  have hd := uniqueDiffOn_Icc hT
  choose R hR using fun a ↦ hB.2 a 2
  have hRb (a : ℕ) := row_decay (B := matJet T B a) (hR a)
  have hcB (a : ℕ) : ContinuousOn (matJet T B a) (Icc 0 T) :=
    hB.1.continuousOn_iteratedDerivWithin (by simp) hd
  have hdb (a : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt (matJet T B a) (matJet T B (a+1) t) (Icc 0 T) t := by
    rw [matJet,iteratedDerivWithin_succ]
    exact (hB.1.differentiableOn_iteratedDerivWithin (by simp) hd t ht).hasDerivWithinAt
  have hcV (b : ℕ) (hb : b ≤ m) (k : ℤ) : ContinuousOn (fun t ↦ seqJet T V b t k) (Icc 0 T) :=
    (hV k).continuousOn_iteratedDerivWithin (by exact_mod_cast hb) hd
  have hdv (b : ℕ) (hb : b < m) (k : ℤ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt (fun x ↦ seqJet T V b x k) (seqJet T V (b+1) t k) (Icc 0 T) t := by
    rw [seqJet,iteratedDerivWithin_succ]
    exact ((hV k).differentiableOn_iteratedDerivWithin (by exact_mod_cast hb) hd t ht).hasDerivWithinAt
  have hjc (j : ℕ) (hj : j ≤ m) (n : ℤ) :
      ContinuousOn (fun t ↦ actionJet (T := T) B V j t n) (Icc 0 T) := by
    simp only [actionJet,list_sum_eval]
    apply list_continuous
    intro p hp
    have hpm : p.2 ≤ m := by have he := orders_weight j hp; omega
    obtain ⟨M,hM⟩ := uniformSup (hU p.2 hpm)
    exact action_continuous (hcB p.1) (hcV p.2 hpm) (hRb p.1) hM n
  have hjd (j : ℕ) (hj : j < m) (n : ℤ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt (fun x ↦ actionJet (T := T) B V j x n)
        (actionJet (T := T) B V (j+1) t n) (Icc 0 T) t := by
    simp only [actionJet,list_sum_eval,orders,List.map_append,List.map_map,List.sum_append]
    rw [← list_sum_pair]
    simp only [list_sum_eval,Pi.add_apply,comp_apply]
    refine list_deriv (orders j)
      (fun p x ↦ (matJet T B p.1 x).apply (seqJet T V p.2 x) n)
      (fun p x ↦ (matJet T B (p.1+1) x).apply (seqJet T V p.2 x) n +
        (matJet T B p.1 x).apply (seqJet T V (p.2+1) x) n) ?_
    intro p hp
    have hp' : p.2 < m := by have he := orders_weight j hp; omega
    obtain ⟨M,hM⟩ := uniformSup (hU p.2 hp'.le)
    obtain ⟨M',hM'⟩ := uniformSup (hU (p.2+1) (by omega))
    exact action_hasDeriv hT (hdb p.1) (hdv p.2 hp') (hcB (p.1+1))
      (hcV (p.2+1) (by omega)) (hRb p.1) (hRb (p.1+1)) hM hM' ht n
  have HE (j : ℕ) (hj : j ≤ m) (t : ℝ) (ht : t ∈ Icc 0 T) :
      seqJet T (fun x ↦ (B x).apply (V x)) j t = actionJet (T := T) B V j t := by
    induction j generalizing t with
    | zero => simp [actionJet,orders]
    | succ j ih =>
      funext n
      have hh := hjd j (by omega) n t ht
      have he (x : ℝ) (hx : x ∈ Icc 0 T) := congrFun (ih (by omega) x hx) n
      have H' := hh.congr he (he t ht)
      change iteratedDerivWithin (j+1) (fun x ↦ (B x).apply (V x) n) (Icc 0 T) t = _
      rw [iteratedDerivWithin_succ]
      exact H'.derivWithin (hd t ht)
  refine ⟨fun n ↦ (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hd).mpr ⟨?_,?_⟩, HE⟩
  · intro j hj
    exact (hjc j hj n).congr (fun t ht ↦ congrFun (HE j hj t ht) n)
  · intro j hj t ht
    have he (x : ℝ) (hx : x ∈ Icc 0 T) := congrFun (HE j hj.le x hx) n
    exact ((hjd j hj n t ht).congr he (he t ht)).differentiableWithinAt

theorem list_le_sum {ι : Type*} (l : List ι) (f g : ι → ℝ)
    (h : ∀ i ∈ l, f i ≤ g i) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (h i (by simp)) (ih fun k hk ↦ h k (by simp [hk]))

theorem actionJet_uniform {B : ℝ → OpMatrix F} (hB : IsSmoothMatrix T B) {V : ℝ → ℤ → F} {j : ℕ}
    (hV : ∀ b ≤ j, UniformSeq T (seqJet T V b)) : UniformSeq T (actionJet (T := T) B V j) := by
  intro s
  let q := max s 0
  have hq : 0 ≤ q := le_max_right _ _
  choose R hR using fun a ↦ hB.2 a q
  choose P hP using fun a ↦ hB.2 a 0
  have hv (b : ℕ) (hb : b ≤ j) := hV b hb q
  choose M hM using hv
  let C (p : ℕ × ℕ) (hp : p ∈ orders j) : ℝ :=
    (2 : ℝ)^q * ((P p.1 + R p.1) * M p.2 (by have he := orders_weight j hp; omega))
  let Z (t : ℝ) (p : ℕ × ℕ) := (matJet T B p.1 t).apply (seqJet T V p.2 t)
  have hb (t : ℝ) (ht : t ∈ Icc 0 T) (p : ℕ × ℕ) (hp : p ∈ orders j) :
      IsRapid (Z t p) ∧ seqNorm q (Z t p) ≤ C p hp := by
    have hpj : p.2 ≤ j := by have he := orders_weight j hp; omega
    have hu := hM p.2 hpj t ht
    have eq := action_bound q hq (matJet T B p.1 t) (seqJet T V p.2 t) (hR p.1 t ht).1 hu.1
    have hL := (hu.1.square q).norm_mono hq
    refine ⟨eq.1,eq.2.trans ?_⟩
    dsimp only [C]
    rw [add_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul ((hP p.1 t ht).2) hu.2 (seqNorm_nonneg _ _)
        ((mass_nonneg _ _).trans (hP p.1 t ht).2))
      (mul_le_mul (hR p.1 t ht).2 (hL.trans hu.2) (seqNorm_nonneg _ _)
        ((mass_nonneg _ _).trans (hR p.1 t ht).2))) (Real.rpow_nonneg (by norm_num) _)
  let C' (p : ℕ × ℕ) := if hp : p ∈ orders j then C p hp else 0
  refine ⟨((orders j).map C').sum, fun t ht ↦ ?_⟩
  have hz := rapid_listSum (orders j) (Z t) (fun p hp ↦ (hb t ht p hp).1)
  refine ⟨hz,((hz.square q).norm_mono (le_max_left _ _)).trans
    ((seqNorm_listSum q (orders j) (Z t) (fun p hp ↦ (hb t ht p hp).1)).trans ?_)⟩
  apply list_le_sum
  intro p hp
  rw [show C' p = C p hp from dite_eq_left hp]
  exact (hb t ht p hp).2

end GPFilament.TimeScaled

end
