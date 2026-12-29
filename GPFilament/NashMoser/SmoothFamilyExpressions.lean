/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.NashMoser.Jets
public import Mathlib.LinearAlgebra.Multilinear.Curry
public import Mathlib.Algebra.Module.ULift

/-! # Expressions for successive derivatives of the tame inverse -/

@[expose] public noncomputable section

open Function
open scoped BigOperators

namespace GPFilament.NashMoser.SmoothFamily

/-- An expression takes a tuple of parameter directions. Its value lies in the source space
when the index is false and in the data space when the index is true. -/
inductive Expr (n : ℕ) : Bool → Type
  | data (j : ℕ) (slots : Fin j → Fin n) : Expr n true
  | add {s : Bool} (x y : Expr n s) : Expr n s
  | sub {s : Bool} (x y : Expr n s) : Expr n s
  | sum {s : Bool} (j : ℕ) (x : Fin j → Expr n s) : Expr n s
  | apply (j : ℕ) (x : Fin j → Expr n false) : Expr n true
  | solve (g : Expr n true) : Expr n false

namespace Expr

universe u v

/-- Substitute directions from a new tuple. -/
def rename {n m : ℕ} (f : Fin n → Fin m) : {s : Bool} → Expr n s → Expr m s
  | _, .data j u => .data j (f ∘ u)
  | _, .add x y => .add (rename f x) (rename f y)
  | _, .sub x y => .sub (rename f x) (rename f y)
  | _, .sum j x => .sum j fun i ↦ rename f (x i)
  | _, .apply j x => .apply j fun i ↦ rename f (x i)
  | _, .solve g => .solve (rename f g)

/-- The derivative of the solution, evaluated in the first direction of the tuple. -/
def first (n : ℕ) : Expr (n+1) false := .solve (.data 1 ![0])

/-- Differentiate an expression by adding a new direction at the front of the tuple. -/
def deriv {n : ℕ} : {s : Bool} → Expr n s → Expr (n+1) s
  | _, .data j u => .data (j+1) (Fin.cons 0 (Fin.succ ∘ u))
  | _, .add x y => .add (deriv x) (deriv y)
  | _, .sub x y => .sub (deriv x) (deriv y)
  | _, .sum j x => .sum j fun i ↦ deriv (x i)
  | _, .apply j x =>
    .add (.apply (j+1) (Fin.cons (first n) (fun i ↦ rename Fin.succ (x i))))
      (.sum j fun i ↦ .apply j (update (fun k ↦ rename Fin.succ (x k)) i (deriv (x i))))
  | _, .solve g =>
    .solve (.sub (deriv g) (.apply 2 ![first n, .solve (rename Fin.succ g)]))

/-- The expression for the solution jet of order j+1. -/
def solutionJet : (j : ℕ) → Expr (j+1) false
  | 0 => first 0
  | j+1 => deriv (solutionJet j)

/-- The largest data derivative that an expression can use. -/
def dataOrder {n : ℕ} : {s : Bool} → Expr n s → ℕ
  | _, .data j _ => j
  | _, .add x y => max (dataOrder x) (dataOrder y)
  | _, .sub x y => max (dataOrder x) (dataOrder y)
  | _, .sum j x => (Finset.univ : Finset (Fin j)).sup fun i ↦ dataOrder (x i)
  | _, .apply j x => (Finset.univ : Finset (Fin j)).sup fun i ↦ dataOrder (x i)
  | _, .solve g => dataOrder g

theorem dataOrder_rename {n m : ℕ} (f : Fin n → Fin m) {s : Bool} (e : Expr n s) :
    (e.rename f).dataOrder = e.dataOrder := by
  induction e with
  | data => rfl
  | add _ _ h₁ h₂ | sub _ _ h₁ h₂ => simp only [rename,dataOrder,h₁,h₂]
  | sum _ _ h | apply _ _ h => simp only [rename,dataOrder,h]
  | solve _ h => exact h

@[simp] theorem dataOrder_first (n : ℕ) : (first n).dataOrder = 1 := rfl

theorem dataOrder_deriv {n : ℕ} {s : Bool} (e : Expr n s) :
    e.deriv.dataOrder ≤ e.dataOrder+1 := by
  induction e with
  | data => exact le_rfl
  | add _ _ h₁ h₂ | sub _ _ h₁ h₂ =>
    simp only [deriv,dataOrder,max_le_iff]
    exact ⟨h₁.trans (Nat.add_le_add_right (le_max_left _ _) 1),
      h₂.trans (Nat.add_le_add_right (le_max_right _ _) 1)⟩
  | sum _ x h =>
    simp only [deriv,dataOrder]
    exact Finset.sup_le fun i hi ↦ (h i).trans
      (Nat.add_le_add_right (Finset.le_sup (f := fun i ↦ (x i).dataOrder) hi) 1)
  | apply j f h =>
    simp only [deriv,dataOrder,max_le_iff]
    constructor
    · apply Finset.sup_le
      intro i _
      refine Fin.cases ?_ (fun k ↦ ?_) i
      · simp only [Fin.cons_zero,dataOrder_first]; omega
      · simp only [Fin.cons_succ,dataOrder_rename]
        exact (Finset.le_sup (f := fun i ↦ (f i).dataOrder) (Finset.mem_univ k)).trans (Nat.le_succ _)
    · apply Finset.sup_le
      intro i _
      apply Finset.sup_le
      intro k _
      by_cases hk : k=i
      · subst k
        rw [update_self]
        exact (h i).trans (Nat.add_le_add_right
          (Finset.le_sup (f := fun i ↦ (f i).dataOrder) (Finset.mem_univ i)) 1)
      · rw [update_of_ne hk,dataOrder_rename]
        exact (Finset.le_sup (f := fun i ↦ (f i).dataOrder) (Finset.mem_univ k)).trans (Nat.le_succ _)
  | solve g h =>
    simp only [deriv,dataOrder,max_le_iff]
    refine ⟨h,?_⟩
    apply Finset.sup_le
    intro i _
    fin_cases i
    · change 1 ≤ g.dataOrder+1
      omega
    · change (rename Fin.succ g).dataOrder ≤ g.dataOrder+1
      rw [dataOrder_rename]
      exact Nat.le_succ _

theorem dataOrder_solutionJet (j : ℕ) : (solutionJet j).dataOrder ≤ j+1 := by
  induction j with
  | zero => rfl
  | succ j ih => exact (dataOrder_deriv _).trans (Nat.add_le_add_right ih 1)

/-- The ambient vector space selected by the index of the expression. -/
abbrev Value (X : Type u) (Y : Type v) : Bool → Type (max u v)
  | false => ULift.{v} X
  | true => ULift.{u} Y

instance {X : Type u} {Y : Type v} [AddCommGroup X] [AddCommGroup Y] (s : Bool) : AddCommGroup (Value X Y s) :=
  Bool.rec (motive := fun s ↦ AddCommGroup (Value X Y s))
    (show AddCommGroup (ULift.{v} X) from inferInstance)
    (show AddCommGroup (ULift.{u} Y) from inferInstance) s

instance {X : Type u} {Y : Type v} [AddCommGroup X] [AddCommGroup Y] [Module ℝ X] [Module ℝ Y] (s : Bool) :
    Module ℝ (Value X Y s) :=
  Bool.rec (motive := fun s ↦ Module ℝ (Value X Y s))
    (show Module ℝ (ULift.{v} X) from inferInstance)
    (show Module ℝ (ULift.{u} Y) from inferInstance) s

variable {P X Y : Type*} [AddCommGroup P] [Module ℝ P] [AddCommGroup X] [Module ℝ X]
  [AddCommGroup Y] [Module ℝ Y]

/-- Evaluate using the data jets, map jets, and the tame inverse at the chosen point. -/
def eval {n : ℕ} (J : JetSeq P Y) (A : JetSeq X Y) (Ψ : X → Y → X) (a : P) (z : X)
    (v : Fin n → P) : {s : Bool} → Expr n s → Value X Y s
  | _, .data j u => ULift.up (J j a (v ∘ u))
  | _, .add x y => eval J A Ψ a z v x + eval J A Ψ a z v y
  | _, .sub x y => eval J A Ψ a z v x - eval J A Ψ a z v y
  | _, .sum _ x => ∑ i, eval J A Ψ a z v (x i)
  | _, .apply j x => ULift.up (A j z fun i ↦ (eval J A Ψ a z v (x i)).down)
  | _, .solve g => ULift.up (Ψ z (eval J A Ψ a z v g).down)

theorem eval_rename {n m : ℕ} (J : JetSeq P Y) (A : JetSeq X Y) (Ψ : X → Y → X)
    (a : P) (z : X) (v : Fin m → P) (f : Fin n → Fin m) {s : Bool} (e : Expr n s) :
    (e.rename f).eval J A Ψ a z v = e.eval J A Ψ a z (v ∘ f) := by
  induction e with
  | data => rfl
  | add _ _ h₁ h₂ | sub _ _ h₁ h₂ => simp only [rename,eval,h₁,h₂]
  | sum _ _ h | apply _ _ h => simp only [rename,eval,h]
  | solve _ h => simp only [rename,eval,h]

theorem eval_first {n : ℕ} (J : JetSeq P Y) (A : JetSeq X Y) (Ψ : X → Y → X)
    (a : P) (z : X) (h : P) (v : Fin n → P) :
    (first n).eval J A Ψ a z (Fin.cons h v) = ULift.up (Ψ z (J 1 a ![h])) := by
  simp only [first, eval]
  congr 3
  funext i
  fin_cases i
  rfl

end Expr
end GPFilament.NashMoser.SmoothFamily

end
