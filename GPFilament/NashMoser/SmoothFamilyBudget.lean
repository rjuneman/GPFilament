/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.NashMoser.SmoothFamilyDifferentiate

/-! # Finite grade losses and bounds for the solution jet expressions -/

@[expose] public noncomputable section

open Function Set
open scoped BigOperators

namespace GPFilament.NashMoser.SmoothFamily

variable {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

namespace Expr

private theorem seminorm_sum_le {ι U : Type*} [AddCommGroup U] [Module ℝ U]
    (p : Seminorm ℝ U) (s : Finset ι) (f : ι → U) :
    p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,map_zero,le_rfl]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (map_add_le_add p _ _).trans (add_le_add_right ih _)

/-- A data grade sufficient for the indicated output grade. -/
def gradeLoss {n : ℕ} : {s : Bool} → Expr n s → ℕ → ℕ
  | _, .data _ _, k => k
  | _, .add x y, k => max (gradeLoss x k) (gradeLoss y k)
  | _, .sub x y, k => max (gradeLoss x k) (gradeLoss y k)
  | _, .sum j x, k => (Finset.univ : Finset (Fin j)).sup fun i ↦ gradeLoss (x i) k
  | _, .apply j x, k => max (k+11) ((Finset.univ : Finset (Fin j)).sup fun i ↦ gradeLoss (x i) (k+1))
  | _, .solve g, k => max (k+11) (gradeLoss g (k+1))

/-- A bound for the expression on unit directions, given bounds for the base solution and
the data jets in the grades used by the expression. -/
def cap {n : ℕ} (C : ℕ → ℝ) (K : ℕ → ℕ → ℝ → ℝ) (Z : ℕ → ℝ) (B : ℝ) :
    {s : Bool} → Expr n s → ℕ → ℝ
  | _, .data _ _, _ => B
  | _, .add x y, k => cap C K Z B x k + cap C K Z B y k
  | _, .sub x y, k => cap C K Z B x k + cap C K Z B y k
  | _, .sum _ x, k => ∑ i, cap C K Z B (x i) k
  | _, .apply j x, k => max 0 (K k j (Z (k+1))) * ∏ i, cap C K Z B (x i) (k+1)
  | _, .solve g, k => max 0 (C k) * (2+Z (k+1)) * cap C K Z B g (k+1)

theorem cap_nonneg {C K Z B} (hZ : ∀ n, 0 ≤ Z n) (hB : 0 ≤ B)
    {n : ℕ} {s : Bool} (e : Expr n s) (k : ℕ) : 0 ≤ cap C K Z B e k := by
  induction e generalizing k with
  | data => exact hB
  | add _ _ h₁ h₂ | sub _ _ h₁ h₂ => exact add_nonneg (h₁ k) (h₂ k)
  | sum _ _ h => exact Finset.sum_nonneg fun i _ ↦ h i k
  | apply _ _ h => exact mul_nonneg (le_max_left _ _) (Finset.prod_nonneg fun i _ ↦ h i (k+1))
  | solve _ h => exact mul_nonneg (mul_nonneg (le_max_left _ _) (by positivity [hZ (k+1)])) (h (k+1))

variable {N : ℕ → Seminorm ℝ X} {M : ℕ → Seminorm ℝ Y}
  {C : ℕ → ℝ} {K : ℕ → ℕ → ℝ → ℝ} {r : ℝ} {Φ : X → Y} {D : X → X → Y} {Q : X → X → X → Y}
  {A : JetSeq X Y} {Ψ : X → Y → X} {S : ℝ → X → X}
  {J : JetSeq P Y} {V : Set P} {a : P} {z : X}

theorem eval_le_cap (H : IsTameProblem C r N M Φ D Ψ S) (HA : HasHigherTameJets K r N M Φ D Q A)
    (hM : IsGraded M) (ha : a ∈ V) (hz : N 0 z ≤ r) {Z : ℕ → ℝ} (hZ : ∀ n, 0 ≤ Z n)
    {B : ℝ} (hB : 0 ≤ B) {l m : ℕ} (hZb : ∀ n, n+10 ≤ l → N n z ≤ Z n)
    (hJ : JetBudget M V J l m B) {n : ℕ} (v : Fin n → P) (hv : ∀ i, ‖v i‖ ≤ 1)
    {s : Bool} (e : Expr n s) (k : ℕ) (hk : e.gradeLoss k ≤ l) (hm : e.dataOrder ≤ m) :
    grade N M k s (e.eval J A Ψ a z v) ≤ cap C K Z B e k := by
  induction e generalizing k with
  | data j x =>
    have h := hJ k hk j hm a ha (v ∘ x)
    have hprod : (∏ i : Fin j, ‖v (x i)‖) ≤ 1 := by
      simpa only [Finset.prod_const_one] using Finset.prod_le_prod₀ (s := Finset.univ)
        (g := fun _ : Fin j ↦ (1:ℝ)) (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hv (x i))
    exact h.trans ((mul_le_mul_of_nonneg_left hprod hB).trans_eq (mul_one _))
  | add x y h₁ h₂ =>
    have hk' : max (x.gradeLoss k) (y.gradeLoss k) ≤ l := hk
    have hm' : max x.dataOrder y.dataOrder ≤ m := hm
    exact (map_add_le_add _ _ _).trans (add_le_add (h₁ k (le_max_left _ _ |>.trans hk') (le_max_left _ _ |>.trans hm'))
      (h₂ k (le_max_right _ _ |>.trans hk') (le_max_right _ _ |>.trans hm')))
  | sub x y h₁ h₂ =>
    have hk' : max (x.gradeLoss k) (y.gradeLoss k) ≤ l := hk
    have hm' : max x.dataOrder y.dataOrder ≤ m := hm
    exact (map_sub_le_add _ _ _).trans (add_le_add (h₁ k (le_max_left _ _ |>.trans hk') (le_max_left _ _ |>.trans hm'))
      (h₂ k (le_max_right _ _ |>.trans hk') (le_max_right _ _ |>.trans hm')))
  | @sum s j x h =>
    change (grade N M k s) (∑ i, (x i).eval J A Ψ a z v) ≤ ∑ i, cap C K Z B (x i) k
    refine (seminorm_sum_le _ _ _).trans (Finset.sum_le_sum fun i hi ↦ h i k ?_ ?_)
    · exact (Finset.le_sup (f := fun i ↦ (x i).gradeLoss k) hi).trans hk
    · exact (Finset.le_sup (f := fun i ↦ (x i).dataOrder) hi).trans hm
  | apply j x h =>
    have hk' : max (k+11) (Finset.univ.sup fun i ↦ (x i).gradeLoss (k+1)) ≤ l := hk
    let b (i : Fin j) := ((x i).eval J A Ψ a z v).down
    have hb (i : Fin j) : N (k+1) (b i) ≤ cap C K Z B (x i) (k+1) :=
      h i (k+1) ((Finset.le_sup (f := fun i ↦ (x i).gradeLoss (k+1)) (Finset.mem_univ _)).trans
        ((le_max_right _ _).trans hk')) ((Finset.le_sup (f := fun i ↦ (x i).dataOrder) (Finset.mem_univ _)).trans hm)
    have hZ' := hZb (k+1) ((le_max_left _ _).trans hk')
    change M k (A j z b) ≤ max 0 (K k j (Z (k+1)))*∏ i, cap C K Z B (x i) (k+1)
    exact (HA.bound k j (Z (k+1)) z hz hZ' b).trans
      (mul_le_mul (le_max_right _ _) (Finset.prod_le_prod₀ (fun _ _ ↦ apply_nonneg _ _) (fun i _ ↦ hb i))
        (Finset.prod_nonneg fun _ _ ↦ apply_nonneg _ _) (le_max_left _ _))
  | solve g h =>
    have hk' : max (k+11) (g.gradeLoss (k+1)) ≤ l := hk
    let y := (g.eval J A Ψ a z v).down
    have hy : M (k+1) y ≤ cap C K Z B g (k+1) := h (k+1) ((le_max_right _ _).trans hk') hm
    have hZ' := hZb (k+1) ((le_max_left _ _).trans hk')
    have h₀ := (hM.mono (show 1 ≤ k+1 by omega) y).trans hy
    have h₁ := mul_le_mul (by linarith : 1+N (k+1) z ≤ 1+Z (k+1)) h₀ (apply_nonneg _ _) (by positivity [hZ (k+1)])
    change N k (Ψ z y) ≤ max 0 (C k)*(2+Z (k+1))*cap C K Z B g (k+1)
    exact (H.inv k z y hz).trans ((mul_le_mul (le_max_right _ _) (add_le_add hy h₁)
      (by positivity [apply_nonneg (N (k+1)) z,apply_nonneg (M (k+1)) y,apply_nonneg (M 1) y])
      (le_max_left _ _)).trans_eq (by ring))

end Expr

/-- Take the maximum of the finite losses used in an output jet budget. -/
def budgetLoss (n k : ℕ) : ℕ :=
  max (n+10) ((Finset.range (n+1)).sup fun m ↦ (Finset.range k).sup fun j ↦
    (Expr.solutionJet j).gradeLoss m)

/-- A common majorant for the finitely many output grade and order pairs. -/
def budgetCap (C : ℕ → ℝ) (K : ℕ → ℕ → ℝ → ℝ) (Z : ℕ → ℝ) (B : ℝ) (n k : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (n+1), (Z m + ∑ j ∈ Finset.range k, Expr.cap C K Z B (Expr.solutionJet j) m)

theorem budgetCap_base {C K Z B} (hZ : ∀ n, 0 ≤ Z n) (hB : 0 ≤ B) {m n k : ℕ} (hm : m ≤ n) :
    Z m ≤ budgetCap C K Z B n k := by
  have h (m j : ℕ) : 0 ≤ Expr.cap C K Z B (Expr.solutionJet j) m :=
    Expr.cap_nonneg hZ hB _ _
  exact (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ h m j)).trans
    (Finset.single_le_sum (fun i _ ↦ add_nonneg (hZ i) (Finset.sum_nonneg fun j _ ↦ h i j))
      (Finset.mem_range.mpr (by omega)))

theorem budgetCap_positive_order {C K Z B} (hZ : ∀ n, 0 ≤ Z n) (hB : 0 ≤ B)
    {m n j k : ℕ} (hm : m ≤ n) (hj : j < k) :
    Expr.cap C K Z B (Expr.solutionJet j) m ≤ budgetCap C K Z B n k := by
  have h (m j : ℕ) : 0 ≤ Expr.cap C K Z B (Expr.solutionJet j) m :=
    Expr.cap_nonneg hZ hB _ _
  exact (Finset.single_le_sum (f := fun j ↦ Expr.cap C K Z B (Expr.solutionJet j) m)
    (fun j _ ↦ h m j) (Finset.mem_range.mpr hj)).trans
      ((le_add_of_nonneg_left (hZ m)).trans
        (Finset.single_le_sum (fun i _ ↦ add_nonneg (hZ i) (Finset.sum_nonneg fun j _ ↦ h i j))
          (Finset.mem_range.mpr (by omega))))

theorem budgetLoss_positive_order {m n j k : ℕ} (hm : m ≤ n) (hj : j < k) :
    (Expr.solutionJet j).gradeLoss m ≤ budgetLoss n k :=
  (Finset.le_sup (f := fun j ↦ (Expr.solutionJet j).gradeLoss m) (Finset.mem_range.mpr hj)).trans
    ((Finset.le_sup (f := fun m ↦ (Finset.range k).sup fun j ↦ (Expr.solutionJet j).gradeLoss m)
      (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _))

end GPFilament.NashMoser.SmoothFamily

end
