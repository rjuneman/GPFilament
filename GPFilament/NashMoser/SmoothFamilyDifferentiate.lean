/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.NashMoser.SmoothFamilyExpressions
public import GPFilament.NashMoser.SmoothFamilySolve

/-! # Differentiating expressions for the higher solution jets -/

@[expose] public noncomputable section

open Function Set Filter
open scoped Topology BigOperators

namespace GPFilament.NashMoser.SmoothFamily

universe u

variable {P X Y I : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
variable {N : ℕ → Seminorm ℝ X} {M : ℕ → Seminorm ℝ Y}
  {C : ℕ → ℝ} {K : ℕ → ℕ → ℝ → ℝ} {r : ℝ} {Φ : X → Y} {D : X → X → Y} {Q : X → X → X → Y}
  {A : JetSeq X Y} {Ψ : X → Y → X} {S : ℝ → X → X}
  {d : P → Y} {J : JetSeq P Y} {V : Set P} {a : P} {z : P → X}

/-- Use the source or data seminorm according to the type of the expression. -/
def grade (N : ℕ → Seminorm ℝ X) (M : ℕ → Seminorm ℝ Y) (k : ℕ) :
    (s : Bool) → Seminorm ℝ (Expr.Value X Y s)
  | false => (N k).comp ULift.moduleEquiv.toLinearMap
  | true => (M k).comp ULift.moduleEquiv.toLinearMap

omit [NormedSpace ℝ P] in
theorem uniform_ulift_iff {U : Type*} [AddCommGroup U] [Module ℝ U]
    {p : Seminorm ℝ U} {f df : P → I → ULift.{u} U} :
    UniformDeriv (p.comp ULift.moduleEquiv.toLinearMap) a f df ↔
      UniformDeriv p a (fun b i ↦ (f b i).down) (fun h i ↦ (df h i).down) := by
  constructor <;> intro H <;> exact ⟨H.value,H.deriv,H.error⟩

theorem ulift_down_sum {U ι : Type*} [AddCommGroup U] [Module ℝ U]
    (s : Finset ι) (f : ι → ULift.{u} U) :
    (∑ i ∈ s, f i).down = ∑ i ∈ s, (f i).down :=
  map_sum (ULift.moduleEquiv (R := ℝ)).toLinearMap f s

namespace Expr

private def headLinear {U W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    {n : ℕ} (F : MultilinearMap (RingHom.id ℝ) (fun _ : Fin (n+1) ↦ U) W)
    (v : Fin n → U) : U →ₗ[ℝ] W where
  toFun h := F (Fin.cons h v)
  map_add' x y := by simp only [← MultilinearMap.curryLeft_apply,map_add,add_apply]
  map_smul' c h := by simp only [← MultilinearMap.curryLeft_apply,map_smul,smul_apply,RingHom.id_apply]

theorem eval_shift {n : ℕ} (a : P) (u : X) (v : Fin n → P) (h : P)
    {s : Bool} (e : Expr n s) :
    (e.rename Fin.succ).eval J A Ψ a u (Fin.cons h v) = e.eval J A Ψ a u v := by
  rw [eval_rename]
  rfl

theorem eval_deriv_data {n j : ℕ} (a : P) (u : X) (v : Fin n → P) (h : P) (x : Fin j → Fin n) :
    (Expr.data j x).deriv.eval J A Ψ a u (Fin.cons h v) =
      ULift.up (J (j+1) a (Fin.cons h (v ∘ x))) := by
  simp only [deriv,eval]
  congr 2
  funext i
  exact Fin.cases rfl (fun _ ↦ rfl) i

theorem eval_deriv_apply {n j : ℕ} (a : P) (u : X) (v : Fin n → P) (h : P)
    (x : Fin j → Expr n false) :
    (Expr.apply j x).deriv.eval J A Ψ a u (Fin.cons h v) =
      ULift.up (A (j+1) u (Fin.cons (Ψ u (J 1 a ![h])) (fun i ↦ ((x i).eval J A Ψ a u v).down))) +
        ∑ i, ULift.up (A j u (update (fun k ↦ ((x k).eval J A Ψ a u v).down) i
          ((x i).deriv.eval J A Ψ a u (Fin.cons h v)).down)) := by
  simp only [deriv, eval]
  congr 1
  · congr 2
    funext j'
    refine Fin.cases ?_ (fun _ ↦ ?_) j'
    · exact congrArg ULift.down (eval_first J A Ψ a u h v)
    · simp only [Fin.cons_succ,eval_shift]
  · apply Finset.sum_congr rfl
    intro i _
    congr 2
    funext k
    by_cases hk : k=i
    · subst k; rw [update_self,update_self]
    · rw [update_of_ne hk,update_of_ne hk,eval_shift]

theorem eval_deriv_solve {n : ℕ} (HA : HasHigherTameJets K r N M Φ D Q A)
    (a : P) {u : X} (hu : N 0 u ≤ r) (v : Fin n → P) (h : P) (g : Expr n true) :
    (Expr.solve g).deriv.eval J A Ψ a u (Fin.cons h v) =
      ULift.up (Ψ u ((g.deriv.eval J A Ψ a u (Fin.cons h v)).down-
        Q u (Ψ u (J 1 a ![h])) (Ψ u (g.eval J A Ψ a u v).down))) := by
  simp only [deriv,eval]
  have hargs : (fun i ↦ ((![first n, (rename Fin.succ g).solve] i).eval J A Ψ a u (Fin.cons h v)).down) =
      ![Ψ u (J 1 a ![h]), Ψ u (g.eval J A Ψ a u v).down] := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact congrArg ULift.down (eval_first J A Ψ a u h v)
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      change Ψ u ((rename Fin.succ g).eval J A Ψ a u (Fin.cons h v)).down = Ψ u (g.eval J A Ψ a u v).down
      rw [eval_shift]
  change ULift.up (Ψ u ((g.deriv.eval J A Ψ a u (Fin.cons h v)).down - A 2 u _)) = _
  rw [hargs,HA.two _ _ _ hu]

theorem uniform_eval (H : IsSmoothTameProblem C r N M Φ D Q Ψ S)
    (HA : HasHigherTameJets K r N M Φ D Q A) (hM : IsGraded M)
    (hJ : GradeJetOn M V d J) (hV : IsOpen V) (ha : a ∈ V)
    (hzr : ∀ᶠ h in 𝓝 0, N 0 (z (a+h)) ≤ r)
    (hz : ∀ k, HasGradeDeriv (N k) z (fun h ↦ Ψ (z a) (J 1 a ![h])) a)
    {n : ℕ} (v : I → Fin n → P) {R : ℝ} (hR : 0 ≤ R) (hv : ∀ i j, ‖v i j‖ ≤ R)
    {s : Bool} (e : Expr n s) (k : ℕ) :
    UniformDeriv (grade N M k s) a (fun b i ↦ e.eval J A Ψ b (z b) (v i))
      (fun h i ↦ e.deriv.eval J A Ψ a (z a) (Fin.cons h (v i))) := by
  have hz0 : N 0 (z a) ≤ r := by simpa only [add_zero] using hzr.self_of_nhds
  induction e generalizing k with
  | data j x =>
    apply (uniform_ulift_iff (p := M k)).mpr
    simpa only [eval,eval_deriv_data] using
      (gradeJet_uniform (n := k) hJ hV ha (fun i ↦ v i ∘ x) hR fun i j' ↦ hv i (x j'))
  | add _ _ h₁ h₂ =>
    simpa only [deriv,eval] using (h₁ k).add (h₂ k)
  | sub _ _ h₁ h₂ =>
    simpa only [deriv,eval] using (h₁ k).sub (h₂ k)
  | sum j _ h =>
    simpa only [deriv,eval] using UniformDeriv.sum (Finset.univ : Finset (Fin j)) (fun i _ ↦ h i k)
  | apply j x h =>
    apply (uniform_ulift_iff (p := M k)).mpr
    have hh := uniform_tame_product HA k j hzr (hz (k+1))
      (fun i ↦ (uniform_ulift_iff (p := N (k+1))).mp (h i (k+1)))
    change UniformDeriv (M k) a _ _
    convert hh using 1
    · rfl
    · funext h v'
      rw [eval_deriv_apply]
      change _ + (∑ i, ULift.up (_ : Y)).down = _
      rw [ulift_down_sum]
  | solve g h =>
    apply (uniform_ulift_iff (p := N k)).mpr
    simpa only [eval,eval_deriv_solve HA _ hz0] using
      uniform_solve H HA hM hzr hz (fun j ↦ (uniform_ulift_iff (p := M j)).mp (h j)) k

/-- The new direction enters the differentiated expression linearly. -/
theorem deriv_head_linear (H : IsSmoothTameProblem C r N M Φ D Q Ψ S)
    (HA : HasHigherTameJets K r N M Φ D Q A)
    {n : ℕ} (a : P) {u : X} (hu : N 0 u ≤ r) (v : Fin n → P) {s : Bool} (e : Expr n s) :
    ∃ L : P →ₗ[ℝ] Value X Y s, ∀ h, L h = e.deriv.eval J A Ψ a u (Fin.cons h v) := by
  let inv := (H.inv_linear hu).mk' (Ψ u)
  let dz : P →ₗ[ℝ] X := inv.comp (headLinear (J 1 a) ![])
  have hdz (h : P) : dz h = Ψ u (J 1 a ![h]) := rfl
  induction e with
  | data j x =>
    exact ⟨ULift.moduleEquiv.symm.toLinearMap.comp (headLinear (J (j+1) a) (v ∘ x)),fun h ↦
      (eval_deriv_data (J := J) (A := A) (Ψ := Ψ) a u v h x).symm⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨L,hL⟩ := h₁
    obtain ⟨R,hR⟩ := h₂
    exact ⟨L+R,fun h ↦ by simp only [LinearMap.add_apply,hL,hR,deriv,eval]⟩
  | sub _ _ h₁ h₂ =>
    obtain ⟨L,hL⟩ := h₁
    obtain ⟨R,hR⟩ := h₂
    exact ⟨L-R,fun h ↦ by simp only [LinearMap.sub_apply,hL,hR,deriv,eval]⟩
  | sum j f ih =>
    choose L hL using ih
    exact ⟨∑ i, L i,fun h ↦ by simp only [LinearMap.sum_apply,hL,deriv,eval]⟩
  | apply j f ih =>
    choose L hL using ih
    let b (i : Fin j) := ((f i).eval J A Ψ a u v).down
    refine ⟨ULift.moduleEquiv.symm.toLinearMap.comp ((headLinear (A (j+1) u) b).comp dz) +
      ∑ i, ULift.moduleEquiv.symm.toLinearMap.comp (((A j u).toLinearMap b i).comp
        (ULift.moduleEquiv.toLinearMap.comp (L i))),fun h ↦ ?_⟩
    simp only [LinearMap.add_apply,LinearMap.sum_apply,LinearMap.comp_apply,eval_deriv_apply,← hL,← hdz]
    rfl
  | solve g ih =>
    obtain ⟨L,hL⟩ := ih
    let b := Ψ u (g.eval J A Ψ a u v).down
    let R := (H.quad_linear_left u b hu).mk' (fun h ↦ Q u h b)
    refine ⟨ULift.moduleEquiv.symm.toLinearMap.comp (inv.comp
      (ULift.moduleEquiv.toLinearMap.comp L-R.comp dz)),fun h ↦ ?_⟩
    simp only [LinearMap.comp_apply,LinearMap.sub_apply,hL,hdz,eval_deriv_solve HA _ hu]
    rfl

end Expr
end GPFilament.NashMoser.SmoothFamily

end
