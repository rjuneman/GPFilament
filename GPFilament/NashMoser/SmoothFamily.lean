/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.NashMoser.SmoothFamilyUnit
import GPFilament.NashMoser.SmoothFamilyBudget

/-! # Smooth parameter dependence for the Nash–Moser inverse -/

@[expose] public noncomputable section

open Function Filter Set Asymptotics
open scoped Topology

namespace GPFilament.NashMoser

open SmoothFamily

private theorem uniform_congr_family {P X I : Type*} [NormedAddCommGroup P] [AddCommGroup X] [Module ℝ X]
    {p : Seminorm ℝ X} {a : P} {f f' df df' : P → I → X}
    (h : UniformDeriv p a f df) (he : ∀ᶠ h in 𝓝 0, ∀ v, f (a+h) v = f' (a+h) v)
    (hd : ∀ h v, df h v = df' h v) :
    UniformDeriv p a f' df' := by
  have he₀ := he.self_of_nhds
  rw [add_zero] at he₀
  obtain ⟨B,hB,hf⟩ := h.value
  refine ⟨⟨B,hB,fun v ↦ (he₀ v) ▸ hf v⟩,?_,?_⟩
  · simpa only [hd] using h.deriv
  · refine h.error.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_uniform_iff.mpr he] with q hq
    rw [hq,he₀,hd]

private theorem data_first_deriv {P Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [AddCommGroup Y] [Module ℝ Y] {M : ℕ → Seminorm ℝ Y} {V : Set P} {d : P → Y} {J : JetSeq P Y}
    (hV : IsOpen V) (hJ : GradeJetOn M V d J) {a : P} (ha : a ∈ V) (n : ℕ) :
    HasGradeDeriv (M n) d (fun h ↦ J 1 a ![h]) a := by
  have h := gradeJet_uniform (n := n) hJ hV ha (fun _ : Unit ↦ (![] : Fin 0 → P))
    (R := 0) le_rfl (fun _ i ↦ Fin.elim0 i)
  have hd := uniform_congr_family h (f' := fun b (_ : Unit) ↦ d b)
    ((eventually_add_mem hV ha).mono fun b hb _ ↦ hJ.1 _ hb)
    (df' := fun h (_ : Unit) ↦ J 1 a ![h]) (fun _ _ ↦ rfl)
  exact hd.point ()

private theorem solution_first_deriv {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    {C : ℕ → ℝ} {r η : ℝ} {N : ℕ → Seminorm ℝ X} {M : ℕ → Seminorm ℝ Y} {Φ : X → Y} {D : X → X → Y}
    {Q : X → X → X → Y} {Ψ : X → Y → X} {S : ℝ → X → X}
    (H : IsSmoothTameProblem C r N M Φ D Q Ψ S) (hN : IsGraded N) (hr1 : r ≤ 1) (hηr : η ≤ r)
    (hηC : 60*C 1^2*η ≤ 1) {V : Set P} {d : P → Y} {z : P → X} {J : JetSeq P Y}
    (hV : IsOpen V) (hJ : GradeJetOn M V d J)
    (hz : ∀ a ∈ V, Φ (z a) = d a ∧ N 2 (z a) ≤ η)
    {L : ℕ → ℝ} (hZ : ∀ a ∈ V, ∀ n, N n (z a) ≤ L n*(1+M (n+10) (d a-Φ 0))) :
    ∀ a ∈ V, ∀ n, HasGradeDeriv (N n) z (fun h ↦ Ψ (z a) (J 1 a ![h])) a := by
  intro a ha n
  have hd (j : ℕ) := data_first_deriv hV hJ ha j
  let k := n+4
  let m := k+10
  let B := |L k| * (2+M m (d a-Φ 0))
  have hB : ∀ᶠ h in 𝓝 0, M m (d (a+h)-d a) ≤ 1 :=
    ((isLittleO_one_iff ℝ).mp ((hd m).sub_isBigO.trans_isLittleO norm_isLittleO_one)).eventually_le_const one_pos
  refine H.toIsTameProblem.hasGradeDeriv hN hr1 (fun _ h g hu ↦ H.inv_sub hu h g) hηr hηC
    (B := B) ?_ (fun j _ ↦ hd j)
  filter_upwards [eventually_add_mem hV ha,hB] with h hh hbound
  refine ⟨(hz _ hh).1,(hz _ hh).2,(hZ _ hh k).trans ?_⟩
  have he : d (a+h)-Φ 0 = (d (a+h)-d a)+(d a-Φ 0) := by abel
  have hs : M m (d (a+h)-Φ 0) ≤ 1+M m (d a-Φ 0) := by
    rw [he]
    exact (map_add_le_add _ _ _).trans (add_le_add hbound le_rfl)
  have hm := apply_nonneg (M m) (d (a+h)-Φ 0)
  have hL := abs_nonneg (L k)
  change L k*(1+M m (d (a+h)-Φ 0)) ≤ B
  unfold B
  exact (mul_le_mul (le_abs_self _) (by linarith : 1+M m (d (a+h)-Φ 0) ≤ 2+M m (d a-Φ 0))
    (by positivity) hL)

/-- **The solution is smooth in the parameter.** The numbers `η` and `τ` depend only on the constants of the problem and serve for all orders. If the data are smooth in every grade on an open
set of a normed space and small there, then the solutions in the ball `N 2 u ≤ η` are smooth in every grade. A bound of the derivatives of the solution up to the order `k` in the grades
up to `n` follows from a bound of the data up to the same order in finitely many grades. -/
theorem inverse_smooth {C : ℕ → ℝ} {K : ℕ → ℕ → ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ η > 0, η ≤ r ∧ ∃ τ > 0, ∃ (l : ℕ → ℕ → ℕ) (b : ℕ → ℕ → ℝ → ℝ), ∀ {X Y P : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] [NormedAddCommGroup P]
      [NormedSpace ℝ P] {N : ℕ → Seminorm ℝ X} {M : ℕ → Seminorm ℝ Y} {Φ : X → Y} {D : X → X → Y} {Q : X → X → X → Y}
      {Ψ : X → Y → X} {S : ℝ → X → X} {A : JetSeq X Y},
      IsGraded N → IsGradedComplete N → IsGraded M → IsSmoothTameProblem C r N M Φ D Q Ψ S → HasHigherTameJets K r N M Φ D Q A →
      ∀ {V : Set P} {d : P → Y} {J : JetSeq P Y}, IsOpen V → (∀ a ∈ V, M 1 (d a - Φ 0) ≤ τ ∧ M 24 (d a - Φ 0) ≤ 1) → GradeJetOn M V d J →
      ∃ (z : P → X) (J' : JetSeq P X), (∀ a ∈ V, Φ (z a) = d a ∧ N 2 (z a) ≤ η ∧ ∀ u, N 2 u ≤ η → Φ u = d a → u = z a) ∧
        GradeJetOn N V z J' ∧ (∀ a ∈ V, ∀ h, D (z a) (J' 1 a ![h]) = J 1 a ![h]) ∧
        ∀ n k B, M (l n k) (Φ 0) ≤ B → JetBudget M V J (l n k) k B → JetBudget N V J' n k (b n k B) := by
  classical
  obtain ⟨η,hη,τ,hτ,L,h⟩ := inverse_dependence (C := C) hr hr1
  let Z (B : ℝ) (n : ℕ) := |L n| * (1+2*B)
  refine ⟨min η r,lt_min hη hr,min_le_right _ _,τ,hτ,budgetLoss,fun n k B ↦ budgetCap C K (Z B) B n k,?_⟩
  intro X Y P _ _ _ _ _ _ N M Φ D Q Ψ S A hN hNc hM H HA V d J hV hsmall hJ
  obtain ⟨hηr,hηC,hinj,hex,_⟩ := h hN hNc hM H.toIsTameProblem
  rw [min_eq_left hηr]
  have hex' (a : P) : ∃ z, N 2 z ≤ η ∧ (a ∈ V → Φ z = d a ∧
      ∀ n, N n z ≤ L n*(1+M (n+10) (d a-Φ 0))) := by
    by_cases ha : a ∈ V
    · obtain ⟨z,hz,hz₂,hZ⟩ := hex (d a) (hsmall a ha).1 (hsmall a ha).2
      exact ⟨z,hz₂,fun _ ↦ ⟨hz,hZ⟩⟩
    · exact ⟨0,by rw [map_zero]; exact hη.le,fun h ↦ (ha h).elim⟩
  choose z hz₂ hz using hex'
  have hzr (a : P) (_ : a ∈ V) : N 0 (z a) ≤ r :=
    (hN.mono (by decide : 0 ≤ 2) _).trans ((hz₂ a).trans hηr)
  have hFirst := solution_first_deriv H hN hr1 hηr hηC hV hJ
    (fun a ha ↦ ⟨(hz a ha).1,hz₂ a⟩) (fun a ha ↦ (hz a ha).2)
  have hMulti := rawJet_multilinear H HA hN hM hJ hV hzr hFirst
  let J' (j : ℕ) (a : P) : MultilinearMap (RingHom.id ℝ) (fun _ : Fin j ↦ P) X :=
    if h : a ∈ V then (hMulti j a h).choose else 0
  have hJ' (j : ℕ) (a : P) (ha : a ∈ V) (v : Fin j → P) :
      J' j a v = rawJet z J A Ψ a j v := by
    change (if h : a ∈ V then (hMulti j a h).choose else 0) v = _
    rw [dite_eq_left ha]
    exact (hMulti j a ha).choose_spec v
  refine ⟨z,J',fun a ha ↦ ⟨(hz a ha).1,hz₂ a,fun u hu he ↦ hinj u (z a) hu (hz₂ a) (he.trans (hz a ha).1.symm)⟩,?_,?_,?_⟩
  · refine gradeJet_of_uniform (fun a ha ↦ hJ' 0 a ha ![]) ?_
    intro n j a ha
    have h := rawJet_uniform (I := UnitDirections P j) H HA hM hJ hV ha hzr (hFirst a ha)
      Subtype.val zero_le_one (fun v i ↦ v.2 i) n
    exact uniform_congr_family h ((eventually_add_mem hV ha).mono (fun b hb v ↦ (hJ' j _ hb v.1).symm))
      (fun h v ↦ (hJ' (j+1) a ha (Fin.cons h v.1)).symm)
  · intro a ha h
    rw [hJ' 1 a ha,rawJet_one,H.right_inv _ _ (hzr a ha)]
  · intro n k B hΦ hB m hm j hj a ha v
    have hB₀ : 0 ≤ B := (apply_nonneg _ _).trans hΦ
    have hZ₀ (n : ℕ) : 0 ≤ Z B n := by unfold Z; positivity
    have hZb (n' : ℕ) (hl : n'+10 ≤ budgetLoss n k) : N n' (z a) ≤ Z B n' := by
      have hΦ' := (hM.mono hl (Φ 0)).trans hΦ
      have hd' : M (n'+10) (d a) ≤ B := by
        have he := hB (n'+10) hl 0 (Nat.zero_le k) a ha ![]
        rwa [hJ.1 a ha,Fin.prod_univ_zero,mul_one] at he
      have hs := (map_sub_le_add (M (n'+10)) (d a) (Φ 0)).trans (add_le_add hd' hΦ')
      exact ((hz a ha).2 n').trans (mul_le_mul (le_abs_self _) (by linarith) (by positivity) (abs_nonneg _))
    refine operator_bound_of_unit (p := N m) ?_ v
    intro u
    rw [hJ' j a ha]
    cases j with
    | zero =>
      exact (hZb m ((Nat.add_le_add_right hm 10).trans (le_max_left _ _))).trans (budgetCap_base hZ₀ hB₀ hm)
    | succ j =>
      have hE := Expr.eval_le_cap H.toIsTameProblem HA hM ha (hzr a ha) hZ₀ hB₀ hZb hB u.1 u.2
        (Expr.solutionJet j) m (budgetLoss_positive_order hm (by omega))
        ((Expr.dataOrder_solutionJet j).trans hj)
      exact hE.trans (budgetCap_positive_order hZ₀ hB₀ hm (by omega))

end GPFilament.NashMoser

end
