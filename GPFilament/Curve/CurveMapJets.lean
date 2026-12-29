/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CurveMap
public import GPFilament.NashMoser.Jets

/-! # Higher tame derivatives of the curve map -/

@[expose] public noncomputable section

open Set BigOperators
open scoped ContDiff InnerProductSpace Matrix Interval

namespace GPFilament.CurveMap

variable {L T : ℝ} [Fact (0 < L)] {hT : 0 < T}

local notation "N" => graphSeminorm (L := L) Fact.out hT
local notation "M" => dataSeminorm (L := L) Fact.out hT

private def linearJet (hT : 0 < T) : NashMoser.JetSeq (graphSpace L T) (Data L T)
  | 0, u => MultilinearMap.constOfIsEmpty (RingHom.id ℝ) (fun _ : Fin 0 ↦ graphSpace L T)
      (linearData hT u)
  | 1, _ => MultilinearMap.ofSubsingleton (RingHom.id ℝ) (graphSpace L T) (Data L T)
      (0 : Fin 1) (linearData hT)
  | _ + 2, _ => 0

omit [Fact (0 < L)] in
private theorem linearJet_remainder (j : ℕ) (u h : graphSpace L T) (v : Fin j → graphSpace L T) :
    linearJet hT j (u+h) v - linearJet hT j u v -
      linearJet hT (j+1) u (Fin.cons h v) = 0 := by
  cases j with
  | zero =>
    change linearData hT (u+h) - linearData hT u - linearData hT h = 0
    rw [map_add]
    exact sub_eq_zero.mpr (add_sub_cancel_left (linearData hT u) (linearData hT h))
  | succ j =>
    cases j with
    | zero =>
      change linearData hT (v 0) - linearData hT (v 0) - 0 = 0
      rw [sub_self (linearData hT (v 0))]
      exact sub_self (0 : Data L T)
    | succ j =>
      change (0 : Data L T) - 0 - 0 = 0
      rw [sub_self (0 : Data L T)]
      exact sub_self (0 : Data L T)

set_option maxHeartbeats 600000 in
private theorem linearJet_bound (n : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hLin : ∀ u, M n (linearData hT u) ≤ C * N (n+1) u)
    (j : ℕ) {B : ℝ} (u : graphSpace L T) (hu : N (n+1) u ≤ B)
    (v : Fin j → graphSpace L T) :
    M n (linearJet hT j u v) ≤ C * (1+B) * ∏ i, N (n+1) (v i) := by
  have hB := (apply_nonneg (N (n+1)) u).trans hu
  cases j with
  | zero =>
    rw [Fin.prod_univ_zero, mul_one]
    exact (hLin u).trans (mul_le_mul_of_nonneg_left (by linarith) hC)
  | succ j =>
    cases j with
    | zero =>
      rw [Fin.prod_univ_one]
      calc
        _ ≤ C * N (n+1) (v 0) := hLin (v 0)
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (by
            have h := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 1+B by linarith) hC
            rwa [mul_one] at h)
          (apply_nonneg _ _)
    | succ j =>
      change M n 0 ≤ _
      have hzero : M n 0 = 0 := (M n).toAddGroupSeminorm.map_zero'
      rw [hzero]
      exact mul_nonneg (mul_nonneg hC (by linarith)) (Finset.prod_nonneg fun _ _ ↦ apply_nonneg _ _)

namespace Setup

variable (S : Setup (L := L) hT)

private def jetField {δ 𝔠 : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) (h𝔠 : |𝔠| ≤ S.c₀) :
    NashMoser.JetSeq (graphSpace L T) (pathSpace L T StateValue) :=
  fun j u ↦ if hu : N 0 u ≤ S.r then
    S.fieldMultilinear j hδ h𝔠 (hu.trans (by linarith [S.r_pos]))
  else 0

private theorem jetField_apply {δ 𝔠 : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) (h𝔠 : |𝔠| ≤ S.c₀)
    {u : graphSpace L T} (hu : N 0 u ≤ S.r) {j : ℕ} (v : Fin j → graphSpace L T) :
    S.jetField hδ h𝔠 j u v = S.fieldPath j hδ h𝔠 (hu.trans (by linarith [S.r_pos])) v := by
  rw [jetField, dite_eq_left hu]
  rfl

private def jets {δ 𝔠 : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) (h𝔠 : |𝔠| ≤ S.c₀) :
    NashMoser.JetSeq (graphSpace L T) (Data L T) :=
  fun j u ↦
    (@MultilinearMap.instSub ℝ ℝ _ _ (RingHom.id ℝ) (Fin j) (fun _ ↦ graphSpace L T)
      (Data L T) (fun _ ↦ inferInstance) inferInstance (fun _ ↦ inferInstance) inferInstance).sub
        (linearJet hT j u) (fieldData.compMultilinearMap (S.jetField hδ h𝔠 j u))

private theorem jets_apply {δ 𝔠 : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) (h𝔠 : |𝔠| ≤ S.c₀)
    (j : ℕ) (u : graphSpace L T) (v : Fin j → graphSpace L T) :
    S.jets hδ h𝔠 j u v = linearJet hT j u v - fieldData (S.jetField hδ h𝔠 j u v) := rfl

/-- Use the next-grade sizes of the directions as the scales in the segment estimate. -/
private theorem segment_product_bound {q : ℕ} (n : ℕ) {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) :
    ∃ C ≥ 0, ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ S.c₀ →
      ∀ u z : graphSpace L T, N 0 u ≤ S.r → N 0 z ≤ S.r → ∀ B,
      N (n+1) u ≤ B → N (n+1) z ≤ B →
      ∀ v : Fin q → graphSpace L T, ∃ y : pathSpace L T StateValue,
        (∀ t ∈ Icc 0 T, circleAt y t =
          ∫ τ in (0:ℝ)..1, w τ • along S.encoded (circleAt (S.basePath δ 𝔠 u) t)
            (circleAt (S.basePath δ 𝔠 z) t - circleAt (S.basePath δ 𝔠 u) t)
            (fun i ↦ circleAt (directionPath hT (v i)) t) τ) ∧
        M n (fieldData y) ≤ C * (1+2*B+q) * ∏ i, N (n+1) (v i) := by
  obtain ⟨C,hC,H⟩ := S.segment_scaled (q := q) n hw
  refine ⟨C,hC,?_⟩
  intro δ hδ 𝔠 h𝔠 u z hu hz B huB hzB v
  obtain ⟨y,hy,hyb⟩ := H δ hδ 𝔠 h𝔠 u z hu hz v (fun i ↦ N (n+1) (v i))
    (fun i ↦ (graph_graded Fact.out hT).mono (by omega) (v i))
  refine ⟨y,hy,?_⟩
  rw [fieldData_norm]
  have hsum : (∑ i : Fin q, (N (n+1) (v i))⁻¹ * N (n+1) (v i)) ≤ q := by
    calc
      _ ≤ ∑ _i : Fin q, (1 : ℝ) := Finset.sum_le_sum (fun _ _ ↦ inv_mul_le_one)
      _ = q := by simp
  refine hyb.trans ?_
  have hp : 0 ≤ ∏ i, N (n+1) (v i) := Finset.prod_nonneg fun _ _ ↦ apply_nonneg _ _
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (show 1 + N (n+1) u + N (n+1) z +
      ∑ i, (N (n+1) (v i))⁻¹ * N (n+1) (v i) ≤ 1+2*B+q by linarith) hC) hp
  simpa only [mul_assoc, mul_left_comm, mul_comm] using h

set_option maxHeartbeats 1200000 in
private theorem higherTameJets :
    ∃ K : ℕ → ℕ → ℝ → ℝ, ∀ δ (hδ : δ ∈ Icc (0 : ℝ) 1) 𝔠 (h𝔠 : |𝔠| ≤ S.c₀),
      NashMoser.HasHigherTameJets K S.r N M
        (S.residual hδ h𝔠) (S.firstDerivative hδ h𝔠) (S.secondDerivative hδ h𝔠) (S.jets hδ h𝔠) := by
  choose L₀ hL₀ hLinear using fun n ↦ linearData_bound (L := L) Fact.out hT n
  choose C hC hValue using fun n j ↦ S.segment_product_bound (q := j) n
    (show ContDiff ℝ ∞ (fun _ : ℝ ↦ (1 : ℝ)) from contDiff_const)
  choose D hD hRem using fun n j ↦ S.segment_product_bound (q := j+2) n
    (show ContDiff ℝ ∞ (fun τ : ℝ ↦ 1-τ) from contDiff_const.sub contDiff_id)
  let K (n j : ℕ) (B : ℝ) :=
    L₀ n*(1+B) + C n j*(1+2*B+j) + D n j*(1+2*B+(j+2:ℕ))
  refine ⟨K, fun δ hδ 𝔠 h𝔠 ↦ ⟨?_,?_,?_,?_,?_⟩⟩
  · intro u hu
    rw [S.jets_apply, S.jetField_apply hδ h𝔠 hu, residual, dite_eq_left hu]
    rw [show (![] : Fin 0 → graphSpace L T) = Fin.elim0 from Subsingleton.elim _ _]
    rfl
  · intro u v hu
    rw [S.jets_apply, S.jetField_apply hδ h𝔠 hu, firstDerivative, dite_eq_left hu]
    rfl
  · intro u v w hu
    rw [S.jets_apply, S.jetField_apply hδ h𝔠 hu, secondDerivative, dite_eq_left hu]
    exact zero_sub _
  · intro n j B u hu huB v
    obtain ⟨y,hy,hyb⟩ := hValue n j δ hδ 𝔠 h𝔠 u u hu hu B huB huB v
    have he := S.constant_segment hδ h𝔠 hu v hy
    rw [S.jets_apply, S.jetField_apply hδ h𝔠 hu, ← he]
    refine (map_sub_le_add (M n).toAddGroupSeminorm (linearJet hT j u v) (fieldData y)).trans ?_
    refine (add_le_add (linearJet_bound n (hL₀ n) (hLinear n) j u huB v) hyb).trans ?_
    rw [← add_mul]
    have hB := (apply_nonneg (N (n+1)) u).trans huB
    have hD₀ : 0 ≤ D n j * (1+2*B+(j+2:ℕ)) := mul_nonneg (hD n j) (by positivity)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD₀)
      (Finset.prod_nonneg fun _ _ ↦ apply_nonneg _ _)
  · intro n j B u h hu huh huB huhB v
    obtain ⟨y,hy,hyb⟩ := hRem n j δ hδ 𝔠 h𝔠 u (u+h) hu huh B huB huhB
      (Fin.cons h (Fin.cons h v))
    have he := S.second_increment hδ h𝔠 hu huh v hy
    have he' : y = S.jetField hδ h𝔠 j (u+h) v - S.jetField hδ h𝔠 j u v -
        S.jetField hδ h𝔠 (j+1) u (Fin.cons h v) := by
      rwa [S.jetField_apply hδ h𝔠 huh, S.jetField_apply hδ h𝔠 hu, S.jetField_apply hδ h𝔠 hu]
    have hEq : S.jets hδ h𝔠 j (u+h) v - S.jets hδ h𝔠 j u v -
        S.jets hδ h𝔠 (j+1) u (Fin.cons h v) = -fieldData y := by
      calc
        _ = (linearJet hT j (u+h) v - linearJet hT j u v -
            linearJet hT (j+1) u (Fin.cons h v)) - fieldData y := by
          rw [he', S.jets_apply, S.jets_apply, S.jets_apply, map_sub, map_sub]
          abel
        _ = _ := by
          rw [linearJet_remainder]
          exact zero_sub (fieldData y)
    have hneg : M n (-fieldData y) = M n (fieldData y) :=
      (M n).toAddGroupSeminorm.neg' (fieldData y)
    rw [hEq, hneg]
    simp only [Fin.prod_univ_succ (n := j+1), Fin.prod_univ_succ (n := j),
      Fin.cons_zero, Fin.cons_succ] at hyb
    refine hyb.trans ?_
    have hB := (apply_nonneg (N (n+1)) u).trans huB
    have hLC : 0 ≤ L₀ n*(1+B) + C n j*(1+2*B+j) :=
      add_nonneg (mul_nonneg (hL₀ n) (by positivity)) (mul_nonneg (hC n j) (by positivity))
    have hKD : D n j * (1+2*B+(j+2:ℕ)) ≤ K n j B :=
      le_add_of_nonneg_left hLC
    calc
      _ = (D n j * (1+2*B+(j+2:ℕ))) * N (n+1) h ^ 2 * ∏ i, N (n+1) (v i) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hKD (sq_nonneg _))
        (Finset.prod_nonneg fun _ _ ↦ apply_nonneg _ _)

end Setup
end GPFilament.CurveMap

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- C15 for all orders: the curve map has derivatives of every order on a ball in the lowest grade, with bounds that do not depend on `ε`. -/
theorem curve_map_jets {L T R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T) {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T R 𝔞 δ 𝔠 b) :
    ∃ M : ℕ → Seminorm ℝ (graphSpace L T × initialSpace L), IsDataSeminorm Fact.out hT M ∧
      NashMoser.IsGraded (graphSeminorm (L := L) Fact.out hT) ∧ NashMoser.IsGradedComplete (graphSeminorm (L := L) Fact.out hT) ∧
      NashMoser.IsGraded (X := graphSpace L T × initialSpace L) M ∧
      ∃ r > 0, r ≤ 1 ∧ ∃ (C : ℕ → ℝ) (K : ℕ → ℕ → ℝ → ℝ), ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → ∃ Φ D Q A,
        NashMoser.IsTameMap (Y := graphSpace L T × initialSpace L) C r (graphSeminorm (L := L) Fact.out hT) M Φ D Q ∧
          NashMoser.HasHigherTameJets (Y := graphSpace L T × initialSpace L) K r (graphSeminorm (L := L) Fact.out hT) M Φ D Q A ∧
          IsCurveMap hT 𝔾 δ 𝔠 r b Φ ∧ IsCurveDerivative hT 𝔾 δ 𝔠 r b D := by
  refine ⟨CurveMap.dataSeminorm Fact.out hT, CurveMap.dataSeminorm_spec Fact.out hT,
    CurveMap.graph_graded Fact.out hT, CurveMap.graph_complete Fact.out hT,
    CurveMap.data_graded Fact.out hT, ?_⟩
  by_cases hc : 0 ≤ c₀
  · obtain ⟨r,hr,hr₁,hs⟩ := CurveMap.graph_small (L := L) Fact.out hT h𝔾.pos.1
    let S : CurveMap.Setup (L := L) hT := ⟨R,ρ,ρ₁,𝔞,c₀,U,𝔾,h𝔾,b,hb,hc,r,hr,hr₁,hs⟩
    obtain ⟨C,hC⟩ := S.tame
    obtain ⟨K,hK⟩ := S.higherTameJets
    exact ⟨r,hr,hr₁,C,K,fun δ hδ 𝔠 h𝔠 ↦ ⟨S.residual hδ h𝔠,S.firstDerivative hδ h𝔠,
      S.secondDerivative hδ h𝔠,S.jets hδ h𝔠,hC δ hδ 𝔠 h𝔠,hK δ hδ 𝔠 h𝔠,
      S.residual_spec hδ h𝔠,S.derivative_spec hδ h𝔠⟩⟩
  · exact ⟨1,zero_lt_one,le_rfl,fun _ ↦ 1,fun _ _ _ ↦ 1,
      fun _ _ 𝔠 h𝔠 ↦ (hc ((abs_nonneg 𝔠).trans h𝔠)).elim⟩

end GPFilament

end
