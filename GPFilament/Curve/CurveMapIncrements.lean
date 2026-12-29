/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CurveMapBounds

/-! # Exact increments of the graph-path field -/

@[expose] public noncomputable section

open Set Filter Function BigOperators MeasureTheory
open scoped Topology ContDiff InnerProductSpace Matrix Interval

namespace GPFilament.CurveMap

variable {L T : ℝ} [Fact (0 < L)] {hT : 0 < T}

omit [Fact (0 < L)] in
theorem circleAt_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (x y : pathSpace L T E) (t : ℝ) :
    circleAt (x-y) t = circleAt x t - circleAt y t := by
  ext s
  induction s using QuotientAddGroup.induction_on with
  | H s => simp only [sub_apply,circleAt_apply]; rfl

namespace Setup

variable (S : Setup (L := L) hT)

local notation "N" => graphSeminorm (L := L) Fact.out hT 0

def fieldMultilinear (q : ℕ) {δ 𝔠 : ℝ} (hδ : δ ∈ Icc (0:ℝ) 1) (h𝔠 : |𝔠| ≤ S.c₀)
    {z : graphSpace L T} (hz : N z ≤ 2*S.r) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin q ↦ graphSpace L T) (pathSpace L T StateValue) where
  toFun := S.fieldPath q hδ h𝔠 hz
  map_update_add' v i x y := by
    classical
    apply circleAt_ext
    intro t ht
    rw [circleAt_add]
    simp only [S.fieldPath_circle hδ h𝔠 hz _ ht]
    let A (w : graphSpace L T) := circleAt (directionPath hT w) t
    have H (w : graphSpace L T) :
        (fun j ↦ A (Function.update v i w j)) = Function.update (fun j ↦ A (v j)) i (A w) := by
      funext j
      by_cases hj : j = i
      · subst j; simp
      · simp [Function.update_of_ne hj]
    change iteratedFDeriv ℝ q S.encoded _ (fun j ↦ A (Function.update v i (x+y) j)) =
      iteratedFDeriv ℝ q S.encoded _ (fun j ↦ A (Function.update v i x j)) +
        iteratedFDeriv ℝ q S.encoded _ (fun j ↦ A (Function.update v i y j))
    simp only [H]
    have hA : A (x+y) = A x + A y := by simp only [A,map_add,circleAt_add]
    rw [hA,ContinuousMultilinearMap.map_update_add]
  map_update_smul' v i c x := by
    classical
    apply circleAt_ext
    intro t ht
    rw [circleAt_smul]
    simp only [S.fieldPath_circle hδ h𝔠 hz _ ht]
    let A (w : graphSpace L T) := circleAt (directionPath hT w) t
    have H (w : graphSpace L T) :
        (fun j ↦ A (Function.update v i w j)) = Function.update (fun j ↦ A (v j)) i (A w) := by
      funext j
      by_cases hj : j = i
      · subst j; simp
      · simp [Function.update_of_ne hj]
    change iteratedFDeriv ℝ q S.encoded _ (fun j ↦ A (Function.update v i (c • x) j)) =
      c • iteratedFDeriv ℝ q S.encoded _ (fun j ↦ A (Function.update v i x j))
    simp only [H]
    have hA : A (c • x) = c • A x := by simp only [A,map_smul,circleAt_smul]
    rw [hA,ContinuousMultilinearMap.map_update_smul]

theorem along_addend (δ 𝔠 : ℝ) (u w : graphSpace L T) (t : ℝ) :
    circleAt (S.basePath δ 𝔠 (u+w)) t - circleAt (S.basePath δ 𝔠 u) t =
      circleAt (directionPath hT w) t := by
  rw [S.base_add,circleAt_add,add_sub_cancel_left]

private theorem along_mem {δ 𝔠 : ℝ} (hδ : δ ∈ Icc (0:ℝ) 1) (h𝔠 : |𝔠| ≤ S.c₀)
    {u w : graphSpace L T} (hu : N u ≤ S.r) (hw : N (u+w) ≤ S.r)
    {t : ℝ} (ht : t ∈ Icc 0 T) (τ : ℝ) (hτ : τ ∈ Icc (0:ℝ) 1) :
    circleAt (S.basePath δ 𝔠 u) t + τ • circleAt (directionPath hT w) t ∈ S.domain := by
  have H := S.closed_subset (S.base_closed hδ h𝔠
    ((S.low_segment τ hτ u (u+w) hu hw).trans (by linarith [S.r_pos])) ht)
  rw [← S.base_segment,circleAt_add,circleAt_smul,circleAt_smul,S.base_add,circleAt_add] at H
  have E : (1-τ) • circleAt (S.basePath δ 𝔠 u) t +
      τ • (circleAt (S.basePath δ 𝔠 u) t + circleAt (directionPath hT w) t) =
      circleAt (S.basePath δ 𝔠 u) t + τ • circleAt (directionPath hT w) t := by module
  rwa [E] at H

/-- The first increment of a path derivative is the integral of the next derivative. -/
theorem first_increment {q : ℕ} {δ 𝔠 : ℝ} (hδ : δ ∈ Icc (0:ℝ) 1) (h𝔠 : |𝔠| ≤ S.c₀)
    {u w : graphSpace L T} (hu : N u ≤ S.r) (hw : N (u+w) ≤ S.r)
    (v : Fin q → graphSpace L T) {y : pathSpace L T StateValue}
    (hy : ∀ t ∈ Icc 0 T, circleAt y t =
      ∫ τ in (0:ℝ)..1, (1:ℝ) • along S.encoded (circleAt (S.basePath δ 𝔠 u) t)
        (circleAt (S.basePath δ 𝔠 (u+w)) t - circleAt (S.basePath δ 𝔠 u) t)
        (fun i ↦ circleAt (directionPath hT ((Fin.cons w v : Fin (q+1) → graphSpace L T) i)) t) τ) :
    y = S.fieldPath q hδ h𝔠 (hw.trans (by linarith [S.r_pos])) v -
      S.fieldPath q hδ h𝔠 (hu.trans (by linarith [S.r_pos])) v := by
  apply circleAt_ext
  intro t ht
  let d := circleAt (directionPath hT w) t
  let Vs (i : Fin q) := circleAt (directionPath hT (v i)) t
  have he : circleAt (S.basePath δ 𝔠 u) t + circleAt (directionPath hT w) t =
      circleAt (S.basePath δ 𝔠 (u+w)) t := by
    rw [S.base_add,circleAt_add]
  have hh : (fun i ↦ circleAt (directionPath hT ((Fin.cons w v : Fin (q+1) → graphSpace L T) i)) t) = Fin.cons d Vs := by
    funext i
    refine Fin.cases ?_ (fun _ ↦ ?_) i <;> rfl
  rw [hy t ht,circleAt_sub]
  simp only [one_smul]
  rw [S.along_addend,hh,← along_first (w := Vs) S.domain_open S.encoded_smooth
    (S.along_mem hδ h𝔠 hu hw ht)]
  simp only [along,one_smul,S.fieldPath_circle hδ h𝔠 _ _ ht]
  rw [zero_smul ℝ (circleAt (directionPath hT w) t),add_zero,he]

/-- The second increment integrates the derivative two orders higher with affine weight. -/
theorem second_increment {q : ℕ} {δ 𝔠 : ℝ} (hδ : δ ∈ Icc (0:ℝ) 1) (h𝔠 : |𝔠| ≤ S.c₀)
    {u w : graphSpace L T} (hu : N u ≤ S.r) (hw : N (u+w) ≤ S.r)
    (v : Fin q → graphSpace L T) {y : pathSpace L T StateValue}
    (hy : ∀ t ∈ Icc 0 T, circleAt y t =
      ∫ τ in (0:ℝ)..1, (1-τ) • along S.encoded (circleAt (S.basePath δ 𝔠 u) t)
        (circleAt (S.basePath δ 𝔠 (u+w)) t - circleAt (S.basePath δ 𝔠 u) t)
        (fun i ↦ circleAt (directionPath hT ((Fin.cons w (Fin.cons w v) : Fin (q+2) → graphSpace L T) i)) t) τ) :
    y = S.fieldPath q hδ h𝔠 (hw.trans (by linarith [S.r_pos])) v -
      S.fieldPath q hδ h𝔠 (hu.trans (by linarith [S.r_pos])) v -
      S.fieldPath (q+1) hδ h𝔠 (hu.trans (by linarith [S.r_pos])) (Fin.cons w v) := by
  apply circleAt_ext
  intro t ht
  let d := circleAt (directionPath hT w) t
  let Vs (i : Fin q) := circleAt (directionPath hT (v i)) t
  have he : circleAt (S.basePath δ 𝔠 u) t + circleAt (directionPath hT w) t =
      circleAt (S.basePath δ 𝔠 (u+w)) t := by
    rw [S.base_add,circleAt_add]
  have hh : (fun i ↦ circleAt (directionPath hT ((Fin.cons w v : Fin (q+1) → graphSpace L T) i)) t) = Fin.cons d Vs := by
    funext i
    refine Fin.cases ?_ (fun _ ↦ ?_) i <;> rfl
  have hh' : (fun i ↦ circleAt (directionPath hT ((Fin.cons w (Fin.cons w v) : Fin (q+2) → graphSpace L T) i)) t) =
      Fin.cons d (Fin.cons d Vs) := by
    funext i
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · rfl
    · exact congrFun hh i
  rw [hy t ht,circleAt_sub,circleAt_sub,S.along_addend,hh',
    ← along_second (w := Vs) S.domain_open S.encoded_smooth (S.along_mem hδ h𝔠 hu hw ht)]
  simp only [along,one_smul,S.fieldPath_circle hδ h𝔠 _ _ ht,hh]
  rw [zero_smul ℝ (circleAt (directionPath hT w) t),add_zero,he]

theorem constant_segment {q : ℕ} {δ 𝔠 : ℝ} (hδ : δ ∈ Icc (0:ℝ) 1) (h𝔠 : |𝔠| ≤ S.c₀)
    {u : graphSpace L T} (hu : N u ≤ S.r) (v : Fin q → graphSpace L T)
    {y : pathSpace L T StateValue}
    (hy : ∀ t ∈ Icc 0 T, circleAt y t =
      ∫ τ in (0:ℝ)..1, (1:ℝ) • along S.encoded (circleAt (S.basePath δ 𝔠 u) t)
        (circleAt (S.basePath δ 𝔠 u) t - circleAt (S.basePath δ 𝔠 u) t)
        (fun i ↦ circleAt (directionPath hT (v i)) t) τ) :
    y = S.fieldPath q hδ h𝔠 (hu.trans (by linarith [S.r_pos])) v := by
  apply circleAt_ext
  intro t ht
  simp only [hy t ht,along,sub_self,smul_zero,add_zero,sub_zero,one_smul,intervalIntegral.integral_const,
    S.fieldPath_circle hδ h𝔠 _ _ ht]

end Setup

end GPFilament.CurveMap

end
