/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CurveMapIncrements

/-! # The curve map and its two derivatives on the low ball -/

@[expose] public noncomputable section

open Set Filter Function BigOperators
open scoped Topology ContDiff InnerProductSpace Matrix

namespace GPFilament.CurveMap

variable {L T : ℝ} [Fact (0 < L)] {hT : 0 < T}

abbrev Data (L T : ℝ) := graphSpace L T × initialSpace L

def linearData (hT : 0 < T) : graphSpace L T →ₗ[ℝ] Data L T where
  toFun z := (graphRate hT z,initialTrace z)
  map_add' u v := by
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      change ((pathSpace.derivTime hT (u.1+v.1) : pathSpace L T StateValue) : ℝ → ℝ → StateValue) =
        ((pathSpace.derivTime hT u.1 + pathSpace.derivTime hT v.1 : pathSpace L T StateValue) : ℝ → ℝ → StateValue)
      have hd (z : pathSpace L T StateValue) :
          (pathSpace.derivTime hT z : ℝ → ℝ → StateValue) = mixedDeriv T 1 0 (z : ℝ → ℝ → StateValue) := by
        simpa only [mixedDeriv_zero_zero] using mixedDeriv_derivTime hT 0 0 z
      simp only [Submodule.coe_add,hd]
      exact mixedDeriv_add hT 1 0 u.1 v.1
    · rfl
  map_smul' a v := by
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      change (pathSpace.derivTime hT (a • v.1) : ℝ → ℝ → StateValue) =
        ((a • pathSpace.derivTime hT v.1 : pathSpace L T StateValue) : ℝ → ℝ → StateValue)
      have hd (z : pathSpace L T StateValue) :
          (pathSpace.derivTime hT z : ℝ → ℝ → StateValue) = mixedDeriv T 1 0 (z : ℝ → ℝ → StateValue) := by
        simpa only [mixedDeriv_zero_zero] using mixedDeriv_derivTime hT 0 0 z
      simp only [Submodule.coe_smul,hd]
      exact mixedDeriv_smul hT 1 0 a v.1
    · rfl

def fieldData : pathSpace L T StateValue →ₗ[ℝ] Data L T :=
  graphProject.prod 0

omit [Fact (0 < L)] in
@[simp]
theorem fieldData_norm (hL : 0 < L) (hT : 0 < T) (n : ℕ) (x : pathSpace L T StateValue) :
    dataSeminorm hL hT n (fieldData x) = graphSeminorm hL hT n (graphProject x) := by
  change graphSeminorm hL hT n (graphProject x) + circleNorm L (order n) (0 : ℝ → StateValue) = _
  rw [circleNorm_zero,add_zero]

omit [Fact (0 < L)] in
theorem linearData_bound (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : graphSpace L T,
      dataSeminorm hL hT n (linearData hT z) ≤ B * graphSeminorm hL hT (n+1) z := by
  refine ⟨(pathIndices (order n)).card + √(order n+1 : ℝ),by positivity,fun z ↦ ?_⟩
  change graphSeminorm hL hT n (graphRate hT z) +
    circleNorm L (order n) (initialTrace z : ℝ → StateValue) ≤ _
  rw [add_mul]
  exact add_le_add (graphRate_bound hL hT n z) ((initialTrace_bound hL hT n z).trans
    (mul_le_mul_of_nonneg_left ((graph_graded hL hT).mono (Nat.le_succ n) z) (Real.sqrt_nonneg _)))

namespace Setup

variable (S : Setup (L := L) hT)

local notation "N" => graphSeminorm (L := L) Fact.out hT

def residual {δ 𝔠 : ℝ} (hδ : δ ∈ Icc (0:ℝ) 1) (h𝔠 : |𝔠| ≤ S.c₀) (z : graphSpace L T) : Data L T :=
  if hz : N 0 z ≤ S.r then
    linearData hT z - fieldData (S.fieldPath 0 hδ h𝔠 (hz.trans (by linarith [S.r_pos])) Fin.elim0)
  else 0

def firstDerivative {δ 𝔠 : ℝ} (hδ : δ ∈ Icc (0:ℝ) 1) (h𝔠 : |𝔠| ≤ S.c₀) (z v : graphSpace L T) : Data L T :=
  if hz : N 0 z ≤ S.r then
    linearData hT v - fieldData (S.fieldPath 1 hδ h𝔠 (hz.trans (by linarith [S.r_pos])) ![v])
  else 0

def secondDerivative {δ 𝔠 : ℝ} (hδ : δ ∈ Icc (0:ℝ) 1) (h𝔠 : |𝔠| ≤ S.c₀) (z v w : graphSpace L T) : Data L T :=
  if hz : N 0 z ≤ S.r then
    -fieldData (S.fieldPath 2 hδ h𝔠 (hz.trans (by linarith [S.r_pos])) ![v,w])
  else 0

theorem residual_spec {δ 𝔠 : ℝ} (hδ : δ ∈ Icc (0:ℝ) 1) (h𝔠 : |𝔠| ≤ S.c₀) :
    IsCurveMap hT S.G δ 𝔠 S.r S.b (S.residual hδ h𝔠) := by
  intro z hz
  let f := S.fieldPath 0 hδ h𝔠 (hz.trans (by linarith [S.r_pos])) Fin.elim0
  have hf : (graphProject f).1 = f :=
    graphProject_eq_of_constant _ (S.fieldPath_zero_shape hδ h𝔠 _ _)
  rw [residual,dite_eq_left hz]
  have htrace (s : ℝ) :
      (((linearData hT z - fieldData f).2 : initialSpace L) : ℝ → StateValue) s =
        (z.1 : ℝ → ℝ → StateValue) s 0 := by
    change ((initialTrace z - 0 : initialSpace L) : ℝ → StateValue) s = _
    rw [sub_zero]
    rfl
  refine ⟨htrace,fun t ht ↦ ?_⟩
  rw [← unpackState_rate hT z ht,← unpackState_circleAt]
  change unpackState (circleAt (graphRate hT z).1 t) =
    S.G _ + unpackState (circleAt ((graphRate hT z).1-(graphProject f).1) t)
  rw [hf,circleAt_sub,map_sub]
  have H := S.fieldPath_circle hδ h𝔠 (hz.trans (by linarith [S.r_pos])) Fin.elim0 ht
  change circleAt f t = _ at H
  rw [H,iteratedFDeriv_zero_apply,encoded,comp_apply,comp_apply,unpackState_packState,S.decode_base δ 𝔠 z ht]
  abel

theorem derivative_spec {δ 𝔠 : ℝ} (hδ : δ ∈ Icc (0:ℝ) 1) (h𝔠 : |𝔠| ≤ S.c₀) :
    IsCurveDerivative hT S.G δ 𝔠 S.r S.b (S.firstDerivative hδ h𝔠) := by
  intro z v hz
  let f := S.fieldPath 1 hδ h𝔠 (hz.trans (by linarith [S.r_pos])) ![v]
  have hf : (graphProject f).1 = f :=
    graphProject_eq_of_constant _ (S.fieldPath_one_shape hδ h𝔠 hz ![v])
  rw [firstDerivative,dite_eq_left hz]
  have htrace (s : ℝ) :
      (((linearData hT v - fieldData f).2 : initialSpace L) : ℝ → StateValue) s =
        (v.1 : ℝ → ℝ → StateValue) s 0 := by
    change ((initialTrace v - 0 : initialSpace L) : ℝ → StateValue) s = _
    rw [sub_zero]
    rfl
  refine ⟨htrace,fun t ht ↦ ?_⟩
  rw [← unpackState_rate hT v ht,← unpackState_circleAt]
  change unpackState (circleAt (graphRate hT v).1 t) =
    _ + unpackState (circleAt ((graphRate hT v).1-(graphProject f).1) t)
  rw [hf,circleAt_sub,map_sub]
  have H := S.fieldPath_circle hδ h𝔠 (hz.trans (by linarith [S.r_pos])) ![v] ht
  change circleAt f t = _ at H
  rw [H,iteratedFDeriv_one_apply]
  change _ = _ + (_ - unpackState (fderiv ℝ S.encoded (circleAt (S.basePath δ 𝔠 z) t)
    (circleAt (directionPath hT v) t)))
  rw [S.fderiv_packState _ (S.closed_subset (S.base_closed hδ h𝔠 (hz.trans (by linarith [S.r_pos])) ht)),
    unpackState_packState,S.decode_base δ 𝔠 z ht,directionCircle_decode]
  abel

theorem firstDerivative_linear {δ 𝔠 : ℝ} (hδ : δ ∈ Icc (0:ℝ) 1) (h𝔠 : |𝔠| ≤ S.c₀)
    {z : graphSpace L T} (hz : N 0 z ≤ S.r) :
    IsLinearMap ℝ (S.firstDerivative hδ h𝔠 z) := by
  classical
  let F := S.fieldMultilinear 1 hδ h𝔠 (hz.trans (by linarith [S.r_pos]))
  let A : graphSpace L T →ₗ[ℝ] Data L T := fieldData.comp (F.toLinearMap 0 0)
  have he (v : graphSpace L T) : Function.update (0 : Fin 1 → graphSpace L T) 0 v = ![v] := by
    funext j
    fin_cases j
    simp
  have H (v : graphSpace L T) : S.firstDerivative hδ h𝔠 z v = linearData hT v - A v := by
    rw [firstDerivative,dite_eq_left hz]
    change _ = linearData hT v - fieldData (F (Function.update 0 0 v))
    simp only [he,F,fieldMultilinear,MultilinearMap.coe_mk]
  constructor
  · intro v w
    simp only [H,map_add]
    abel
  · intro a v
    simp only [H,map_smul]
    exact (smul_sub a (linearData hT v) (A v)).symm

theorem secondDerivative_linear_left {δ 𝔠 : ℝ} (hδ : δ ∈ Icc (0:ℝ) 1) (h𝔠 : |𝔠| ≤ S.c₀)
    {z : graphSpace L T} (hz : N 0 z ≤ S.r) (w : graphSpace L T) :
    IsLinearMap ℝ fun v ↦ S.secondDerivative hδ h𝔠 z v w := by
  classical
  let F := S.fieldMultilinear 2 hδ h𝔠 (hz.trans (by linarith [S.r_pos]))
  let A : graphSpace L T →ₗ[ℝ] Data L T := fieldData.comp (F.toLinearMap (![0,w]) 0)
  have he (v : graphSpace L T) : Function.update (![0,w]) 0 v = ![v,w] := by
    funext j
    fin_cases j <;> simp
  have H (v : graphSpace L T) : S.secondDerivative hδ h𝔠 z v w = -A v := by
    rw [secondDerivative,dite_eq_left hz]
    change _ = -fieldData (F (Function.update (![0,w]) 0 v))
    simp only [he,F,fieldMultilinear,MultilinearMap.coe_mk]
  constructor
  · intro v w
    simp only [H,map_add]
    abel
  · intro a v
    simp only [H,map_smul]
    exact (smul_neg a (A v)).symm

theorem secondDerivative_linear_right {δ 𝔠 : ℝ} (hδ : δ ∈ Icc (0:ℝ) 1) (h𝔠 : |𝔠| ≤ S.c₀)
    {z : graphSpace L T} (hz : N 0 z ≤ S.r) (v : graphSpace L T) :
    IsLinearMap ℝ (S.secondDerivative hδ h𝔠 z v) := by
  classical
  let F := S.fieldMultilinear 2 hδ h𝔠 (hz.trans (by linarith [S.r_pos]))
  let A : graphSpace L T →ₗ[ℝ] Data L T := fieldData.comp (F.toLinearMap (![v,0]) 1)
  have he (w : graphSpace L T) : Function.update (![v,0]) 1 w = ![v,w] := by
    funext j
    fin_cases j <;> simp
  have H (w : graphSpace L T) : S.secondDerivative hδ h𝔠 z v w = -A w := by
    rw [secondDerivative,dite_eq_left hz]
    change _ = -fieldData (F (Function.update (![v,0]) 1 w))
    simp only [he,F,fieldMultilinear,MultilinearMap.coe_mk]
  constructor
  · intro v w
    simp only [H,map_add]
    abel
  · intro a v
    simp only [H,map_smul]
    exact (smul_neg a (A v)).symm

end Setup

end GPFilament.CurveMap

end
