/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageData
public import GPFilament.Approximation.ModulationBounds
import GPFilament.Approximation.DefectIncrementBounds
import GPFilament.Approximation.CycleWaveTime
import GPFilament.Approximation.ChartMotionRates
import GPFilament.Approximation.ChartForcingGradient

/-! # Scales and joint derivative bounds for the curve step -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.CurveStep

open ModulationTime PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

abbrev Parameter := ℝ × (Unit × ℝ)

abbrev params (T A : ℝ) : Set Parameter := Icc 0 T ×ˢ (univ ×ˢ Icc 0 A)

def tangentTime : Parameter := (1,0)

theorem params_unique {T A : ℝ} (hT : 0 < T) (hA : 0 < A) :
    UniqueDiffOn ℝ (params T A) :=
  (uniqueDiffOn_Icc hT).prod (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hA))

theorem params_convex (T A : ℝ) : Convex ℝ (params T A) :=
  (convex_Icc 0 T).prod (convex_univ.prod (convex_Icc 0 A))

theorem params_origin {T A : ℝ} (hT : 0 ≤ T) (hA : 0 ≤ A) : (0 : Parameter) ∈ params T A :=
  ⟨⟨le_rfl,hT⟩,mem_univ _,le_rfl,hA⟩

theorem finite_family_mono {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n l : ℕ} {M N : ℕ → ℝ} {K : Set P} {f : ℝ → P → E}
    (h : IsBoundedFamily n M K f) (hle : l ≤ n) (hb : ∀ i ≤ l, M i ≤ N i) :
    IsBoundedFamily l N K f :=
  ⟨h.smooth,fun i hi x hx ↦ (h.bound i (hi.trans hle) x hx).trans (hb i hi)⟩

theorem setting_mono {L T r ρ₁ G : ℝ} {N : ℕ → ℝ} {b : ℝ → Background}
    {S : StageSetting} {m n : ℕ} (h : IsStageSetting L T r ρ₁ N b m G S) (hn : n ≤ m) :
    IsStageSetting L T r ρ₁ N b n G S :=
  ⟨h.scale,h.logs,h.graph,h.small,
    finite_family_mono h.slow hn (fun _ _ ↦ le_rfl),
    finite_family_mono h.forcing.1 hn (fun _ _ ↦ le_rfl),h.forcing.2⟩

theorem family_congr {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {M : ℕ → ℝ} {K : Set P} {f g : ℝ → P → E}
    (h : IsBoundedFamily n M K f) (he : EqOn (uncurry g) (uncurry f) (univ ×ˢ K)) :
    IsBoundedFamily n M K g :=
  ⟨h.smooth.congr he,fun i hi x hx ↦ by
    rw [he.iteratedFDerivWithin i hx]
    exact h.bound i hi x hx⟩

def orderBound (N : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n+1), |N i|

theorem orderBound_nonneg (N : ℕ → ℝ) (n : ℕ) : 0 ≤ orderBound N n :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem le_orderBound (N : ℕ → ℝ) {i n : ℕ} (hi : i ≤ n) : N i ≤ orderBound N n :=
  (le_abs_self _).trans (Finset.single_le_sum (fun j _ ↦ abs_nonneg (N j))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))

theorem family_orderBound {T : ℝ} {N : ℕ → ℝ} {n : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℝ → ℝ → E}
    (hu : IsBoundedFamily n N (Icc 0 T) u) :
    JetBound n (Slab T) (uncurry u) (orderBound N n) :=
  ⟨orderBound_nonneg N n,hu.smooth,fun i hi x hx ↦ (hu.bound i hi x hx).trans (le_orderBound N hi)⟩

theorem family_rate {T : ℝ} (hT : 0 < T) {n : ℕ} {B : ℝ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℝ → ℝ → E}
    (h : JetBound (n+1) (Slab T) (uncurry u) B) :
    JetBound n (Slab T) (uncurry fun s ↦ derivWithin (u s) (Icc 0 T)) B := by
  let I : ((ℝ × ℝ) →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E (0,1)
  have hI : ‖I‖ ≤ 1 := by
    refine I.opNorm_le_bound zero_le_one fun f ↦ ?_
    change ‖f (0,1)‖ ≤ 1 * ‖f‖
    simpa only [one_mul,Prod.norm_def,norm_zero,norm_one,max_eq_right zero_le_one,mul_one] using f.le_opNorm (0,1)
  have H := ChartForcing.derivative_jet (unique hT) h
  refine (MotionTaylor.jet_clm (unique hT) H I hI).congr ?_
  intro x hx
  change derivWithin (u x.1) (Icc 0 T) x.2 = ChartMotion.parameterRate (Icc 0 T) 1 (uncurry u) x
  rw [ChartMotion.parameterRate_slice (uniqueDiffOn_Icc hT) h.smooth 1 hx]
  exact fderivWithin_derivWithin.symm

theorem curve_scales {L T r ρ₁ G : ℝ} {N : ℕ → ℝ} {b : ℝ → Background} {S : StageSetting} {m : ℕ}
    (hS : IsStageSetting L T r ρ₁ N b m G S) :
    0 < S.c ∧ S.c ≤ 1 ∧ 0 < S.ε ∧ S.ε < 1 ∧ 1 ≤ S.δ/S.ε ∧ 0 < |Real.log S.ε|⁻¹ ∧
      |Real.log S.ε|⁻¹ ∈ Icc (0:ℝ) 1 ∧ S.ε^(5/4:ℝ)*G ≤ S.ε^(1/4:ℝ) ∧
      S.ε^(1/4:ℝ) ≤ 1 ∧ S.ε^(5/4:ℝ) ≤ S.ε := by
  have he := hS.scale.1
  have he' : S.ε < 1 := hS.scale.2.1.trans_lt (by norm_num)
  have hg : 0 < G := zero_lt_one.trans_le hS.logs.1
  have hϱ : S.ε ≤ S.ϱ := by
    apply (le_of_mul_le_mul_right _ hg)
    exact hS.logs.2.2.2.2.2.2.trans (by simpa only [mul_comm] using hS.logs.2.2.2.2.2.1)
  have hδ : 1 ≤ S.δ/S.ε := (le_div_iff₀ he).mpr (by
    simp only [one_mul]
    linarith [hS.scale.2.2.2.2.1,hS.scale.2.2.2.2.2])
  have hepow : S.ε^(5/4:ℝ) = S.ε * S.ε^(1/4:ℝ) := by
    rw [show (5/4:ℝ) = 1+1/4 by norm_num,Real.rpow_add he,Real.rpow_one]
  have hPow₁ : S.ε^(1/4:ℝ) ≤ 1 := Real.rpow_le_one he.le he'.le (by norm_num)
  refine ⟨FarResidual.scale_pos he he',CycleWave.scale_le_one he he',he,he',hδ,
    inv_pos.mpr (abs_pos.mpr (Real.log_neg he he').ne),DefectIncrement.inv_log_mem he hS.scale.2.1,?_,hPow₁,?_⟩
  · rw [hepow,mul_right_comm]
    exact mul_le_of_le_one_left (Real.rpow_nonneg he.le _) hS.logs.2.2.2.2.2.2
  · rw [hepow]
    exact mul_le_of_le_one_right he.le hPow₁

end GPFilament.CurveStep
