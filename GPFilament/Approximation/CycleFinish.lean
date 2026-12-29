/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CycleErrors
public import GPFilament.Approximation.CycleWave
public import GPFilament.Approximation.FarSourceDerivatives

/-! # Rebuilding the inductive bounds with the new field and wave -/

@[expose] public noncomputable section

open Set Metric Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.Cycle

open PhaseKernel SymbolCalculus MotionTaylor

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem slab_add {T B C : ℝ} {m : ℕ} {a b : ℝ³ → ℝ → ℝ} (hT : 0 < T)
    (ha : ContDiffOn ℝ ∞ (uncurry a) (univ ×ˢ Icc 0 T))
    (hb : ContDiffOn ℝ ∞ (uncurry b) (univ ×ˢ Icc 0 T))
    (haB : HasSlabBound T m B a) (hbB : HasSlabBound T m C b) :
    HasSlabBound T m (B+C) (a+b) := by
  refine ⟨add_nonneg haB.1 hbB.1,fun k hk x t ht ↦ ?_⟩
  let V := (univ : Set ℝ³) ×ˢ Icc 0 T
  have hv : (x,t) ∈ V := ⟨mem_univ _,ht⟩
  change ‖iteratedFDerivWithin ℝ k (uncurry a+uncurry b) V (x,t)‖ ≤ _
  rw [iteratedFDerivWithin_add_apply ((ha.of_le (by simp : (k:ℕ∞ω) ≤ ∞)) _ hv)
    ((hb.of_le (by simp : (k:ℕ∞ω) ≤ ∞)) _ hv) (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)) hv]
  exact (norm_add_le _ _).trans (add_le_add (haB.2 k hk x t ht) (hbB.2 k hk x t ht))

theorem slab_spatial_bound {T B : ℝ} {n : ℕ} {a : ℝ³ → ℝ → ℝ} (hT : 0 < T) (hB : 0 ≤ B)
    (ha : ContDiffOn ℝ ∞ (uncurry a) (univ ×ˢ Icc 0 T))
    (h : ∀ k, 1 ≤ k → k ≤ n+1 → ∀ p ∈ (univ : Set ℝ³) ×ˢ Icc 0 T,
      ‖iteratedFDerivWithin ℝ k (uncurry a) (univ ×ˢ Icc 0 T) p‖ ≤ B) :
    ∀ j, HasSlabBound T n B (slabDeriv a j) := by
  intro j
  have he : ‖Wave.spatial j‖ ≤ 1 := by simp [Wave.spatial,Prod.norm_def]
  refine ⟨hB,fun k hk x t ht ↦ ?_⟩
  have He := FarSource.jet_congr (fun x t ht ↦ FarSource.dx_direction hT ha j x ht) k x ht
  exact He.trans_le ((FarSource.dir_jet hT he ha k x ht).trans (h (k+1) (by omega) (by omega) _ ⟨mem_univ _,ht⟩))

theorem wave_budget {ε T A G D U B₀ B₁ : ℝ} {m : ℕ} {F H a b : ℝ³ → ℝ → ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hA : 0 ≤ A) (hAe : A ≤ ε) (hG : 1 ≤ G)
    (hD : 0 ≤ D) (hSmall : D*ε^(1/4:ℝ) ≤ 1)
    (hU : G ≤ U) (hDU : 2*G*D ≤ U)
    (_hB₀ : 0 ≤ B₀) (_hB₁ : 0 ≤ B₁) (hb₀ : B₀ ≤ ε^2*G) (hb₁ : B₁ ≤ ε^2*G)
    (hWave : IsOuterWave ε T m (D*(√ε*A)) (D*(ε*√ε*A)) (D*(ε*√ε*A)) F H a b) :
    let B := D*(ε*√ε*A)
    let A' := ε^(1/4:ℝ)*A
    0 ≤ B ∧ B ≤ ε^2*U ∧ B ≤ A'*U ∧ B₀+B₁ ≤ ε^2*(2*G) ∧
      (B₀+B₁)*B ≤ ε^3*A'*U ∧ IsOuterWave ε T m A' B (ε*A'*U) F H a b := by
  intro B A'
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  have hP : 0 ≤ ε^(1/4:ℝ) := Real.rpow_nonneg hε.le _
  have hP₁ : ε^(1/4:ℝ) ≤ 1 := Real.rpow_le_one hε.le hε₁ (by norm_num)
  have hsqrt : √ε = ε^(1/4:ℝ)*ε^(1/4:ℝ) := by rw [Real.sqrt_eq_rpow,← Real.rpow_add hε]; norm_num
  have hB : 0 ≤ B := by unfold B; positivity
  have hDsmall : D ≤ U := by nlinarith only [hDU,mul_nonneg (show 0 ≤ 2*G-1 by linarith) hD]
  have hAhead : D*(√ε*A) ≤ A' := by
    rw [hsqrt]
    calc
      _ = (D*ε^(1/4:ℝ))*A' := by unfold A'; ring
      _ ≤ _ := mul_le_of_le_one_left (by unfold A'; positivity) hSmall
  have hB2 : B ≤ ε^2*U := by
    have H : ε*√ε*A ≤ ε^2 := by
      have hh := mul_le_mul hAe (Real.sqrt_le_one.mpr hε₁) (Real.sqrt_nonneg _) hε.le
      nlinarith only [mul_le_mul_of_nonneg_left hh hε.le]
    exact ((mul_le_mul_of_nonneg_left H hD).trans
      (mul_le_mul_of_nonneg_right hDsmall (sq_nonneg _))).trans_eq (by ring)
  have hS' : √ε ≤ ε^(1/4:ℝ) := by
    rw [hsqrt]
    exact mul_le_of_le_one_right hP hP₁
  have hBr : B ≤ ε*A'*D := by
    unfold B A'
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS' hε.le) hA
    exact (mul_le_mul_of_nonneg_left hh hD).trans_eq (by ring)
  have hBAr : B ≤ ε*A'*U := hBr.trans (mul_le_mul_of_nonneg_left hDsmall (by unfold A'; positivity))
  have hβ : B₀+B₁ ≤ ε^2*(2*G) := by linarith only [hb₀,hb₁]
  have hProd : (B₀+B₁)*B ≤ ε^3*A'*U := by
    calc
      _ ≤ (ε^2*(2*G))*(ε*A'*D) := mul_le_mul hβ hBr hB (by positivity)
      _ = ε^3*A'*(2*G*D) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hDU (by unfold A'; positivity)
  have hBAr' : B ≤ A'*U := by
    refine hBAr.trans ?_
    rw [mul_assoc]
    exact mul_le_of_le_one_left (mul_nonneg (mul_nonneg hP hA) (hG₀.trans hU)) hε₁
  refine ⟨hB,hB2,hBAr',hβ,hProd,⟨hWave.smooth,hWave.initial,hWave.wave,hWave.amplitude,
    CycleWave.slab_mono hWave.value le_rfl hAhead,fun j ↦
      ⟨CycleWave.slab_mono (hWave.gradient j).1 le_rfl hAhead,
        CycleWave.sobolev_mono (hWave.gradient j).2 le_rfl hAhead⟩,
    ⟨CycleWave.slab_mono hWave.rate.1 le_rfl hAhead,CycleWave.sobolev_mono hWave.rate.2 le_rfl hAhead⟩,
    hWave.size,⟨CycleWave.slab_mono hWave.size_rate.1 le_rfl hBAr,
      CycleWave.sobolev_mono hWave.size_rate.2 le_rfl hBAr⟩⟩⟩

theorem stage_base_enlarge {w : ℝ → ℝ} {L r₀ ρ₁ : ℝ} [Fact (0 < L)]
    {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,ℝ² × ℝ)}
    {b : ℝ → Background} {S : StageSetting} {m : ℕ} {G H A : ℝ} {Y : StageData}
    (hε : 0 ≤ S.ε) (hc : 0 ≤ S.c) (hA : 0 ≤ A) (hGH : G ≤ H)
    (hY : IsStageBase w L r₀ ρ₁ 𝔾 b S m G A Y) : IsStageBase w L r₀ ρ₁ 𝔾 b S m H A Y := by
  have hεp : 0 ≤ S.ε^(5/4:ℝ) := Real.rpow_nonneg hε _
  refine ⟨hY.chart,hY.start,⟨CurveStep.finite_family_mono hY.near.1 le_rfl (fun _ _ ↦ ?_),
    CurveStep.finite_family_mono hY.near.2 le_rfl (fun _ _ ↦ ?_)⟩,
    ⟨CurveStep.finite_family_mono hY.rest.1 le_rfl (fun _ _ ↦ ?_),hY.rest.2⟩,
    ⟨hY.outer.1,fun k hk hm z hz ↦ (hY.outer.2 k hk hm z hz).trans (mul_le_mul_of_nonneg_left hGH hεp)⟩,
    ⟨hY.correction.1,hY.correction.2.1,hY.correction.2.2.1,
      TubeComparison.field_mono hY.correction.2.2.2 le_rfl (mul_le_mul_of_nonneg_left hGH (sq_nonneg _))⟩⟩
  · exact mul_le_mul_of_nonneg_left hGH hεp
  · exact mul_le_mul_of_nonneg_left hGH (mul_nonneg hc hεp)
  · exact mul_le_mul_of_nonneg_left hGH (mul_nonneg hε hA)

def installWave (Y : StageData) (U : ℝ³ → ℝ → ℂ) (χ a b : ℝ³ → ℝ → ℝ) : StageData :=
  {Y with U, χ, a, b}

end GPFilament.Cycle
