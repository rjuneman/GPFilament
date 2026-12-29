/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CurveExistenceGauge
public import GPFilament.Curve.CurveExistenceRecoveryBounds
import GPFilament.Curve.FieldChord
import Mathlib.Algebra.Order.ToIntervalMod

/-! # Embeddedness and quantitative estimates for the recovered curve -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace Matrix Interval

namespace GPFilament.CurveExistence

open CurveMap FieldMaps FieldRecovery FieldChart FieldPoint

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {L T : ℝ} [Fact (0 < L)]

theorem graph_constant_speed {R 𝔞 α c ρ ρ₁ : ℝ} {b : ℝ → Background} {f : ℝ → ℝ → ℝ²}
    {β : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {lam : ℝ → ℝ}
    (hT : 0 < T) (hR : 0 < R) (hb : IsBackgroundPath L T R 𝔞 α c b)
    (hg : IsGraphPath L T ρ ρ₁ b f β g lam)
    (hclose : ∀ t ∈ Icc 0 T, ∀ s,
      ‖deriv (graphFamily b f g · t) s - deriv (b t).c s‖ < R⁻¹/2) :
    IsConstantSpeedFamily L T (graphFamily b f g) := by
  let γ := graphFamily b f g
  have hL : 0 < L := Fact.out
  have hs : ContDiffOn ℝ ∞ (uncurry γ) (timeSlab T) := smooth_graph hb hg hT
  have hp (t : ℝ) (ht : t ∈ Icc 0 T) : Periodic (γ · t) L := by
    have H := (hb.slice t ht).1.loop
    have G := hg.chart t ht
    let pf (i : Fin 2) : Periodic (fun s ↦ f s t i) L := fun s ↦
      congrArg (fun x : ℝ² ↦ x i) (G.graph_smooth.2 s)
    exact ((H.periodic.add (periodic_smul G.smooth.periodic
      (by simpa only [iteratedDeriv_one] using periodic_iterated H.periodic 1))).add
      (periodic_smul (pf 0) H.periodic_fst)).add (periodic_smul (pf 1) H.periodic_snd)
  have hc (t : ℝ) (ht : t ∈ Icc 0 T) (s u : ℝ) (hu : u ∈ Icc (-(L/2)) (L/2)) :
      dividedDiff (γ · t) s u ≠ 0 :=
    FieldPoint.graph_chord hR (hb.slice t ht).2 (hb.slice t ht).1.loop.framed.smooth
      (contDiff_slice hs ht) (hclose t ht) s u hu
  refine ⟨⟨hs,hp,fun t ht x hx y hy he ↦ ?_,fun t ht s ↦ ?_⟩,
    fun t ht s ↦ ((hg.chart t ht).speed s).trans (speed_eq_chart (hg.chart t ht)).symm⟩
  · let r := toIcoMod hL (-(L/2)) (y-x)
    have hr : r ∈ Icc (-(L/2)) (L/2) := by
      have H := Ico_subset_Icc_self (toIcoMod_mem_Ico hL (-(L/2)) (y-x))
      rw [show -(L/2)+L = L/2 by ring] at H
      exact H
    have hshift : γ (x+r) t = γ y t := by
      change γ (x + toIcoMod hL (-(L/2)) (y-x)) t = γ y t
      rw [← self_sub_toIcoDiv_zsmul]
      have H : x + (y - x - toIcoDiv hL (-(L/2)) (y-x) • L) =
          y - toIcoDiv hL (-(L/2)) (y-x) • L := by abel
      rw [H]
      exact (hp t ht).sub_zsmul_eq _
    have H := dividedDiff_eq (contDiff_slice hs ht) x r
    change γ x t = γ y t at he
    rw [hshift,he,sub_self] at H
    have hz : r = 0 := (smul_eq_zero.mp H).resolve_right (hc t ht x r hr)
    obtain ⟨k,hk⟩ := ((toIcoMod_eq_iff hL).mp hz).2
    have hk' : |(k : ℝ)| < 1 := by
      have hxy : |y-x| < L := abs_lt.mpr ⟨by linarith [hx.2,hy.1],by linarith [hy.2,hx.1]⟩
      rw [hk,zero_add,zsmul_eq_mul,abs_mul,abs_of_pos hL] at hxy
      exact (mul_lt_mul_iff_right₀ hL).mp (by simpa only [mul_comm L,one_mul] using hxy)
    have hk₀ : k = 0 := by
      have H : |k| < 1 := by exact_mod_cast hk'
      rw [abs_lt] at H
      omega
    simpa [hk₀,sub_eq_zero,eq_comm] using hk
  · simpa only [Field.diff_zero] using hc t ht s 0 (by constructor <;> linarith)

def recoveryFirst : RecoveryValue →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ³)) ∘L recoveryModel.symm.toContinuousLinearMap

def recoverySecond : RecoveryValue →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ³) ∘L
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ³)) ∘L recoveryModel.symm.toContinuousLinearMap

def recoveryThird : RecoveryValue →L[ℝ] ℝ³ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ³) ∘L
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ³)) ∘L recoveryModel.symm.toContinuousLinearMap

omit [Fact (0 < L)] in
theorem scaled_recovery_path_bound (hL : 0 < L) (hT : 0 < T) (m : ℕ)
    (y : pathSpace L T RecoveryValue) {α A : ℝ} (hα : 0 ≤ α)
    (hy : pathSeminorm hL hT m y ≤ A) :
    pathSeminorm hL hT m (α • mapPath recoveryThird y) ≤ α * (‖recoveryThird‖ * A) := by
  rw [map_smul_eq_mul,Real.norm_of_nonneg hα]
  apply mul_le_mul_of_nonneg_left _ hα
  exact (mapPath_bound hL hT recoveryThird m y).trans
    (mul_le_mul_of_nonneg_left hy (norm_nonneg _))

set_option maxHeartbeats 600000 in
theorem recovered_estimates (hT : 0 < T) (B : ℕ → ℝ) (hB : ∀ m, 0 ≤ B m) :
    ∃ K > 0, ∃ C : ℕ → ℝ, ∀ {α : ℝ}, 0 < α → ∀ {y : pathSpace L T RecoveryValue},
    (∀ m, pathSeminorm Fact.out hT m y ≤ B m) →
    ∀ {g : ℝ → ℝ → ℝ} {lam : ℝ → ℝ} {ξ : ℝ → ℝ → ℝ³},
    (∀ t ∈ Icc 0 T, ∀ s, (g s t,lam t-1,ξ s t) =
      α • recoveryModel.symm ((y : ℝ → ℝ → RecoveryValue) s t)) →
    ∀ t ∈ Icc 0 T,
      (∀ s, |g s t| ≤ K * α ∧ ‖deriv (ξ · t) s‖ ≤ K * α) ∧ |lam t - 1| ≤ K * α ∧
      |lam t - 1| ≤ C 0 * α ∧
      ∀ m j, circleNorm L m (fun s ↦ iteratedDerivWithin j (ξ s) (Icc 0 T) t) ≤ C (m+2*j)*α := by
  have hL : 0 < L := Fact.out
  obtain ⟨M,hM,hMb⟩ := norm_mixedDeriv_le_pathNorm (E := ℝ) hL hT
  obtain ⟨N,hN,hNb⟩ := norm_mixedDeriv_le_pathNorm (E := ℝ³) hL hT
  have hB₁ := hB 1
  have hB₂ := hB 2
  let K := 1 + M * (‖recoveryFirst‖ + ‖recoverySecond‖) * B 1 + N * ‖recoveryThird‖ * B 2
  have hK : 0 < K := by dsimp [K]; positivity
  let C (m : ℕ) := K + Real.sqrt (m+1 : ℝ) * ‖recoveryThird‖ * B m
  refine ⟨K,hK,C,?_⟩
  intro α hα y hy g lam ξ he t ht
  let Y := α • mapPath recoveryThird y
  let Y₁ := mapPath recoveryFirst y
  let Y₂ := mapPath recoverySecond y
  have e₁ (s : ℝ) : g s t = α * (Y₁ : ℝ → ℝ → ℝ) s t :=
    congrArg Prod.fst (he t ht s)
  have e₂ (s : ℝ) : lam t-1 = α * (Y₂ : ℝ → ℝ → ℝ) s t :=
    congrArg (fun x : Recovery ↦ x.2.1) (he t ht s)
  have e₃ (s u : ℝ) (hu : u ∈ Icc 0 T) : ξ s u = (Y : ℝ → ℝ → ℝ³) s u :=
    congrArg (fun x : Recovery ↦ x.2.2) (he u hu s)
  have hyA (A : RecoveryValue →L[ℝ] ℝ) (m : ℕ) :
      pathSeminorm hL hT m (mapPath A y) ≤ ‖A‖ * B m :=
    (mapPath_bound hL hT A m y).trans (mul_le_mul_of_nonneg_left (hy m) (norm_nonneg _))
  have hb (m : ℕ) : pathSeminorm hL hT m Y ≤ α * (‖recoveryThird‖ * B m) :=
    scaled_recovery_path_bound hL hT m y hα.le (hy m)
  have ha₁ : M * (‖recoveryFirst‖ * B 1) ≤ K := by
    have H₁ : 0 ≤ M * (‖recoverySecond‖ * B 1) := by positivity
    have H₂ : 0 ≤ N * (‖recoveryThird‖ * B 2) := by positivity
    dsimp [K]
    nlinarith only [H₁,H₂]
  have ha₂ : M * (‖recoverySecond‖ * B 1) ≤ K := by
    have H₁ : 0 ≤ M * (‖recoveryFirst‖ * B 1) := by positivity
    have H₂ : 0 ≤ N * (‖recoveryThird‖ * B 2) := by positivity
    dsimp [K]
    nlinarith only [H₁,H₂]
  have ha₃ : N * (‖recoveryThird‖ * B 2) ≤ K := by
    have H₁ : 0 ≤ M * (‖recoveryFirst‖ * B 1) := by positivity
    have H₂ : 0 ≤ M * (‖recoverySecond‖ * B 1) := by positivity
    dsimp [K]
    nlinarith only [H₁,H₂]
  have hb₁ (s : ℝ) : |g s t| ≤ K * α := by
    have H := hMb 0 0 Y₁ s t
    rw [← pathSeminorm_apply hL hT 1 Y₁] at H
    have H := H.trans (mul_le_mul_of_nonneg_left (hyA recoveryFirst 1) hM.le)
    simp only [mixedDeriv,iteratedDeriv_zero,iteratedDerivWithin_zero] at H
    rw [e₁,abs_mul,abs_of_pos hα]
    exact (mul_le_mul_of_nonneg_left (H.trans ha₁) hα.le).trans_eq (mul_comm _ _)
  have hb₂ : |lam t - 1| ≤ K * α := by
    have H := hMb 0 0 Y₂ 0 t
    rw [← pathSeminorm_apply hL hT 1 Y₂] at H
    have H := H.trans (mul_le_mul_of_nonneg_left (hyA recoverySecond 1) hM.le)
    simp only [mixedDeriv,iteratedDeriv_zero,iteratedDerivWithin_zero] at H
    rw [e₂ 0,abs_mul,abs_of_pos hα]
    exact (mul_le_mul_of_nonneg_left (H.trans ha₂) hα.le).trans_eq (mul_comm _ _)
  refine ⟨fun s ↦ ⟨hb₁ s,?_⟩,hb₂,hb₂.trans (mul_le_mul_of_nonneg_right ?_ hα.le),fun m j ↦ ?_⟩
  · rw [show (ξ · t) = ((Y : ℝ → ℝ → ℝ³) · t) from funext fun s ↦ e₃ s t ht]
    have H := hNb 0 1 Y s t
    rw [← pathSeminorm_apply hL hT 2 Y] at H
    have H := H.trans (mul_le_mul_of_nonneg_left (hb 2) hN.le)
    simp only [mixedDeriv,iteratedDerivWithin_zero,iteratedDeriv_one] at H
    refine H.trans ?_
    rw [show N * (α * (‖recoveryThird‖ * B 2)) = (N * (‖recoveryThird‖ * B 2)) * α from by ring]
    exact mul_le_mul_of_nonneg_right ha₃ hα.le
  · dsimp only [C]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (hB 0))
  · have ee : (fun s ↦ iteratedDerivWithin j (ξ s) (Icc 0 T) t) =
        fun s ↦ iteratedDerivWithin j ((Y : ℝ → ℝ → ℝ³) s) (Icc 0 T) t := by
      funext s
      exact iteratedDerivWithin_congr (fun u hu ↦ e₃ s u hu) ht
    rw [ee]
    let k := m+2*j
    let D := α * (‖recoveryThird‖ * B k)
    have hBk := hB k
    have hD : 0 ≤ D := by dsimp [D]; positivity
    refine (circleNorm_le_of_L2_bound (f := fun s ↦ iteratedDerivWithin j ((Y : ℝ → ℝ → ℝ³) s) (Icc 0 T) t)
      hL.le hD (fun q hq ↦ ?_)).trans ?_
    · rw [← funext (fun s ↦ mixedDeriv_commute hT j q Y s t)]
      have H := circleL2_mixedDeriv_le_pathNorm hL hT (show 2*j+q ≤ k by dsimp [k]; omega) Y ht
      rw [← pathSeminorm_apply hL hT k Y] at H
      exact H.trans (hb k)
    · have hsq : Real.sqrt (m+1 : ℝ) ≤ Real.sqrt (k+1 : ℝ) :=
        Real.sqrt_le_sqrt (by
          have H : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show m ≤ k by dsimp [k]; omega)
          linarith only [H])
      calc
        _ ≤ Real.sqrt (k+1 : ℝ) * D := mul_le_mul_of_nonneg_right hsq hD
        _ ≤ C k * α := by dsimp only [C,D]; nlinarith only [mul_nonneg hK.le hα.le]

end GPFilament.CurveExistence

end
