/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftBackgroundLogModulus
public import GPFilament.Linear.LiftBackgroundSupport

/-! # The density rate beyond the support of the velocity -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament.LiftBackground

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Slab" T => Set.prod (univ : Set ℝ³) (Icc (0 : ℝ) T)

theorem velocity_zero {B : FilamentData} {K t : ℝ} (h : IsMovingTube K B)
    (hsupport : ∀ τ ∈ Icc 0 B.T, ∀ x, 13/2*B.d/B.ε ≤ B.dist τ x → B.Y x τ = 0)
    (ht : t ∈ Icc 0 B.T) {x : ℝ³}
    (hx : 13/2*B.d/B.ε < B.dist t x) :
    B.Y x t = 0 ∧ fderiv ℝ (B.Y · t) x = 0 ∧
      derivWithin (B.Y x) (Icc 0 B.T) t = 0 := by
  let S := Slab B.T
  have he : uncurry B.Y =ᶠ[𝓝[S] (x,t)] fun _ ↦ 0 := by
    filter_upwards [dist_above_local h ht hx,self_mem_nhdsWithin] with q hq hq'
    exact hsupport q.2 hq'.2 q.1 hq.le
  have hS : Tendsto (fun u : ℝ³ ↦ (u,t)) (𝓝 x) (𝓝[S] (x,t)) := by
    rw [← nhdsWithin_univ]
    exact (continuous_id.prodMk continuous_const).continuousWithinAt.tendsto_nhdsWithin
      (fun _ _ ↦ ⟨mem_univ _,ht⟩)
  have hT : Tendsto (fun u : ℝ ↦ (x,u)) (𝓝[Icc 0 B.T] t) (𝓝[S] (x,t)) :=
    (continuous_const.prodMk continuous_id).continuousWithinAt.tendsto_nhdsWithin
      (fun _ hu ↦ ⟨mem_univ _,hu⟩)
  have he₀ := hsupport t ht x hx.le
  have heS : (B.Y · t) =ᶠ[𝓝 x] fun _ ↦ 0 := hS.eventually he
  have heT : B.Y x =ᶠ[𝓝[Icc 0 B.T] t] fun _ ↦ 0 := hT.eventually he
  refine ⟨he₀,heS.fderiv_eq.trans ?_,(heT.derivWithin_eq he₀).trans ?_⟩
  · exact congrFun (fderiv_const (𝕜 := ℝ) (E := ℝ³) (0:ℝ³)) x
  · exact congrFun (derivWithin_const (Icc 0 B.T) (0:ℝ³)) t

theorem outer_density_zero_velocity {B : FilamentData} {K t : ℝ}
    (h : IsMovingTube K B) {x : ℝ³} (ht : t ∈ Icc 0 B.T)
    (hg : IsGaugeBackground K B t)
    (ho : ∀ t ∈ Icc 0 B.T, IsOuterBackground K B t) (he₁ : B.ε ≤ 1)
    (hx : 13/2 * B.d/B.ε < B.dist t x) :
    |scalarMotion B.T B.Y (logModulus B) x t| ≤ 1 ∧
      ‖fderiv ℝ (densityMotion B.T B.V B.Y B.θ · t) x‖ ≤ 2*B.ε^2 ∧
      |scalarMotion B.T B.Y (densityMotion B.T B.V B.Y B.θ) x t| ≤ 2 := by
  have hT := h.positive.2.1
  have he := h.positive.2.2.1
  have hd := h.positive.2.2.2
  let I := Icc 0 B.T
  let S := Slab B.T
  let k := densityMotion B.T B.V B.Y B.θ
  let a (x : ℝ³) (t : ℝ) := derivWithin (logModulus B x) I t
  have hR : 23/4*B.d/B.ε < 13/2*B.d/B.ε :=
    div_lt_div_of_pos_right (by linarith) he
  have hEq : uncurry k =ᶠ[𝓝[S] (x,t)] fun p ↦ 2*a p.1 p.2 := by
    filter_upwards [dist_above_local h ht hx,self_mem_nhdsWithin] with p hp hp'
    have hZ := velocity_zero h hg.support hp'.2 hp
    have hV := ((ho p.2 hp'.2).modulus p.1 ((hR.trans hp).le)).1
    change densityMotion B.T B.V B.Y B.θ p.1 p.2 = _
    rw [scalar_density_identity hT hp'.2 h.fieldSmooth hV,scalarMotion,hZ.1,map_zero,add_zero,
      fieldDivergence,hZ.2.1]
    simp [a,I]
  have hS : Tendsto (fun u : ℝ³ ↦ (u,t)) (𝓝 x) (𝓝[S] (x,t)) := by
    rw [← nhdsWithin_univ]
    exact (continuous_id.prodMk continuous_const).continuousWithinAt.tendsto_nhdsWithin
      (fun _ _ ↦ ⟨mem_univ _,ht⟩)
  have hT' : Tendsto (fun u : ℝ ↦ (x,u)) (𝓝[I] t) (𝓝[S] (x,t)) :=
    (continuous_const.prodMk continuous_id).continuousWithinAt.tendsto_nhdsWithin
      (fun _ hu ↦ ⟨mem_univ _,hu⟩)
  have hEqS : (k · t) =ᶠ[𝓝 x] fun u ↦ 2*a u t := hS.eventually hEq
  have hEqT : k x =ᶠ[𝓝[I] t] fun u ↦ 2*a x u := hT'.eventually hEq
  have hEq₀ : k x t = 2*a x t := hEq.eq_of_nhdsWithin ⟨mem_univ _,ht⟩
  have hY := (velocity_zero h hg.support ht hx).1
  obtain ⟨hV,hmod⟩ := (ho t ht).modulus x (hR.trans hx).le
  have ha₀ : |a x t| ≤ B.ε := by
    have H := hmod 0 (by decide) 1 (by decide)
    change |derivWithin (fun t ↦ Real.log ‖B.V x t‖) (Icc 0 B.T) t| ≤ B.ε
    simpa only [norm_iteratedFDeriv_zero,iteratedDerivWithin_one,Real.norm_eq_abs,
      Nat.cast_zero,Nat.one_ne_zero,ite_false,zero_add,show (17/8-1:ℕ) = 1 by decide,Nat.cast_one,Real.rpow_one] using H
  have ha₁ : ‖fderiv ℝ (a · t) x‖ ≤ B.ε^2 := by
    have H := hmod 1 (by decide) 1 (by decide)
    change ‖fderiv ℝ (fun x ↦ derivWithin (fun t ↦ Real.log ‖B.V x t‖) (Icc 0 B.T) t) x‖ ≤ _
    simpa only [norm_iteratedFDeriv_one,iteratedDerivWithin_one,
      Nat.cast_one,Nat.one_ne_zero,ite_false,show (17/8-1:ℕ) = 1 by decide,
      show (1+1:ℝ) = 2 by norm_num,Real.rpow_two] using H
  have ha₂ : |derivWithin (a x) I t| ≤ 1 := by
    have H := hmod 0 (by decide) 2 (by decide)
    change |derivWithin (fun t ↦ derivWithin (fun u ↦ Real.log ‖B.V x u‖) (Icc 0 B.T) t) (Icc 0 B.T) t| ≤ _
    simpa only [norm_iteratedFDeriv_zero,show (2:ℕ)=1+1 by rfl,iteratedDerivWithin_succ,
      iteratedDerivWithin_zero,Real.norm_eq_abs,Nat.cast_zero,zero_add,
      show (1+1:ℕ) ≠ 0 by decide,ite_false,show (17/8-(1+1):ℕ) = 0 by decide,Real.rpow_zero] using H
  have hIf := (logModulus_smooth_at ht h.fieldSmooth hV).fderivWithin_right
    (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)) (by simp : (∞:ℕ∞ω)+1 ≤ ∞) ⟨mem_univ _,ht⟩
  have hA' : ContDiffWithinAt ℝ ∞ (uncurry a) S (x,t) := by
    -- The time derivative of the logarithm is smooth on the open nonvanishing region of the slab.
    have hX : ∀ᶠ q in 𝓝[S] (x,t), B.V q.1 q.2 ≠ 0 :=
      (h.fieldSmooth (x,t) ⟨mem_univ _,ht⟩).continuousWithinAt.eventually
        (isOpen_ne.mem_nhds hV)
    have H := hIf.clm_apply (contDiffWithinAt_const (c := ((0:ℝ³),(1:ℝ))))
    refine H.congr_of_eventuallyEq_of_mem ?_ ⟨mem_univ _,ht⟩
    filter_upwards [hX,self_mem_nhdsWithin] with q hq hq'
    exact (time_fderivWithin hT hq'.2 (logModulus_smooth_at hq'.2 h.fieldSmooth hq)).symm
  refine ⟨?_,?_,?_⟩
  · rw [scalarMotion,hY,map_zero,add_zero]
    exact ha₀.trans he₁
  · rw [hEqS.fderiv_eq]
    have H := ((spatial_slice_at ht hA').differentiableAt (by simp)).hasFDerivAt.const_smul (2:ℝ)
    change HasFDerivAt (fun u ↦ 2 * a u t) _ x at H
    rw [H.fderiv,norm_smul,Real.norm_ofNat]
    exact mul_le_mul_of_nonneg_left ha₁ (by norm_num)
  · rw [scalarMotion,hY,map_zero,add_zero,hEqT.derivWithin_eq hEq₀]
    have H := ((time_slice_at hA').differentiableWithinAt (by simp)).hasDerivWithinAt.const_mul 2
    rw [H.derivWithin (uniqueDiffOn_Icc hT t ht),abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact (mul_le_mul_of_nonneg_left ha₂ (by norm_num)).trans_eq (mul_one _)

end GPFilament.LiftBackground
