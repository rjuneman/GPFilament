/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftData
import GPFilament.Linear.LiftSmooth
import GPFilament.Linear.LiftTube
import GPFilament.Linear.Lift
public import GPFilament.Linear.LiftGramCoordinates
import GPFilament.Linear.MovingCalculus

/-! # Material differentiation of fields along the moving tube -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament.LiftStatic

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Set.Icc (0 : ℝ) T)

theorem material_chain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T t : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T)
    {F : ℝ³ → ℝ → E} (hF : ContDiffOn ℝ ∞ (uncurry F) (slab T))
    {X : ℝ → ℝ³} {v : ℝ³} (hX : HasDerivWithinAt X v (Icc 0 T) t) :
    derivWithin (fun τ ↦ F (X τ) τ) (Icc 0 T) t =
      derivWithin (F (X t)) (Icc 0 T) t + fderiv ℝ (F · t) (X t) v := by
  let S := slab T
  let x := X t
  let A := fderivWithin ℝ (uncurry F) S (x,t)
  have hA : HasFDerivWithinAt (uncurry F) A S (x,t) :=
    ((hF (x,t) ⟨mem_univ _,ht⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hXt : HasDerivWithinAt (fun τ ↦ (X τ,τ)) (v,1) (Icc 0 T) t :=
    hX.prodMk (hasDerivWithinAt_id _ _)
  have hx : HasDerivWithinAt (fun τ ↦ (x,τ)) (0,1) (Icc 0 T) t :=
    (hasDerivWithinAt_const _ _ _).prodMk (hasDerivWithinAt_id _ _)
  have hτ : ∀ (Z : ℝ → ℝ³), MapsTo (fun τ ↦ (Z τ,τ)) (Icc 0 T) S :=
    fun Z τ hτ ↦ ⟨mem_univ (Z τ),hτ⟩
  have hdiff := uniqueDiffOn_Icc hT t ht
  have htotal : derivWithin (fun τ ↦ F (X τ) τ) (Icc 0 T) t = A (v,1) :=
    (hA.comp_hasDerivWithinAt_of_eq t hXt (hτ X) rfl).derivWithin hdiff
  have htime : derivWithin (F x) (Icc 0 T) t = A (0,1) :=
    (hA.comp_hasDerivWithinAt_of_eq t hx (hτ fun _ ↦ x) rfl).derivWithin hdiff
  let L := (ContinuousLinearMap.id ℝ ℝ³).prod (0 : ℝ³ →L[ℝ] ℝ)
  have hL : HasFDerivAt (fun y : ℝ³ ↦ (y,t)) L x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have hsp : fderiv ℝ (F · t) x v = A (v,0) := by
    have H := hA.comp_hasFDerivAt_of_eq x hL
      (.of_forall fun y ↦ show (y,t) ∈ S from ⟨mem_univ _,ht⟩) rfl
    change HasFDerivAt (F · t) (A.comp L) x at H
    rw [H.fderiv]
    rfl
  rw [htotal,htime,hsp,show (v,(1 : ℝ)) = (0,1) + (v,0) by simp,map_add]

theorem movingDeriv_tube {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {h : ℝ³ → ℝ → ℂ} (hh : ContDiffOn ℝ ∞ (uncurry h) (slab B.T))
    (s : ℝ) {y : ℝ²} (hy : y ∈ Metric.ball 0 B.R) :
    movingDeriv B.T B.Y B.θ h (B.point t s y) t =
      derivWithin (fun τ ↦ h (B.point τ s y) τ) (Icc 0 B.T) t +
        ((fieldDivergence (B.Y · t) (B.point t s y) / 2 : ℝ) : ℂ) * h (B.point t s y) t -
        Complex.I * B.θ (B.point t s y) t * h (B.point t s y) t := by
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hT := H.toIsMovingTube.positive.2.1
  have h := material_chain hT ht hh (H.material t ht s y hy).1
  rw [h]
  unfold movingDeriv transport
  ring

theorem movingDeriv_tube_rotated {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {h : ℝ³ → ℝ → ℂ} (hh : ContDiffOn ℝ ∞ (uncurry h) (slab B.T))
    (s : ℝ) {y : ℝ²} (hy : y ∈ Metric.ball 0 B.R)
    {f : ℝ → ℂ} (hf : DifferentiableWithinAt ℝ f (Icc 0 B.T) t)
    (he : ∀ τ ∈ Icc 0 B.T, h (B.point τ s y) τ = Complex.exp (Complex.I * B.Θ s y τ) * f τ) :
    movingDeriv B.T B.Y B.θ h (B.point t s y) t =
      Complex.exp (Complex.I * B.Θ s y t) *
        (derivWithin f (Icc 0 B.T) t +
          ((fieldDivergence (B.Y · t) (B.point t s y) / 2 : ℝ) : ℂ) * f t) := by
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hT := H.toIsMovingTube.positive.2.1
  have hs : y ∈ Metric.ball (0 : ℝ²) (8 * B.d / B.ε) := by
    rw [LiftGeometry.radius_eq]
    exact Metric.ball_subset_ball (by linarith [LiftGeometry.radius_pos H.toIsMovingTube]) hy
  have hΘ : DifferentiableWithinAt ℝ (B.Θ s y) (Icc 0 B.T) t := by
    have hc : ContDiffOn ℝ ∞ (fun τ : ℝ ↦ ((s,y),τ)) (Icc 0 B.T) :=
      (contDiff_const.prodMk contDiff_id).contDiffOn
    have hc' : ContDiffWithinAt ℝ ∞ (B.Θ s y) (Icc 0 B.T) t :=
      (H.tubeSmooth.1.comp hc (fun τ hτ ↦ ⟨⟨mem_univ _,hs⟩,hτ⟩)) t ht
    exact hc'.differentiableWithinAt (by simp)
  have hΘ' := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t hΘ.hasDerivWithinAt).const_mul Complex.I
  have hprod := (hΘ'.cexp.mul hf.hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hT t ht)
  have hprod' : derivWithin (fun τ ↦ Complex.exp (Complex.I * B.Θ s y τ) * f τ) (Icc 0 B.T) t =
      (Complex.exp (Complex.I * B.Θ s y t) * (Complex.I * derivWithin (B.Θ s y) (Icc 0 B.T) t)) * f t +
        Complex.exp (Complex.I * B.Θ s y t) * derivWithin f (Icc 0 B.T) t := by
    have heq : ((fun τ ↦ Complex.exp (Complex.I * B.Θ s y τ)) * f) =
        (fun τ ↦ Complex.exp (Complex.I * B.Θ s y τ) * f τ) := rfl
    simpa only [Function.comp_apply,Complex.ofRealCLM_apply,heq] using hprod
  rw [movingDeriv_tube H hh s hy,derivWithin_congr he (he t ht),hprod',he t ht,(H.material t ht s y hy).2]
  ring

theorem movingDeriv_lift_eq {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L)
    (s : ℝ) {y : ℝ²} (hy : y ∈ Metric.ball 0 B.R)
    (hf : DifferentiableWithinAt ℝ
      (fun τ ↦ ∑ j : Fin 2, (a s j : ℂ) * LiftSize.translationCore B τ s j y)
        (Icc 0 B.T) t) :
    let f (τ : ℝ) := ∑ j : Fin 2, (a s j : ℂ) * LiftSize.translationCore B τ s j y
    movingDeriv B.T B.Y B.θ (fun x τ ↦ B.lift τ a x) (B.point t s y) t =
      Complex.exp (Complex.I * B.Θ s y t) *
        (derivWithin f (Icc 0 B.T) t +
          ((fieldDivergence (B.Y · t) (B.point t s y) / 2 : ℝ) : ℂ) * f t) := by
  intro f
  have ha' : ContDiffOn ℝ ∞ (uncurry fun s (_ : ℝ) ↦ a s) (univ ×ˢ Icc 0 B.T) :=
    (ha.comp contDiff_fst).contDiffOn
  have hc := (LiftGeometry.lift_regular H.toIsMovingTube ha' (fun _ _ ↦ hp)).2.1.1
  apply movingDeriv_tube_rotated H hc s hy hf
  intro τ hτ
  rw [((lift_tube H.toIsMovingTube hτ hp).1 s y hy).2,Fin.sum_univ_two,
    LiftSize.translation_eq_core_at H hτ s 0 hy,LiftSize.translation_eq_core_at H hτ s 1 hy]
  rw [Fin.sum_univ_two]
  ring

theorem material_velocity {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (s : ℝ) {y : ℝ²} (hy : y ∈ Metric.ball 0 B.R) :
    B.Y (B.point t s y) t =
      B.ε⁻¹ • derivWithin (B.γ s) (Icc 0 B.T) t +
        y 0 • derivWithin (B.e₁ s) (Icc 0 B.T) t +
        y 1 • derivWithin (B.e₂ s) (Icc 0 B.T) t := by
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hT := H.toIsMovingTube.positive.2.1
  have hd {f : ℝ → ℝ → ℝ³}
      (hf : f ∈ ({B.γ,B.e₁,B.e₂} : Set (ℝ → ℝ → ℝ³))) :
      DifferentiableWithinAt ℝ (f s) (Icc 0 B.T) t := by
    have hc : ContDiffOn ℝ ∞ (fun τ : ℝ ↦ (s,τ)) (Icc 0 B.T) :=
      (contDiff_const.prodMk contDiff_id).contDiffOn
    have hc' : ContDiffWithinAt ℝ ∞ (f s) (Icc 0 B.T) t :=
      ((H.frameSmooth f hf).comp hc (fun τ hτ ↦ ⟨mem_univ _,hτ⟩)) t ht
    exact hc'.differentiableWithinAt (by simp)
  have hγ := hd (f := B.γ) (by simp)
  have h₁ := hd (f := B.e₁) (by simp)
  have h₂ := hd (f := B.e₂) (by simp)
  have hp := (((hγ.hasDerivWithinAt.const_smul B.ε⁻¹).add
    (h₁.hasDerivWithinAt.const_smul (y 0))).add (h₂.hasDerivWithinAt.const_smul (y 1)))
  have hdiff := uniqueDiffOn_Icc hT t ht
  have he := (H.material t ht s y hy).1.derivWithin hdiff
  exact he.symm.trans (hp.derivWithin hdiff)

theorem material_velocity_difference {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (s : ℝ) {y z : ℝ²} (hy : y ∈ Metric.ball 0 B.R) (hz : z ∈ Metric.ball 0 B.R) :
    ‖B.Y (B.point t s y) t - B.Y (B.point t s z) t‖ ≤ 2 * K * ‖y - z‖ := by
  let v₁ := derivWithin (B.e₁ s) (Icc 0 B.T) t
  let v₂ := derivWithin (B.e₂ s) (Icc 0 B.T) t
  have hb₁ : ‖v₁‖ ≤ K := by
    simpa [v₁] using H.curveJets B.e₁ (by simp) 0 (by norm_num) 1 (by norm_num) s
  have hb₂ : ‖v₂‖ ≤ K := by
    simpa [v₂] using H.curveJets B.e₂ (by simp) 0 (by norm_num) 1 (by norm_num) s
  rw [material_velocity H s hy, material_velocity H s hz]
  change ‖(_ + y 0 • v₁ + y 1 • v₂) - (_ + z 0 • v₁ + z 1 • v₂)‖ ≤ _
  rw [show (B.ε⁻¹ • derivWithin (B.γ s) (Icc 0 B.T) t + y 0 • v₁ + y 1 • v₂) -
      (B.ε⁻¹ • derivWithin (B.γ s) (Icc 0 B.T) t + z 0 • v₁ + z 1 • v₂) =
      (y 0 - z 0) • v₁ + (y 1 - z 1) • v₂ by module]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul,Real.norm_eq_abs]
  have hcoord (i : Fin 2) : |y i - z i| ≤ ‖y - z‖ :=
    EuclideanSpace.abs_apply_le_norm (y-z) i
  exact (add_le_add (mul_le_mul (hcoord 0) hb₁ (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul (hcoord 1) hb₂ (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)

theorem material_velocity_bound {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (hd : B.d ≤ 1) (s : ℝ) {y : ℝ²} (hy : y ∈ Metric.ball 0 B.R) :
    ‖B.Y (B.point t s y) t‖ ≤ 9 * K / B.ε := by
  have he := H.scales.2.2.2.1
  have hK := (H.scales.1.trans_le H.scales.2.1).le
  have h {f : ℝ → ℝ → ℝ³}
      (hf : f ∈ ({B.γ,B.e₁,B.e₂} : Set (ℝ → ℝ → ℝ³))) :
      ‖derivWithin (f s) (Icc 0 B.T) t‖ ≤ K := by
    simpa only [iteratedDerivWithin_one,iteratedDeriv_zero] using H.curveJets f hf 0 (by decide)
      1 (by decide) s
  have h₀ := h (f := B.γ) (by simp)
  have h₁ := h (f := B.e₁) (by simp)
  have h₂ := h (f := B.e₂) (by simp)
  have hr : ‖y‖ ≤ 4 / B.ε := by
    refine (mem_ball_zero_iff.mp hy).le.trans ?_
    unfold FilamentData.R
    exact div_le_div_of_nonneg_right (by linarith only [hd]) he.le
  have hb (i : Fin 2) : ‖y i‖ ≤ 4 / B.ε := (PiLp.norm_apply_le y i).trans hr
  rw [material_velocity H s hy]
  refine ((norm_add_le ..).trans (add_le_add (norm_add_le ..) le_rfl)).trans ?_
  simp only [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr he.le)]
  have hγ := mul_le_mul_of_nonneg_left h₀ (inv_nonneg.mpr he.le)
  have hy₀ := mul_le_mul (hb 0) h₁ (norm_nonneg _) (by positivity)
  have hy₁ := mul_le_mul (hb 1) h₂ (norm_nonneg _) (by positivity)
  exact (add_le_add (add_le_add hγ hy₀) hy₁).trans_eq (by ring)

end GPFilament.LiftStatic

end
