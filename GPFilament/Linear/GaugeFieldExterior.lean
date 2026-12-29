/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.GaugeFieldPhase
import GPFilament.Approximation.ModulationTime
import GPFilament.Linear.TerminalTubeTimeModels

/-! # The angular rate and the estimates in the exterior region -/

@[expose] public noncomputable section

open Set Metric Function Filter ContinuousLinearMap
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.GaugeField

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Slab" T => Set.prod (univ : Set ℝ³) (Icc (0 : ℝ) T)

theorem angular_smooth {T : ℝ} {a b : ℝ³ × ℝ → ℂ} {p : ℝ³ × ℝ}
    (ha : ContDiffWithinAt ℝ ∞ a (Slab T) p) (hb : ContDiffWithinAt ℝ ∞ b (Slab T) p)
    (hn : a p ≠ 0) : ContDiffWithinAt ℝ ∞ (fun q ↦ angular (a q) (b q)) (Slab T) p := by
  unfold angular
  exact ((contDiffWithinAt_const.mul ha).inner ℝ hb).div
    ((contDiff_norm_sq ℝ).contDiffAt.comp_contDiffWithinAt p ha)
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))

theorem material_smooth_at {T : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ} {Y : ℝ³ → ℝ → ℝ³}
    (hV : ContDiffOn ℝ ∞ (uncurry V) (Slab T))
    (hY : ContDiffOn ℝ ∞ (uncurry Y) (Slab T))
    {x : ℝ³} {t : ℝ} (ht : t ∈ Icc 0 T) (hn : V x t ≠ 0) :
    ContDiffWithinAt ℝ ∞ (uncurry (materialPhase T V Y)) (Slab T) (x,t) := by
  let S := Slab T
  have hp : (x,t) ∈ S := ⟨mem_univ _,ht⟩
  have hu : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have hD := hV.fderivWithin hu (by simp : (∞:ℕ∞ω)+1 ≤ ∞)
  have hDx : ContDiffOn ℝ ∞ (fun p : ℝ³ × ℝ ↦ fderiv ℝ (V · p.2) p.1 (Y p.1 p.2)) S := by
    refine (hD.clm_apply (hY.prodMk (contDiffOn_const (c := (0:ℝ))))).congr ?_
    intro p hp
    have H := FarPhase.direction_slice uniqueDiffOn_univ (uniqueDiffOn_Icc hT) hV hp.1 hp.2 (Y p.1 p.2)
    rwa [FarPhase.directionWithin,fderivWithin_univ] at H
  have hDt := TerminalTube.timeRate_smooth hT uniqueDiffOn_univ hV
  exact angular_smooth (hV (x,t) hp) ((hDt.add hDx) (x,t) hp) hn

private def slopeLin (V : ℝ³ → ℂ) (x : ℝ³) : ℝ³ →L[ℝ] ℝ :=
  (‖V x‖^2)⁻¹ • (innerSL ℝ (Complex.I*V x)).comp (fderiv ℝ V x)

private theorem slopeLin_eq (V : ℝ³ → ℂ) (x u : ℝ³) :
    slopeLin V x u = phaseSlope V x u := by
  change (‖V x‖^2)⁻¹ * ⟪Complex.I*V x,fderiv ℝ V x u⟫_ℝ = _
  rw [phaseSlope,div_eq_inv_mul]

private theorem slopeLin_smooth {V : ℝ³ → ℂ} (hV : ContDiff ℝ ∞ V) {x : ℝ³} (hn : V x ≠ 0) :
    ContDiffAt ℝ ∞ (slopeLin V) x := by
  have hN : ContDiffAt ℝ ∞ (fun y ↦ (‖V y‖^2)⁻¹) x :=
    ((contDiff_norm_sq ℝ).comp hV).contDiffAt.inv (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))
  have hI : ContDiff ℝ ∞ (fun y ↦ innerSL ℝ (Complex.I*V y)) :=
    (innerSL ℝ).contDiff.comp (contDiff_const.mul hV)
  exact hN.smul (hI.contDiffAt.clm_comp (hV.fderiv_right (by simp)).contDiffAt)

theorem exterior_gauge_bound {K A : ℝ} {B : FilamentData} {Y : ℝ³ → ℝ → ℝ³}
    (h : IsMovingTube K B) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    (hOut : IsOuterBackground K B t)
    (hY : ContDiffOn ℝ ∞ (uncurry Y) (Slab B.T))
    (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hVel : ∀ x, ‖Y x t‖ ≤ A*B.ε⁻¹ ∧ ‖fderiv ℝ (Y · t) x‖ ≤ A)
    {x : ℝ³} (hx : 23/4*B.d/B.ε ≤ B.dist t x) :
    |materialPhase B.T B.V Y x t| ≤ K+K*A ∧
      ‖fderiv ℝ (materialPhase B.T B.V Y · t) x‖ ≤ (K+2*K*A)*B.ε := by
  have hT := h.positive.2.1
  have he := h.positive.2.2.1
  have hn := (hOut.modulus x hx).1
  have hV := ModulationTime.space_slice h.fieldSmooth ht
  have hYs := ModulationTime.space_slice hY ht
  have hSlice := slopeLin_smooth hV hn
  have hL₀ : ‖slopeLin (B.V · t) x‖ ≤ K*B.ε := by
    refine opNorm_le_bound _ (by positivity) fun u ↦ ?_
    rw [slopeLin_eq]
    simpa only [iteratedDerivWithin_zero,norm_iteratedFDeriv_zero,zero_add,pow_one] using
      hOut.slope x hx u 0 (by decide) 0 (by decide)
  have hL₁ : ‖fderiv ℝ (slopeLin (B.V · t)) x‖ ≤ K*B.ε^2 := by
    refine opNorm_le_bound _ (by positivity) fun v ↦ opNorm_le_bound _ (by positivity) fun u ↦ ?_
    let F : (ℝ³ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ u
    have H := (F.hasFDerivAt.comp x (hSlice.differentiableAt (by simp)).hasFDerivAt).fderiv
    have heq : F ∘ slopeLin (B.V · t) = fun z ↦ phaseSlope (B.V · t) z u :=
      funext fun z ↦ slopeLin_eq (B.V · t) z u
    rw [heq] at H
    change ‖(F.comp (fderiv ℝ (slopeLin (B.V · t)) x)) v‖ ≤ _
    rw [← H]
    have h₁ := hOut.slope x hx u 1 le_rfl 0 (by decide)
    simp only [iteratedDerivWithin_zero,norm_iteratedFDeriv_one] at h₁
    exact ((fderiv ℝ (fun z ↦ phaseSlope (B.V · t) z u) x).le_opNorm v).trans
      ((mul_le_mul_of_nonneg_right h₁ (norm_nonneg v)).trans_eq (by ring))
  have hRate : ‖fderiv ℝ (rate B.T B.V · t) x‖ ≤ K*B.ε := by
    refine opNorm_le_bound _ (by positivity) fun u ↦ ?_
    rw [rate_gradient hT h.fieldSmooth ht hn]
    simpa only [iteratedDerivWithin_one,norm_iteratedFDeriv_zero,zero_add,pow_one] using
      hOut.slope x hx u 0 (by decide) 1 le_rfl
  have hVel₀ := (hVel x).1
  have hVel₁ := (hVel x).2
  have hRate₀ : |rate B.T B.V x t| ≤ K := by
    unfold rate angular
    rw [abs_div,abs_of_nonneg (sq_nonneg ‖B.V x t‖)]
    exact (div_le_iff₀ (pow_pos (norm_pos_iff.mpr hn) _)).mpr (hOut.rate x hx)
  have hS (y : ℝ³) :
      materialPhase B.T B.V Y y t = rate B.T B.V y t + slopeLin (B.V · t) y (Y y t) :=
    (materialPhase_eq ..).trans (by rw [slopeLin_eq])
  have hP₀ : ‖(slopeLin (B.V · t) x) (Y x t)‖ ≤ K*A := by
    refine ((slopeLin (B.V · t) x).le_opNorm _).trans ?_
    exact (mul_le_mul hL₀ hVel₀ (norm_nonneg _) (by positivity)).trans_eq (by field_simp [he.ne'])
  refine ⟨by rw [hS]; exact (abs_add_le ..).trans (add_le_add hRate₀ hP₀),?_⟩
  have hRateSm : ContDiffWithinAt ℝ ∞ (uncurry (rate B.T B.V)) (Slab B.T) (x,t) :=
    angular_smooth (h.fieldSmooth (x,t) ⟨mem_univ _,ht⟩)
      ((TerminalTube.timeRate_smooth hT uniqueDiffOn_univ h.fieldSmooth) (x,t) ⟨mem_univ _,ht⟩) hn
  have hRateD : DifferentiableAt ℝ (rate B.T B.V · t) x := by
    have HA : ContDiffAt ℝ ∞ (fun y : ℝ³ ↦ (y,t)) x :=
      (contDiff_id.prodMk contDiff_const).contDiffAt
    exact (contDiffWithinAt_univ.mp (hRateSm.comp x HA.contDiffWithinAt
      (show MapsTo (fun y : ℝ³ ↦ (y,t)) univ (Slab B.T) from fun _ _ ↦ ⟨mem_univ _,ht⟩))).differentiableAt (by simp)
  have HD := hRateD.hasFDerivAt.add
    ((hSlice.differentiableAt (by simp)).hasFDerivAt.clm_apply
      ((hYs.differentiable (by simp)) x).hasFDerivAt)
  have hDer := HD.fderiv
  change fderiv ℝ (fun y ↦ rate B.T B.V y t + slopeLin (B.V · t) y (Y y t)) x = _ at hDer
  rw [funext hS,hDer]
  refine opNorm_le_bound _ (by positivity) fun u ↦ ?_
  simp only [add_apply,flip_apply]
  refine (norm_add_le ..).trans (add_le_add le_rfl (norm_add_le ..)) |>.trans ?_
  have h₁ := ((fderiv ℝ (rate B.T B.V · t) x).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right hRate (norm_nonneg u))
  have h₂ := ((fderiv ℝ (slopeLin (B.V · t)) x u).le_opNorm (Y x t)).trans
    (mul_le_mul (((fderiv ℝ (slopeLin (B.V · t)) x).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right hL₁ (norm_nonneg u))) hVel₀ (norm_nonneg _) (by positivity))
  have h₃ := ((slopeLin (B.V · t) x).le_opNorm _).trans
    (mul_le_mul hL₀ (((fderiv ℝ (Y · t) x).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right hVel₁ (norm_nonneg u))) (norm_nonneg _) (by positivity))
  exact (add_le_add h₁ (add_le_add h₃ h₂)).trans_eq (by field_simp [he.ne']; ring)

end GPFilament.GaugeField
