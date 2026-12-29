/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.ChartMotionData
import GPFilament.Approximation.ChartForcingGradient
import GPFilament.Approximation.ChartMotionForced
import GPFilament.Phase.Quantitative

/-! # Phase projection into the normal plane and additivity of chart forcing -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff InnerProductSpace Matrix

namespace GPFilament.ModulationTime

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def normalGradient (lam : ℝ) (Γ : ℝ → ℝ³) (A : ℝ³ → ℝ) (s : ℝ) : ℝ³ :=
  gradient A (Γ s) - ⟪gradient A (Γ s),lam⁻¹ • deriv Γ s⟫_ℝ • (lam⁻¹ • deriv Γ s)

theorem gradient_add_of_smooth {A B : ℝ³ → ℝ} (hA : ContDiff ℝ ∞ A)
    (hB : ContDiff ℝ ∞ B) (x : ℝ³) :
    gradient (A+B) x = gradient A x + gradient B x := by
  unfold gradient
  rw [((hA.differentiable (by simp) x).hasFDerivAt.add
    (hB.differentiable (by simp) x).hasFDerivAt).fderiv,map_add]

theorem gradient_mul_of_smooth {A : ℝ³ → ℝ} (hA : ContDiff ℝ ∞ A) (d : ℝ) (x : ℝ³) :
    gradient (fun y ↦ d*A y) x = d • gradient A x := by
  unfold gradient
  change (InnerProductSpace.toDual ℝ ℝ³).symm (fderiv ℝ (d • A) x) = _
  rw [((hA.differentiable (by simp) x).hasFDerivAt.const_smul d).fderiv,map_smul]

theorem normalGradient_add {lam : ℝ} {Γ : ℝ → ℝ³} {A B : ℝ³ → ℝ}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) :
    normalGradient lam Γ (A+B) = normalGradient lam Γ A + normalGradient lam Γ B := by
  funext s
  simp only [normalGradient,gradient_add_of_smooth hA hB,inner_add_left,add_smul,Pi.add_apply]
  abel

theorem normalGradient_smooth {L lam : ℝ} {Γ : ℝ → ℝ³} {A : ℝ³ → ℝ}
    (hΓ : IsSmoothPeriodic L Γ) (hA : ContDiff ℝ ∞ A) :
    IsSmoothPeriodic L (normalGradient lam Γ A) := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ A) := hA.fderiv_right (by simp)
  let L := (InnerProductSpace.toDual ℝ ℝ³).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hG : ContDiff ℝ ∞ (gradient A) := L.contDiff.comp hD
  have hV := hG.comp hΓ.smooth
  have hT := hΓ.deriv.smooth.const_smul lam⁻¹
  exact ⟨hV.sub ((hV.inner ℝ hT).smul hT),fun s ↦ by
    simp only [normalGradient,hΓ.periodic s,hΓ.deriv.periodic s]⟩

private theorem meanPrimitive_add {L : ℝ} [Fact (0 < L)] {a b : ℝ → ℝ}
    (ha : Continuous a) (hb : Continuous b) :
    meanPrimitive L (fun s ↦ a s + b s) =
      fun s ↦ meanPrimitive L a s + meanPrimitive L b s := by
  symm
  refine ChartPrimitive.primitive_unique (L := L) (ha.add hb) (fun s ↦ ?_) ?_
  · rw [ChartPrimitive.mean_add ha hb]
    convert (ChartPrimitive.primitive_hasDerivAt (L := L) ha s).add
      (ChartPrimitive.primitive_hasDerivAt (L := L) hb s) using 1
    ring
  · rw [ChartPrimitive.mean_add (ChartPrimitive.primitive_continuous ha)
      (ChartPrimitive.primitive_continuous hb),ChartPrimitive.primitive_mean ha,
      ChartPrimitive.primitive_mean hb,add_zero]

theorem chartForcing_add {L lam 𝔞 : ℝ} [Fact (0 < L)] {b : Background} {Γ V Y : ℝ → ℝ³}
    (hb : b.IsSmooth L 𝔞) (hΓ : IsSmoothPeriodic L Γ) (hV : Continuous V) (hY : Continuous Y)
    (s : ℝ) :
    chartForcing L lam b Γ (V+Y) s = chartForcing L lam b Γ V s + chartForcing L lam b Γ Y s := by
  let a (s : ℝ) := ⟪deriv (deriv Γ) s,V s⟫_ℝ / lam
  let d (s : ℝ) := ⟪deriv (deriv Γ) s,Y s⟫_ℝ / lam
  have ha : Continuous a := (hΓ.deriv.deriv.smooth.continuous.inner hV).div_const _
  have hd : Continuous d := (hΓ.deriv.deriv.smooth.continuous.inner hY).div_const _
  have he : liftComponent L lam Γ (V+Y) =
      fun s ↦ liftComponent L lam Γ V s + liftComponent L lam Γ Y s := by
    simpa only [liftComponent,Pi.add_apply,inner_add_right,add_div,a,d] using meanPrimitive_add ha hd
  have hLift (s : ℝ) : constantSpeedLift L lam Γ (V+Y) s =
      constantSpeedLift L lam Γ V s + constantSpeedLift L lam Γ Y s := by
    simp only [constantSpeedLift,he,add_div,add_smul,Pi.add_apply]
    abel
  have hL₁ : Continuous (constantSpeedLift L lam Γ V) :=
    hV.add (((ChartPrimitive.primitive_continuous ha).div_const _).smul hΓ.deriv.smooth.continuous)
  have hL₂ : Continuous (constantSpeedLift L lam Γ Y) :=
    hY.add (((ChartPrimitive.primitive_continuous hd).div_const _).smul hΓ.deriv.smooth.continuous)
  apply Prod.ext
  · exact WithLp.ofLp_injective 2 (funext fun i ↦ by
      fin_cases i <;> simp [chartForcing,hLift,inner_add_left])
  · change circleMean L (fun x ↦ ⟪constantSpeedLift L lam Γ (V+Y) x,deriv b.c x⟫_ℝ) = _
    simp_rw [hLift,inner_add_left]
    exact ChartPrimitive.mean_add (hL₁.inner (hb.loop.framed.smooth.deriv' (n := ∞)).continuous)
      (hL₂.inner (hb.loop.framed.smooth.deriv' (n := ∞)).continuous)

theorem forcing_smooth_periodic {L lam 𝔞 : ℝ} [Fact (0 < L)] {b : Background} {Γ Y : ℝ → ℝ³}
    (hb : b.IsSmooth L 𝔞) (hΓ : IsSmoothPeriodic L Γ) (hY : IsSmoothPeriodic L Y) :
    IsSmoothPeriodic L (chartForcing L lam b Γ Y) := by
  have h := ChartMotion.lift_smooth_periodic (lam := lam) hΓ hY
  refine ⟨?_,fun s ↦ ?_⟩
  · apply ContDiff.prodMk _ contDiff_const
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp
    exact contDiff_pi.mpr fun i ↦ by
      fin_cases i
      · exact h.smooth.inner ℝ hb.loop.framed.smooth_fst
      · exact h.smooth.inner ℝ hb.loop.framed.smooth_snd
  · simp only [chartForcing,h.periodic s,hb.loop.periodic_fst s,hb.loop.periodic_snd s]

theorem forcing_periodic {L lam 𝔞 : ℝ} [Fact (0 < L)] {b : Background} {Γ Y : ℝ → ℝ³}
    (hb : b.IsSmooth L 𝔞) (hΓ : IsSmoothPeriodic L Γ) (hY : IsSmoothPeriodic L Y) :
    Periodic (chartForcing L lam b Γ Y) L :=
  (forcing_smooth_periodic hb hΓ hY).periodic

theorem positive_jets_smul {T d M : ℝ} {a : ℝ³ → ℝ → ℝ}
    (hT : 0 < T) (hd : 0 ≤ d)
    (hs : ContDiffOn ℝ ∞ (uncurry a) (univ ×ˢ Icc 0 T))
    {i : ℕ} {p : ℝ³ × ℝ} (hp : p ∈ univ ×ˢ Icc 0 T)
    (hb : ‖iteratedFDerivWithin ℝ i (uncurry a) (univ ×ˢ Icc 0 T) p‖ ≤ M) :
    ‖iteratedFDerivWithin ℝ i (uncurry fun x t ↦ d*a x t) (univ ×ˢ Icc 0 T) p‖ ≤ d*M := by
  change ‖iteratedFDerivWithin ℝ i (d • uncurry a) (univ ×ˢ Icc 0 T) p‖ ≤ _
  rw [iteratedFDerivWithin_const_smul_apply ((hs p hp).of_le (by simp))
    (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)) hp,norm_smul,Real.norm_of_nonneg hd]
  exact mul_le_mul_of_nonneg_left hb hd

theorem positive_jets_add {T A B : ℝ} {a b : ℝ³ → ℝ → ℝ}
    (hT : 0 < T) (ha : ContDiffOn ℝ ∞ (uncurry a) (univ ×ˢ Icc 0 T))
    (hb : ContDiffOn ℝ ∞ (uncurry b) (univ ×ˢ Icc 0 T))
    {i : ℕ} {p : ℝ³ × ℝ} (hp : p ∈ univ ×ˢ Icc 0 T)
    (hA : ‖iteratedFDerivWithin ℝ i (uncurry a) (univ ×ˢ Icc 0 T) p‖ ≤ A)
    (hB : ‖iteratedFDerivWithin ℝ i (uncurry b) (univ ×ˢ Icc 0 T) p‖ ≤ B) :
    ‖iteratedFDerivWithin ℝ i (uncurry (a+b)) (univ ×ˢ Icc 0 T) p‖ ≤ A+B := by
  change ‖iteratedFDerivWithin ℝ i (uncurry a + uncurry b) (univ ×ˢ Icc 0 T) p‖ ≤ _
  rw [iteratedFDerivWithin_add_apply ((ha p hp).of_le (by simp)) ((hb p hp).of_le (by simp))
    (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)) hp]
  exact (norm_add_le _ _).trans (add_le_add hA hB)

end GPFilament.ModulationTime
