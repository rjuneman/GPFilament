/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftStaticTangentSquare
import GPFilament.Linear.LiftStaticAxial
import GPFilament.Linear.LiftStaticLiftBounds
import GPFilament.Linear.LiftStaticFlux
import GPFilament.Linear.RegionalGeometry

/-! # Weak transfer of the second axial derivative to the test field -/

@[expose] public noncomputable section

open Set Metric Function MeasureTheory
open scoped ContDiff InnerProductSpace

namespace GPFilament.LiftRate

open LiftStatic LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²

theorem horizontalDeriv_eq_along {f : Q → ℝ} (hf : ContDiff ℝ ∞ f)
    (e₁ e₂ : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) (y : ℝ²) :
    horizontalDeriv e₁ e₂ (fun s y ↦ f (s,y)) s y = along (horizontal e₁ e₂) f (s,y) := by
  let p : Q := (s,y)
  have hd := hf.differentiable (by simp) p
  have ha := hd.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s y))
  have hn := along_vertical_eq (g := fun s y ↦ f (s,y)) (p := p) (normalRotation y) hd
  change along (vertical (normalRotation y)) f p = fderiv ℝ (fun y ↦ f (s,y)) y (normalRotation y) at hn
  have he : horizontal e₁ e₂ p = (1,0)-frameConnection e₁ e₂ s • vertical (normalRotation y) p := by
    simp [horizontal,p,vertical,normalRotation_eq,Exterior.quarterTurn,Prod.smul_def,Prod.sub_def]
  unfold horizontalDeriv angularDeriv along
  change deriv (fun s ↦ f (s,y)) s-frameConnection e₁ e₂ s*fderiv ℝ (fun y ↦ f (s,y)) y (!₂[-y 1,y 0]) =
    fderiv ℝ f p (horizontal e₁ e₂ p)
  change HasDerivAt (fun u ↦ f (u,y)) (fderiv ℝ f p (1,0)) s at ha
  rw [ha.deriv,he,map_sub,map_smul,smul_eq_mul]
  change _ - _ * _ = _ - _ * along (vertical (normalRotation y)) f p
  rw [hn]
  rw [normalRotation_eq]
  rfl

/-- The horizontal derivative transfers to both factors of the chart pairing. -/
theorem weak_axial_derivative {B : FilamentData} {t R₀ : ℝ} (hL : 0 < B.L) (hR : R₀ < B.R)
    {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (hbp : Periodic b B.L)
    {W U : Q → ℂ} (hW : ContDiff ℝ ∞ W) (hU : ContDiff ℝ ∞ U)
    (hWp : ∀ y, Periodic (fun s ↦ W (s,y)) B.L) (hUp : ∀ y, Periodic (fun s ↦ U (s,y)) B.L)
    (hWs : ∀ s y, R₀ ≤ ‖y‖ → W (s,y) = 0)
    (hFrame : ContDiff ℝ ∞ (frameConnection (B.e₁ · t) (B.e₂ · t))) :
    let X := horizontal (B.e₁ · t) (B.e₂ · t)
    (∫ s in (0:ℝ)..B.L, ∫ y in ball 0 B.R, deriv b s*⟪W (s,y),U (s,y)⟫_ℝ) =
      -(∫ s in (0:ℝ)..B.L, ∫ y in ball 0 B.R, b s*⟪along X W (s,y),U (s,y)⟫_ℝ)-
      (∫ s in (0:ℝ)..B.L, ∫ y in ball 0 B.R, b s*⟪W (s,y),along X U (s,y)⟫_ℝ) := by
  intro X
  let Z (p : Q) := b p.1*⟪W p,U p⟫_ℝ
  have hZ : ContDiff ℝ ∞ Z := (hb.comp contDiff_fst).mul (hW.inner ℝ hU)
  have hP (y : ℝ²) : Periodic (fun s ↦ Z (s,y)) B.L := by
    intro s
    change b (s+B.L)*⟪W (s+B.L,y),U (s+B.L,y)⟫_ℝ = _
    have hW := hWp y s
    have hU := hUp y s
    change W (s+B.L,y) = W (s,y) at hW
    change U (s+B.L,y) = U (s,y) at hU
    rw [hbp s,hW,hU]
  have hz (s : ℝ) (y : ℝ²) (hy : R₀ ≤ ‖y‖) : Z (s,y) = 0 := by unfold Z; rw [hWs s y hy,inner_zero_left,mul_zero]
  have he := axial_integral_zero (e₁ := (B.e₁ · t)) (e₂ := (B.e₂ · t)) hL hR (f := fun s y ↦ Z (s,y)) hZ hP hz
  let F (p : Q) := deriv b p.1*⟪W p,U p⟫_ℝ
  let G (p : Q) := b p.1*⟪along X W p,U p⟫_ℝ
  let J (p : Q) := b p.1*⟪W p,along X U p⟫_ℝ
  have hd (p : Q) : along X Z p = F p+G p+J p := by
    have hb' : along X (fun p ↦ b p.1) p = deriv b p.1 := by
      have hb₀ := ((hb.differentiable (by simp) p.1).hasFDerivAt.comp p
        (ContinuousLinearMap.fst ℝ ℝ ℝ²).hasFDerivAt).fderiv
      unfold along
      change fderiv ℝ (b ∘ Prod.fst) p (X p) = _
      rw [hb₀,ContinuousLinearMap.comp_apply,← fderiv_apply_one_eq_deriv]
      rfl
    unfold Z
    change along X (fun p ↦ (b ∘ Prod.fst) p*⟪W p,U p⟫_ℝ) p = _
    rw [along_real_mul ((hb.comp contDiff_fst).differentiable (by simp) p) ((hW.inner ℝ hU).differentiable (by simp) p),
      (show along X (b ∘ Prod.fst) p = deriv b p.1 from hb'),along_inner (hW.differentiable (by simp) p) (hU.differentiable (by simp) p)]
    unfold F G J
    simp only [Function.comp_apply]
    ring
  have hX : ContDiff ℝ ∞ X := by
    have h : X = fun p ↦ axialDirection p - frameConnection (B.e₁ · t) (B.e₂ · t) p.1 • angularDirection p :=
      horizontal_eq_axial_angular B t
    rw [h]
    exact contDiff_const.sub ((hFrame.comp contDiff_fst).smul angularDirection_smooth)
  have hc (f : Q → ℂ) (hf : ContDiff ℝ ∞ f) : Continuous (along X f) :=
    (hf.continuous_fderiv (by simp)).clm_apply hX.continuous
  have hF : Continuous F := ((hb.deriv' (n := ∞)).continuous.comp continuous_fst).mul (hW.continuous.inner hU.continuous)
  have hG : Continuous G := (hb.continuous.comp continuous_fst).mul ((hc W hW).inner hU.continuous)
  have hJ : Continuous J := (hb.continuous.comp continuous_fst).mul (hW.continuous.inner (hc U hU))
  let D := ball (0:ℝ²) B.R
  have hInt (f : Q → ℝ) (hf : Continuous f) (s : ℝ) : IntegrableOn (fun y ↦ f (s,y)) D :=
    ((hf.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hOut (f : Q → ℝ) (hf : Continuous f) : IntervalIntegrable (fun s ↦ ∫ y in D, f (s,y)) volume 0 B.L :=
    Regional.intervalIntegrable_nested measurableSet_ball ((hf.continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_closedBall _ _))).mono_set
        (prod_mono (by rw [uIoc_of_le hL.le]; exact Ioc_subset_Icc_self) ball_subset_closedBall))
  have h3 (s : ℝ) : (∫ y in D, horizontalDeriv (B.e₁ · t) (B.e₂ · t) (fun s y ↦ Z (s,y)) s y) =
      (∫ y in D, F (s,y))+(∫ y in D, G (s,y))+(∫ y in D, J (s,y)) := by
    have hsec : (∫ y in D, horizontalDeriv (B.e₁ · t) (B.e₂ · t) (fun s y ↦ Z (s,y)) s y) =
        ∫ y in D, F (s,y)+G (s,y)+J (s,y) := by
      apply setIntegral_congr_fun measurableSet_ball
      intro y _
      exact (horizontalDeriv_eq_along hZ (B.e₁ · t) (B.e₂ · t) s y).trans (hd (s,y))
    rw [hsec]
    exact (integral_add ((hInt F hF s).add (hInt G hG s)) (hInt J hJ s)).trans
      (congrArg (fun z ↦ z+(∫ y in D, J (s,y))) (integral_add (hInt F hF s) (hInt G hG s)))
  have h4 := intervalIntegral.integral_congr (a := 0) (b := B.L) (μ := volume) (fun s _ ↦ h3 s)
  change (∫ s in (0:ℝ)..B.L, ∫ y in D, horizontalDeriv (B.e₁ · t) (B.e₂ · t) (fun s y ↦ Z (s,y)) s y) = 0 at he
  rw [h4] at he
  rw [intervalIntegral.integral_add ((hOut F hF).add (hOut G hG)) (hOut J hJ),
    intervalIntegral.integral_add (hOut F hF) (hOut G hG)] at he
  change (∫ s in (0:ℝ)..B.L, ∫ y in D, F (s,y)) = -_ - _
  linarith only [he]

end GPFilament.LiftRate

end
