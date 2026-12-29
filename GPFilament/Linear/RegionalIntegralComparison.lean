/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.RegionalIntegratedWeights
public import GPFilament.Linear.RegionalPointDensity
public import GPFilament.Linear.RegionalFormBounds

/-! # Integration of the comparison between the moving and reference forms -/

@[expose] public noncomputable section

open MeasureTheory Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament.Regional

open DiscCoercivity

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
variable {w : ℝ → ℝ} {K : ℝ} {B : FilamentData} {t : ℝ}

set_option maxHeartbeats 1000000 in
theorem integrated_tube_error (hw : IsVortexProfile w) (K : ℝ) :
    ∃ C > 0, ∀ {B : FilamentData} {t : ℝ}, IsStaticBackground w K B t →
      B.ε^(3/4:ℝ) ≤ 1/2 → B.ε^(7/8:ℝ) ≤ B.ε^(3/4:ℝ) → B.ε ≤ B.ε^(3/4:ℝ) →
      C*B.ε^(7/8:ℝ) ≤ 1 →
      ∀ {h : ℝ³ → ℂ}, IsSobolevSmooth h → ∀ {τ : ℝ}, 0 < τ → τ ≤ 1 →
        let z := B.reduced t w h
        let I (f : ℝ → ℝ² → ℝ) := lam B t*(∫ s in (0:ℝ)..B.L, ∫ y in ball 0 B.R, f s y)
        |tubePart B t h-discPart B t w h| ≤
          C*B.ε^(3/4:ℝ)*I (fun s ↦ coreErrorDensity B (z s)) +
          (C*(B.d+B.ε^(3/4:ℝ))+6*τ)*I (fun s ↦ phaseErrorDensity w (z s)) +
          2*C*B.ε^(7/8:ℝ)*B.longForm t h +
          C*B.c*I (fun s ↦ defectPotentialDensity w (z s)) +
          (C/τ)*B.c^2*I (fun s y ↦ ‖h (B.point t s y)‖^2) := by
  obtain ⟨C,hC,hLocal⟩ := tube_point_error hw K
  obtain ⟨a,ha,hA⟩ := lower_V_off_core hw
  refine ⟨C,hC,?_⟩
  intro B t H hε hpow hpow' hc h hh τ hτ hτ₁ z I
  let S := ball (0:ℝ²) B.R
  let W := Icc 0 B.L ×ˢ closedBall (0:ℝ²) B.R
  let G (p : ℝ × ℝ²) :=
    jac B t p * splitDensity B t h (B.point t p.1 p.2) - longDensity B t h p
  let Ref (s : ℝ) (y : ℝ²) := referenceDensity B w (z s) y
  let A (s : ℝ) (y : ℝ²) := coreErrorDensity B (z s) y
  let P (s : ℝ) (y : ℝ²) := phaseErrorDensity w (z s) y
  let L := tangentialDensity B t h
  let Vp (s : ℝ) (y : ℝ²) := defectPotentialDensity w (z s) y
  let M (s : ℝ) (y : ℝ²) := ‖h (B.point t s y)‖^2
  let c₁ := C*B.ε^(3/4:ℝ)
  let c₂ := C*(B.d+B.ε^(3/4:ℝ))+6*τ
  let c₃ := C*B.ε^(7/8:ℝ)
  let c₄ := C*B.c
  let c₅ := C/τ*B.c^2
  let E (s : ℝ) (y : ℝ²) := c₁*A s y+c₂*P s y+c₃*L s y+c₄*Vp s y+c₅*M s y
  have hR := (scales H).2.2.2.1
  have hRR : B.R < radius B := by rw [(scales H).2.2.2.2.1]; linarith
  have hlam := H.tube.framed.pos
  have hL₀ := H.scales.1.le
  have hV := hA H hε
  have hsplit : Continuous (splitDensity B t h) :=
    (((continuous_const.sub (aSpace_smooth H).continuous).mul (raw_continuous H hh.1)).add
      (cutPhase_continuous H ha hV hh.1)).sub (cutFlux_continuous H ha hV hh.1)
  have hJ := Exterior.tubeJacobian_continuous H.tube.framed
  have hGc : ContinuousOn G W := (hJ.continuousOn.mul
    (hsplit.comp (point_smooth H).continuous).continuousOn).sub
      ((longDensity_continuousOn H ha hV hh.1).mono (fun p hp ↦
        ⟨mem_univ _,mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hp.2).trans_lt hRR)⟩))
  obtain ⟨hRef,hr,hRefI⟩ := reference_family_integrable H hw hε hh.1
  obtain ⟨hEM,hA',hP',hVp'⟩ := error_weights_integrable hw H hε hh.1
  obtain ⟨hLs,hLi,hLb⟩ := tube_tangential_mass H ha hV hh
  have hMc : Continuous (fun p : ℝ × ℝ² ↦ M p.1 p.2) :=
    (hh.1.continuous.comp (point_smooth H).continuous).norm.pow 2
  have hM₀ : IntervalIntegrable (fun s ↦ ∫ y in S, M s y) volume 0 B.L :=
    intervalIntegrable_closed_discs hL₀ hMc.continuousOn
  have hMs (s : ℝ) : IntegrableOn (M s) S :=
    continuous_integrable_ball ((hh.1.continuous.comp
      ((point_smooth H).continuous.comp (continuous_const.prodMk continuous_id))).norm.pow 2) _
  have hGi : IntervalIntegrable (fun s ↦ ∫ y in S, G (s,y)) volume 0 B.L :=
    intervalIntegrable_closed_discs hL₀ hGc
  have hE (s : ℝ) (hs : s ∈ Icc 0 B.L) :
      IntegrableOn (E s) S := by
    obtain ⟨hA,hP,hVp⟩ := hEM s hs
    exact ((((hA.const_mul c₁).add (hP.const_mul c₂)).add ((hLs s hs).const_mul c₃)).add
      (hVp.const_mul c₄)).add ((hMs s).const_mul c₅)
  have hEs (s : ℝ) (hs : s ∈ Icc 0 B.L) :
      (∫ y in S, E s y) = c₁*(∫ y in S, A s y)+c₂*(∫ y in S, P s y)+
        c₃*(∫ y in S, L s y)+c₄*(∫ y in S, Vp s y)+c₅*(∫ y in S, M s y) := by
    obtain ⟨hA,hP,hVp⟩ := hEM s hs
    have h₁ : IntegrableOn (fun y ↦ c₁*A s y) S := hA.const_mul c₁
    have h₂ : IntegrableOn (fun y ↦ c₂*P s y) S := hP.const_mul c₂
    have h₃ : IntegrableOn (fun y ↦ c₃*L s y) S := (hLs s hs).const_mul c₃
    have h₄ : IntegrableOn (fun y ↦ c₄*Vp s y) S := hVp.const_mul c₄
    have h₅ : IntegrableOn (fun y ↦ c₅*M s y) S := (hMs s).const_mul c₅
    have h₁₂ : IntegrableOn (fun y ↦ c₁*A s y+c₂*P s y) S := h₁.add h₂
    have h₁₂₃ : IntegrableOn (fun y ↦ c₁*A s y+c₂*P s y+c₃*L s y) S := h₁₂.add h₃
    have h₁₂₃₄ : IntegrableOn (fun y ↦ c₁*A s y+c₂*P s y+c₃*L s y+c₄*Vp s y) S := h₁₂₃.add h₄
    unfold E
    rw [integral_add h₁₂₃₄ h₅,integral_add h₁₂₃ h₄,integral_add h₁₂ h₃,integral_add h₁ h₂]
    simp only [integral_const_mul]
  have hFs (s : ℝ) (hs : s ∈ Icc 0 B.L) :
      |(∫ y in S, G (s,y))-lam B t*(∫ y in S, Ref s y)| ≤ lam B t*(∫ y in S, E s y) := by
    have hg := slice_closed_integrable hs hGc
    have hRef' : IntegrableOn (Ref s) S := hRef s
    rw [← integral_const_mul,← integral_sub hg (hRef'.const_mul _),← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (setIntegral_mono_on (hg.sub (hRef'.const_mul _)).abs
      ((hE s hs).const_mul _) measurableSet_ball (fun y hy ↦ ?_))
    change |G (s,y)-lam B t*Ref s y| ≤ lam B t*E s y
    have hy' := (mem_ball_zero_iff.mp hy)
    dsimp only [G]
    rw [tube_density_eq H h s (hy'.trans hRR),← mul_sub,abs_mul,abs_of_pos hlam]
    exact mul_le_mul_of_nonneg_left (hLocal H hε hpow hpow' hc hh.1 hτ hτ₁ s hy') hlam.le
  have hEq : tubePart B t h-discPart B t w h =
      ∫ s in (0:ℝ)..B.L, (∫ y in S, G (s,y))-lam B t*(∫ y in S, Ref s y) := by
    rw [intervalIntegral.integral_sub hGi (hRefI.const_mul _),intervalIntegral.integral_const_mul]
    unfold tubePart discPart
    congr 2
    exact intervalIntegral.integral_congr (fun s _ ↦ (hr s).symm)
  rw [hEq]
  have hAi := hA'.const_mul c₁
  have hPi := hP'.const_mul c₂
  have hTi := hLi.const_mul c₃
  have hVi := hVp'.const_mul c₄
  have hM' := hM₀.const_mul c₅
  have hEi := (((hAi.add hPi).add hTi).add hVi).add hM'
  have hF := intervalIntegral.integral_mono_on hL₀
    (hGi.sub (hRefI.const_mul _)).abs (hEi.const_mul (lam B t)) (fun s hs ↦
      (hFs s hs).trans_eq (congrArg (lam B t * ·) (hEs s hs)))
  have hh := (intervalIntegral.abs_integral_le_integral_abs (μ := volume) hL₀).trans hF
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (((hAi.add hPi).add hTi).add hVi) hM',
    intervalIntegral.integral_add ((hAi.add hPi).add hTi) hVi,
    intervalIntegral.integral_add (hAi.add hPi) hTi,intervalIntegral.integral_add hAi hPi,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hh
  have hcomp : c₃ * (lam B t * ∫ s in (0:ℝ)..B.L, ∫ y in S, L s y) ≤ 2*c₃*B.longForm t h := by
    exact (mul_le_mul_of_nonneg_left hLb (by dsimp only [c₃]; positivity [(scales H).2.1.le])).trans_eq (by ring)
  refine hh.trans ?_
  rw [show 2*C*B.ε^(7/8:ℝ) = 2*c₃ by dsimp [c₃]; ring]
  change _ ≤ c₁*I A+c₂*I P+2*c₃*B.longForm t h+c₄*I Vp+c₅*I M
  unfold I
  linarith only [hcomp]

end GPFilament.Regional

end
