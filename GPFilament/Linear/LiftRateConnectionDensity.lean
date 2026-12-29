/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateConnectionIntegral
public import GPFilament.Linear.LiftRateCore
public import GPFilament.Linear.LiftRateArea
import GPFilament.Linear.LiftTube

/-! # The time derivative of the connection density on the tube -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.LiftRate

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

def dephasedLift (B : FilamentData) (a : ℝ → ℝ²) (s : ℝ) (y : ℝ²) (r : ℝ) : ℂ :=
  ∑ i, (a s i : ℂ) * translationCore B r s i y

def dephasedRate (B : FilamentData) (a : ℝ → ℝ²) (s : ℝ) (y : ℝ²) (r : ℝ) : ℂ :=
  ∑ i, (a s i : ℂ) * coreRate B s i y r

def dephasedRate₂ (B : FilamentData) (a : ℝ → ℝ²) (s : ℝ) (y : ℝ²) (r : ℝ) : ℂ :=
  ∑ i, (a s i : ℂ) * coreRate₂ B s i y r

theorem dephasedLift_derivatives {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (a : ℝ → ℝ²) (s : ℝ) {y : ℝ²} (hy : y ∈ ball 0 B.R) :
    HasDerivWithinAt (dephasedLift B a s y) (dephasedRate B a s y t) (Icc 0 B.T) t ∧
      HasDerivWithinAt (dephasedRate B a s y) (dephasedRate₂ B a s y t) (Icc 0 B.T) t := by
  have h := mem_ball_zero_iff.mp hy
  have hR := LiftGeometry.radius_pos H.toIsMovingTube
  have hy' : y ∈ ball (0 : ℝ²) (8*B.d/B.ε) := by
    rw [LiftGeometry.radius_eq]
    exact mem_ball_zero_iff.mpr (by linarith only [h,hR])
  constructor
  · exact HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ ↦
      ((coreRate_derivatives H s i hy').1.const_mul (a s i : ℂ))
  · exact HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ ↦
      ((coreRate_derivatives H s i hy').2.const_mul (a s i : ℂ))

theorem connectionDensity_eq {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L)
    (s : ℝ) {y : ℝ²} (hy : y ∈ ball 0 B.R) :
    connectionDensity B a t (s,y) =
      B.c * B.area t s y * ⟪Complex.I * dephasedRate B a s y t,dephasedLift B a s y t⟫_ℝ := by
  let f := dephasedLift B a s y
  let g := dephasedRate B a s y
  let e := Complex.exp (Complex.I * B.Θ s y t)
  let x := B.point t s y
  let b := fieldDivergence (B.Y · t) x / 2
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hT := H.toIsMovingTube.positive.2.1
  have hd := (dephasedLift_derivatives H a s hy).1
  have he : ‖e‖ = 1 := by simp [e,Complex.norm_exp,Complex.mul_re]
  have hZ : timeLift B a x t = e * (g t + (b : ℂ) * f t) := by
    have H' := LiftStatic.movingDeriv_lift_eq H ha hp s hy hd.differentiableWithinAt
    change timeLift B a x t = e * (derivWithin f (Icc 0 B.T) t + (b : ℂ) * f t) at H'
    have heq : derivWithin f (Icc 0 B.T) t = g t :=
      hd.derivWithin (uniqueDiffOn_Icc hT t ht)
    rw [heq] at H'
    exact H'
  have hf : B.lift t a x = e * f t := by
    rw [((lift_tube H.toIsMovingTube ht hp).1 s y hy).2]
    change _ = e * ∑ i, (a s i : ℂ) * translationCore B t s i y
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [translation_eq_core_at H ht s i hy]
    change (a s i : ℂ) * (e * _) = e * ((a s i : ℂ) * _)
    ring
  change B.area t s y * ⟪Complex.I * (B.c : ℂ) * timeLift B a x t,B.lift t a x⟫_ℝ = _
  rw [hZ,hf,show Complex.I * (B.c : ℂ) * (e * (g t + (b : ℂ) * f t)) =
    B.c • (Complex.I * (e * (g t + (b : ℂ) * f t))) by rw [Complex.real_smul]; ring,
    real_inner_smul_left]
  have hE : e.re^2 + e.im^2 = 1 := by
    rw [pow_two,pow_two,← Complex.normSq_apply,Complex.normSq_eq_norm_sq,he,one_pow]
  have hI := connection_inner e (f t) (g t) 0 b
  rw [zero_add,Complex.zero_im,hE,one_mul] at hI
  rw [hI]
  simp only [Moving.real_inner_complex,connectionBracket,Complex.mul_re,Complex.mul_im,Complex.I_re,
    Complex.I_im,zero_mul,one_mul,sub_zero,zero_add]
  ring

theorem connectionDensity_derivative {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L)
    (s : ℝ) {y : ℝ²} (hy : y ∈ ball 0 B.R) :
    let F (r : ℝ) := dephasedLift B a s y r
    let F₁ (r : ℝ) := dephasedRate B a s y r
    let F₂ := dephasedRate₂ B a s y t
    let b := fieldDivergence (B.Y · t) (B.point t s y)
    HasDerivWithinAt (fun r ↦ connectionDensity B a r (s,y))
      (B.c * B.area t s y * (b * ⟪Complex.I * F₁ t,F t⟫_ℝ +
        ⟪Complex.I * F₂,F t⟫_ℝ)) (Icc 0 B.T) t := by
  intro F F₁ F₂ b
  have Ht := H t ht
  have hF : HasDerivWithinAt F (F₁ t) (Icc 0 B.T) t := (dephasedLift_derivatives Ht a s hy).1
  have hF₁ : HasDerivWithinAt F₁ F₂ (Icc 0 B.T) t := (dephasedLift_derivatives Ht a s hy).2
  have hA := (area_material_derivative H ht s hy).const_mul B.c
  have h := hA.mul ((hF₁.const_mul Complex.I).inner ℝ hF)
  have hz : ⟪Complex.I * F₁ t,F₁ t⟫_ℝ = 0 := by
    simp [Complex.mul_re,Complex.mul_im]
    ring
  have he (r : ℝ) (hr : r ∈ Icc 0 B.T) :
      connectionDensity B a r (s,y) = B.c * B.area r s y * ⟪Complex.I * F₁ r,F r⟫_ℝ :=
    connectionDensity_eq (H r hr) ha hp s hy
  refine (h.congr he (he t ht)).congr_deriv ?_
  simp only [hz,zero_add]
  dsimp only [b]
  ring

end GPFilament.LiftRate

end
