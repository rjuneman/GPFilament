/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateLongitudinalSplit
import GPFilament.Linear.LiftStaticLiftBounds
import GPFilament.Linear.LiftStaticTangentDrift
import GPFilament.Linear.LiftStaticCartOperator
import GPFilament.Linear.LiftTube
import GPFilament.Linear.ProjectionsSource

/-! # Cancellation of the quotient drift in the original spatial commutator -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.LiftRate

open LiftStatic LiftSize Moving Projections

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²
local notation "e" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

theorem chart_phaseSlope_eq {w K B t} (H : IsStaticBackground w K B t) {p : Q}
    (hp : ‖p.2‖ ≤ Regional.radius B) :
    let V := (B.V · t) ∘ uncurry (B.point t)
    phaseSlope (B.V · t) (B.point t p.1 p.2) (B.tangent t p.1) =
      (along (tangentDirection B t) V p/V p).im := by
  intro V
  have h := along_tangentDirection H hp (f := (B.V · t)) ((Regional.slice_smooth H).differentiable (by simp) _)
  change along (tangentDirection B t) V p = _ at h
  rw [h,Complex.div_im,Complex.normSq_eq_norm_sq]
  unfold phaseSlope
  change ⟪Complex.I*V p,_⟫_ℝ/‖V p‖^2 = _
  simp only [Moving.real_inner_complex,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]
  ring

theorem area_inverseMetric_eq (B : FilamentData) (t : ℝ) (p : Q) :
    B.ε/B.area t p.1 p.2 = inverseMetric B t p := by
  change B.ε/B.area t p.1 p.2 = ((speed B.γ t/B.ε)*tubeMetric B t p)⁻¹
  rw [div_mul_eq_mul_div,inv_div]
  rfl

set_option maxHeartbeats 850000 in
theorem jacobiComm_coefficient_split {w K P B μ t} (hw : IsVortexProfile w)
    (H : IsLiftBackground w K P B μ t) (hmod : B.ε^(3/4:ℝ) ≤ 1/2)
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L)
    (s : ℝ) {y : ℝ²} (hy : y ∈ ball 0 B.R) :
    let p : Q := (s,y)
    let x := B.point t s y
    let f := basisLift B t
    let T := tangentDirection B t
    let g := inverseMetric B t
    let b := ⟪B.Y x t,B.tangent t s⟫_ℝ
    jacobiComm B a x t = ∑ i : Fin 2,
      ((a s i : ℂ)*jacobiComm B (fun _ ↦ e i) x t+
        (deriv a s i : ℂ)*(Complex.I*(B.c:ℂ)*(g p:ℂ)*(b:ℂ)*f i p-
          (2*g p : ℝ) • along T (f i) p-along T g p • f i p)-
        (deriv (deriv a) s i : ℂ)*(g p^2 • f i p)) := by
  intro p x f T g b
  let V := (B.V · t) ∘ uncurry (B.point t)
  let U := B.cut ‖y‖
  let A := B.area t s y
  let J (i : Fin 2) := jacobiComm B (fun _ ↦ e i) x t
  let Q₀ (i : Fin 2) := chartLongitudinal B t (f i) p
  let β := (along T V p/V p).im
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hR₀ := LiftGeometry.radius_pos H.toIsMovingTube
  have hR : ‖p.2‖ < Regional.radius B := by rw [Regional.radius,LiftGeometry.radius_eq]; linarith [mem_ball_zero_iff.mp hy]
  have he := H.scales.2.2.2.1
  have hA : A ≠ 0 := (mul_pos (gram_speed_pos H) ((by norm_num : (0:ℝ) < 1/2).trans_le
    (Exterior.tubeFactor_bounds H.tube s hR.le).1)).ne'
  have hA' : (A:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA
  have hg : (B.ε:ℂ)/(A:ℂ) = (g p:ℂ) := by
    rw [← Complex.ofReal_div]
    exact congrArg Complex.ofReal (area_inverseMetric_eq B t p)
  have hχ (i : Fin 2) : (matchingCutoff B.R y:ℂ)*f i p = f i p := by
    by_cases hr : ‖y‖ ≤ 7/8*B.R
    · rw [Matching.cutoff_one hR₀ hr,Complex.ofReal_one,one_mul]
    · have hdist : 15/64*B.R ≤ B.dist t x := by
        rw [Regional.dist_point Hs _ hR]
        linarith [lt_of_not_ge hr]
      have hz : f i p = 0 := ((lift_tube H.toIsMovingTube ht (a := fun _ ↦ e i) (fun _ ↦ rfl)).2 x hdist).2
      rw [hz,mul_zero]
  have hlong := chartLongitudinal_split hw H hmod ha hp s hy
  let a₁ (u : ℝ) := B.ε • deriv a u
  have hD : blendedDrift B t s y = 2*U*β-B.c*b := by
    unfold blendedDrift
    have heq := chart_phaseSlope_eq Hs (p := p) hR.le
    change phaseSlope (B.V · t) x (B.tangent t s) = β at heq
    change 2*U*phaseSlope (B.V · t) x (B.tangent t s)-B.c*b = _
    rw [heq]
  have ha₁ (i : Fin 2) : a₁ s i = B.ε*deriv a s i := rfl
  have hwgt : (driftWeight B t s y:ℂ)*(((A*a₁ s 0:ℝ):ℂ)*(Complex.I*f 0 p)+((A*a₁ s 1:ℝ):ℂ)*(Complex.I*f 1 p)) =
      -(A:ℂ)*Complex.I*(g p:ℂ)*((2:ℂ)*(U:ℂ)*(β:ℂ)-(B.c:ℂ)*(b:ℂ))*
        ((deriv a s 0:ℂ)*f 0 p+(deriv a s 1:ℂ)*f 1 p) := by
    unfold driftWeight
    simp only [ha₁,hD,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_sub,Complex.ofReal_ofNat]
    rw [← hg]
    calc
      _ = -(A:ℂ)*Complex.I*((B.ε:ℂ)/(A:ℂ))*((2:ℂ)*(U:ℂ)*(β:ℂ)-(B.c:ℂ)*(b:ℂ))*
          ((deriv a s 0:ℂ)*((matchingCutoff B.R y:ℂ)*f 0 p)+(deriv a s 1:ℂ)*((matchingCutoff B.R y:ℂ)*f 1 p)) := by
        field_simp [hA']
        dsimp only [A] at hA' ⊢
        field_simp [hA']
      _ = _ := by rw [hχ 0,hχ 1]
  have hj' := transverseComm_split hw H hmod ha hp s hy
  have htrans (a : ℝ → ℝ²) : transverseComm B t a p =
      jacobiComm B a x t+chartLongitudinal B t (B.lift t a ∘ uncurry (B.point t)) p := by
    unfold transverseComm chartLongitudinal
    dsimp only
    ring
  have htrans' (i : Fin 2) : transverseComm B t (fun _ ↦ e i) p = J i+Q₀ i := htrans _
  dsimp only at hj'
  change (A:ℂ)*transverseComm B t a p = (A:ℂ)*(∑ i : Fin 2, (a s i:ℂ)*transverseComm B t (fun _ ↦ e i) p)+_ at hj'
  rw [htrans a,Fin.sum_univ_two,htrans' 0,htrans' 1] at hj'
  change (A:ℂ)*(jacobiComm B a x t+chartLongitudinal B t (B.lift t a ∘ uncurry (B.point t)) p) =
    (A:ℂ)*((a s 0:ℂ)*(J 0+Q₀ 0)+(a s 1:ℂ)*(J 1+Q₀ 1))+(driftWeight B t s y:ℂ)*projectionSource B t a₁ s y at hj'
  unfold projectionSource at hj'
  rw [Fin.sum_univ_two,← basisLift_eq H.toIsMovingTube ht 0 s hy,
    ← basisLift_eq H.toIsMovingTube ht 1 s hy] at hj'
  change (_:ℂ) = _+(driftWeight B t s y:ℂ)*(((A*a₁ s 0:ℝ):ℂ)*(Complex.I*f 0 p)+((A*a₁ s 1:ℝ):ℂ)*(Complex.I*f 1 p)) at hj'
  rw [hwgt] at hj'
  dsimp only at hlong
  rw [Fin.sum_univ_two] at hlong
  rw [hlong] at hj'
  rw [Fin.sum_univ_two]
  apply mul_left_cancel₀ hA'
  simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_pow] at hj' ⊢
  change _ = (A:ℂ)*(((_*J 0+_)-_)+((_ * J 1+_)-_))
  linear_combination hj'

end GPFilament.LiftRate

end
