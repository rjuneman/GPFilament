/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.StaticLiftLogSlope
public import GPFilament.Linear.LiftRateAxialCoefficients
import GPFilament.Linear.LiftRateRemainderDecay
import GPFilament.Linear.LiftEnergyExteriorJets
import GPFilament.Linear.LiftRateRemainderTangential
import GPFilament.Linear.LiftGramExterior
import GPFilament.Linear.LiftStaticExteriorField
import GPFilament.Linear.LiftStaticTangentSquare
import GPFilament.Linear.LiftTube

/-! # Time derivatives of the normal and axial logarithmic gradients -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.LiftRate

open LiftSize LiftStatic

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²
local notation "en" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1:ℝ) : ℝ²)

theorem exterior_normal_log_time {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    (hw : IsVortexProfile w) (hd : B.d ≤ 1) (he₁ : B.ε ≤ 1) (hm : B.ε^(3/4:ℝ) ≤ 1/2)
    (s : ℝ) {y : ℝ²} (hr : B.r₁ ≤ ‖y‖) (hy : y ∈ ball 0 B.R) (i : Fin 2) :
    ∃ z, HasDerivWithinAt (fun r ↦ (StaticLift.fieldNormalLog B r s y (en i)).re) z (Icc 0 B.T) t ∧
      |z| ≤ (K*(4*(P.factorial:ℝ)*Real.exp 1)+6)*B.ε/‖y‖ := by
  have Ht := H t ht
  have hT := Ht.toIsMovingTube.positive.2.1
  let S := Icc 0 B.T
  let D := {z : ℝ² | B.r₁/2 < ‖z‖ ∧ ‖z‖ < 8*B.d/B.ε}
  let u : Fin 1 → ℝ² := fun _ ↦ en i
  let F (r : ℝ) := fderiv ℝ (fun z ↦ μ s z r) y (en i)
  let z := tubeJet B.T μ 1 0 1 s y t u
  have hD : IsOpen D := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hyD : y ∈ D := ⟨by linarith only [hr,Ht.scales.2.2.2.2.2.1],
    (gram_scaled_radius Ht hd (mem_ball_zero_iff.mp hy).le).2⟩
  have he (r : ℝ) (hr₀ : r ∈ S) : (StaticLift.fieldNormalLog B r s y (en i)).re =
      (liftVortexLog w i y).re + (F r).re := by
    have H' := H r hr₀
    have hV := (remainder_outer_V hw H' hd hm s hr hy).1
    have hEq : StaticLift.fieldNormalLog B r s y (en i) = liftExteriorFactor w B μ r i s y := by
      rw [StaticLift.fieldNormalLog_apply,exterior_normal_factor hw H' hr hy i]
      field_simp [hV]
    rw [hEq]
    simp [liftExteriorFactor,F,Complex.mul_re]
  have hF : HasDerivWithinAt F z S t := by
    simpa only [F,z,u,gramJetValue_one] using gram_hasDeriv_jet_t hT hD hyD Ht.tubeSmooth.2.2 ht s 1 u
  have hZ := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t hF
  have hu (j : Fin 1) : ‖u j‖ ≤ 1 := by simp [u]
  have hb := (gram_jet_eval_le u hu 0 1 s y t (F := μ)).trans
    (exterior_modulus_rate_jet Ht hd he₁ (i := 1) (k := 0) (by decide) s hr (mem_ball_zero_iff.mp hy).le)
  refine ⟨z.re,?_,(Complex.abs_re_le_norm _).trans ?_⟩
  · have hh := hZ.const_add (liftVortexLog w i y).re
    change HasDerivWithinAt (fun r ↦ (liftVortexLog w i y).re+(F r).re) z.re S t at hh
    exact hh.congr he (he t ht)
  · exact hb.trans_eq (by rw [pow_one,div_eq_mul_inv])

theorem exterior_axial_log_real_eq {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (hw : IsVortexProfile w) (hd : B.d ≤ 1) (hm : B.ε^(3/4:ℝ) ≤ 1/2)
    (s : ℝ) {y : ℝ²} (hr : B.r₁ ≤ ‖y‖) (hy : y ∈ ball 0 B.R) :
    (deriv (fun u ↦ B.V (B.point t u y) t) s / B.V (B.point t s y) t).re =
      (deriv (fun u ↦ μ u y t) s).re := by
  have hr' : B.r₁/2 < ‖y‖ := by linarith only [hr,H.scales.2.2.2.2.2.1]
  have hR := (gram_scaled_radius H hd (mem_ball_zero_iff.mp hy).le).2
  have hV := (remainder_outer_V hw H hd hm s hr hy).1
  have h := (exterior_axial_derivatives H (s := s) hr' hR).1
  change deriv (fun u ↦ B.V (B.point t u y) t) s =
    B.V (B.point t s y) t * deriv (fun u ↦ exteriorExponent B μ t (u,y)) s at h
  rw [h,mul_comm,mul_div_cancel_right₀ _ hV]
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hμ : ContDiff ℝ ∞ (fun u ↦ μ u y t) := contDiffOn_univ.mp <|
    H.tubeSmooth.2.2.comp ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const).contDiffOn
      (fun u _ ↦ ⟨⟨mem_univ _,hr',hR⟩,ht⟩)
  have hΘ : ContDiff ℝ ∞ (fun u ↦ B.Θ u y t) := contDiffOn_univ.mp <|
    H.tubeSmooth.1.comp ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const).contDiffOn
      (fun u _ ↦ ⟨⟨mem_univ _,mem_ball_zero_iff.mpr hR⟩,ht⟩)
  have hΦ := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hΘ.differentiable (by simp) s).hasDerivAt
  have hD := (((hμ.differentiable (by simp) s).hasDerivAt).add (hΦ.const_mul Complex.I)).deriv
  change deriv (fun u ↦ exteriorExponent B μ t (u,y)) s = _ at hD
  rw [hD]
  simp [Complex.mul_re]

/-- The imaginary phase term cancels from the real logarithmic Eulerian rate. -/
theorem exterior_eulerian_rate_real_eq {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (hw : IsVortexProfile w)
    (s : ℝ) {y : ℝ²} (hr : B.r₁ ≤ ‖y‖) (hy : y ∈ ball 0 B.R) :
    let x := B.point t s y
    let p : Q := (s,y)
    let V := (B.V · t) ∘ uncurry (B.point t)
    let T := tangentDirection B t
    let Y := B.Y x t
    let v : ℝ² := !₂[⟪Y,B.e₁ s t⟫_ℝ,⟪Y,B.e₂ s t⟫_ℝ]
    (derivWithin (B.V x) (Icc 0 B.T) t / B.V x t).re =
      (derivWithin (μ s y) (Icc 0 B.T) t).re -
        (⟪Y,B.tangent t s⟫_ℝ * (along T V p/V p).re +
          ∑ i : Fin 2, v i*(StaticLift.fieldNormalLog B t s y (en i)).re) := by
  intro x p V T Y v
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have hR : B.R < Regional.radius B := by
    rw [Regional.radius,LiftGeometry.radius_eq]
    linarith only [LiftGeometry.radius_pos H.toIsMovingTube]
  have hp : ‖p.2‖ ≤ Regional.radius B := (mem_ball_zero_iff.mp hy).le.trans hR.le
  have he := StaticLift.material_field_log_re hw H s hr hy
  have hD := StaticLift.transfer_log_directions Hs hp Y
  have hN : (StaticLift.fieldNormalLog B t s y v).re =
      ∑ i : Fin 2, v i*(StaticLift.fieldNormalLog B t s y (en i)).re := by
    have hv : ∑ i : Fin 2, v i • en i = v := by
      simpa only [EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v
    conv_lhs => rw [← hv]
    rw [map_sum]
    simp only [map_smul,Complex.re_sum,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero]
  change ((derivWithin (B.V x) (Icc 0 B.T) t + fderiv ℝ (B.V · t) x Y) / V p).re = _ at he
  change fderiv ℝ (B.V · t) x Y / V p =
    (⟪Y,B.tangent t s⟫_ℝ : ℂ)*(along T V p / V p) + StaticLift.fieldNormalLog B t s y v at hD
  rw [add_div,Complex.add_re,hD,Complex.add_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hN] at he
  change (derivWithin (B.V x) (Icc 0 B.T) t / V p).re = _
  linarith only [he]

end GPFilament.LiftRate

end
