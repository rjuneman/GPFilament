/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftStaticAxialRates
public import GPFilament.Linear.LiftStaticGeometryBounds
import GPFilament.Linear.LiftStaticCartOperator
import GPFilament.Linear.LiftGramArea
import GPFilament.Linear.LiftStaticMaterial
import GPFilament.Linear.LiftStaticTimeJet
import GPFilament.Linear.LiftGramParameter
import GPFilament.Linear.LiftTube

/-! # The real and imaginary slopes of the exterior field -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.StaticLift

open LiftStatic

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²
local notation "en" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

def fieldNormalLog (B : FilamentData) (t : ℝ) (s : ℝ) (y : ℝ²) : ℝ² →L[ℝ] ℂ :=
  ((ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) ∘L
    ((B.V (B.point t s y) t)⁻¹ • fderiv ℝ (fun z ↦ B.V (B.point t s z) t) y)

theorem fieldNormalLog_apply (B : FilamentData) (t s : ℝ) (y u : ℝ²) :
    fieldNormalLog B t s y u = fderiv ℝ (fun z ↦ B.V (B.point t s z) t) y u /
      B.V (B.point t s y) t := by
  change (B.V (B.point t s y) t)⁻¹ * fderiv ℝ (fun z ↦ B.V (B.point t s z) t) y u = _
  rw [div_eq_mul_inv,mul_comm]

theorem exterior_normal_log_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ C ≥ 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ},
      IsLiftBackground w K P B μ t → B.d ≤ 1 → B.ε ≤ 1 →
      ∀ s (y : ℝ²), B.r₁ ≤ ‖y‖ → y ∈ ball 0 B.R →
        ‖Complex.reCLM.comp (fieldNormalLog B t s y)‖ ≤ C / ‖y‖ ^ 2 ∧
          ‖Complex.imCLM.comp (fieldNormalLog B t s y)‖ ≤ C / ‖y‖ := by
  obtain ⟨A,hA,hAB⟩ := lift_exterior_factor_jet hw K P
  refine ⟨2 * A,by positivity,?_⟩
  intro B μ t H hd he s y hr hy
  have hr₁ := H.scales.2.2.2.2.2.1.trans hr
  have hr₀ := zero_lt_one.trans_le hr₁
  have hr' : B.r₁ / 2 < ‖y‖ := by linarith only [hr,H.scales.2.2.2.2.2.1]
  have hR := (gram_scaled_radius H hd (mem_ball_zero_iff.mp hy).le).2
  have hV : B.V (B.point t s y) t ≠ 0 := by
    rw [exterior_field_eq (p := (s,y)) H hr' hR]
    exact mul_ne_zero (norm_ne_zero_iff.mp ((hw.pos zero_lt_one).trans_le (lift_vortex_lower hw hr₁)).ne')
      (Complex.exp_ne_zero _)
  have heq (i : Fin 2) : fieldNormalLog B t s y (en i) = liftExteriorFactor w B μ t i s y := by
    rw [fieldNormalLog_apply,exterior_normal_factor hw H hr hy i]
    field_simp [hV]
  constructor
  · have hh (i : Fin 2) : ‖(Complex.reCLM.comp (fieldNormalLog B t s y)) (en i)‖ ≤ A / ‖y‖ ^ 2 := by
      change |(fieldNormalLog B t s y (en i)).re| ≤ _
      rw [heq]
      exact (hAB H hd he i s y hr (mem_ball_zero_iff.mp hy).le).2
    exact (normal_opNorm_le _ (by positivity) hh).trans_eq (by ring)
  · have hh (i : Fin 2) : ‖(Complex.imCLM.comp (fieldNormalLog B t s y)) (en i)‖ ≤ A / ‖y‖ := by
      change |(fieldNormalLog B t s y (en i)).im| ≤ _
      rw [heq]
      exact (Complex.abs_im_le_norm _).trans (hAB H hd he i s y hr (mem_ball_zero_iff.mp hy).le).1.normal.value
    exact (normal_opNorm_le _ (by positivity) hh).trans_eq (by ring)

theorem exterior_axial_log_re {w K P B μ t} (hw : IsVortexProfile w)
    (H : IsLiftBackground w K P B μ t) (hd : B.d ≤ 1) (he : B.ε ≤ 1)
    (s : ℝ) {y : ℝ²} (hr : B.r₁ ≤ ‖y‖) (hy : ‖y‖ ≤ B.R) :
    |(deriv (fun u ↦ B.V (B.point t u y) t) s / B.V (B.point t s y) t).re| ≤
      (K * (4 * (P.factorial : ℝ) * Real.exp 1) + 4) / ‖y‖ := by
  have hr₁ := H.scales.2.2.2.2.2.1.trans hr
  have hr' : B.r₁ / 2 < ‖y‖ := by linarith only [hr,H.scales.2.2.2.2.2.1]
  have hR := (gram_scaled_radius H hd hy).2
  have hV : B.V (B.point t s y) t ≠ 0 := by
    rw [exterior_field_eq (p := (s,y)) H hr' hR]
    exact mul_ne_zero (norm_ne_zero_iff.mp ((hw.pos zero_lt_one).trans_le (lift_vortex_lower hw hr₁)).ne')
      (Complex.exp_ne_zero _)
  have h := (exterior_axial_derivatives H (s := s) hr' hR).1
  change deriv (fun u ↦ B.V (B.point t u y) t) s =
    B.V (B.point t s y) t * deriv (fun u ↦ exteriorExponent B μ t (u,y)) s at h
  rw [h,mul_comm, mul_div_cancel_right₀ _ hV]
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hf : ContDiff ℝ ∞ (fun u ↦ μ u y t) :=
    contDiffOn_univ.mp <| H.tubeSmooth.2.2.comp
      ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const).contDiffOn
      (fun z _ ↦ ⟨⟨mem_univ z,hr',hR⟩,ht⟩)
  have hθ : ContDiff ℝ ∞ (fun u ↦ B.Θ u y t) :=
    contDiffOn_univ.mp <| H.tubeSmooth.1.comp
      ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const).contDiffOn
      (fun z _ ↦ ⟨⟨mem_univ z,mem_ball_zero_iff.mpr hR⟩,ht⟩)
  have hc : HasDerivAt (fun u ↦ (B.Θ u y t : ℂ))
      ((deriv (fun u ↦ B.Θ u y t) s : ℝ) : ℂ) s :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hθ.differentiable (by simp) s).hasDerivAt
  have hd' := (((hf.differentiable (by simp) s).hasDerivAt).add (hc.const_mul Complex.I)).deriv
  change deriv (fun u ↦ exteriorExponent B μ t (u,y)) s = _ at hd'
  rw [hd']
  simp only [Complex.add_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,mul_zero,sub_zero,add_zero]
  have hb := modulus_axial_le H hd he s hr hy (k := 1) (by decide)
  rw [iteratedDeriv_one] at hb
  exact (Complex.abs_re_le_norm _).trans hb

theorem transfer_log_directions {w K B t} (H : IsStaticBackground w K B t)
    {p : Q} (hp : ‖p.2‖ ≤ Regional.radius B) (v : ℝ³) :
    let V := (B.V · t) ∘ uncurry (B.point t)
    let T := tangentDirection B t
    let d := ⟪v,B.tangent t p.1⟫_ℝ
    let u : ℝ² := !₂[⟪v,B.e₁ p.1 t⟫_ℝ,⟪v,B.e₂ p.1 t⟫_ℝ]
    fderiv ℝ (B.V · t) (B.point t p.1 p.2) v / V p =
      (d : ℂ) * (along T V p / V p) + fieldNormalLog B t p.1 p.2 u := by
  intro V T d u
  have hv := Regional.slice_smooth H
  rw [← fderiv_pullbackDirection H hp (hv.differentiable (by simp) _) v]
  unfold pullbackDirection
  change fderiv ℝ V p (d • T p + vertical u p) / V p = _
  rw [map_add,map_smul,add_div,Complex.real_smul,mul_div_assoc,fieldNormalLog_apply]
  have hv' : DifferentiableAt ℝ V p := (hv.comp (Regional.point_smooth H)).differentiable (by simp) p
  have he : along (vertical u) V p =
      fderiv ℝ (fun z ↦ B.V (B.point t p.1 z) t) p.2 u :=
    along_vertical_eq (g := fun s y ↦ B.V (B.point t s y) t) (p := p) u hv'
  unfold along at he
  rw [he]
  rfl

theorem material_field_log_re {w K P B μ t} (hw : IsVortexProfile w)
    (H : IsLiftBackground w K P B μ t) (s : ℝ) {y : ℝ²}
    (hr : B.r₁ ≤ ‖y‖) (hy : y ∈ ball 0 B.R) :
    let x := B.point t s y
    ((derivWithin (B.V x) (Icc 0 B.T) t +
      fderiv ℝ (B.V · t) x (B.Y x t)) / B.V x t).re =
      (derivWithin (μ s y) (Icc 0 B.T) t).re := by
  intro x
  let S := Icc 0 B.T
  let F (τ : ℝ) := μ s y τ + Complex.I * (B.Θ s y τ : ℂ)
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hT := H.toIsMovingTube.positive.2.1
  have hr₁ := H.scales.2.2.2.2.2.1.trans hr
  have hr' : B.r₁ / 2 < ‖y‖ := by linarith only [hr,H.scales.2.2.2.2.2.1]
  have hR : ‖y‖ < 8 * B.d / B.ε := by
    rw [LiftGeometry.radius_eq]
    linarith [mem_ball_zero_iff.mp hy,LiftGeometry.radius_pos H.toIsMovingTube]
  have hW : GLSolvability.vortex w y ≠ 0 :=
    norm_ne_zero_iff.mp ((hw.pos zero_lt_one).trans_le (lift_vortex_lower hw hr₁)).ne'
  have he (τ : ℝ) (hτ : τ ∈ S) :
      B.V (B.point τ s y) τ = GLSolvability.vortex w y * Complex.exp (F τ) := by
    have hh := H.tubeField τ hτ s y (mem_ball_zero_iff.mpr hR)
    rw [hh.1,hh.2 hr']
    change _ = GLSolvability.vortex w y * Complex.exp (μ s y τ + Complex.I * B.Θ s y τ)
    rw [Complex.exp_add]
    ring
  let D : Set ℝ² := {z | B.r₁ / 2 < ‖z‖ ∧ ‖z‖ < 8 * B.d / B.ε}
  have hD : IsOpen D := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hyD : y ∈ D := ⟨hr',hR⟩
  have hm : DifferentiableWithinAt ℝ (μ s y) S t := by
    simpa only [gramJetValue_zero] using
      (gram_hasDeriv_jet_t hT hD hyD H.tubeSmooth.2.2 ht s 0 (fun _ ↦ 0)).differentiableWithinAt
  have hθ : DifferentiableWithinAt ℝ (B.Θ s y) S t := by
    simpa only [gramJetValue_zero] using
      (gram_hasDeriv_jet_t hT isOpen_ball (mem_ball_zero_iff.mpr hR)
        H.tubeSmooth.1 ht s 0 (fun _ ↦ 0)).differentiableWithinAt
  let m := derivWithin (μ s y) S t
  let b := derivWithin (B.Θ s y) S t
  have hb : HasDerivWithinAt (fun τ ↦ (B.Θ s y τ : ℂ)) (b : ℂ) S t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t hθ.hasDerivWithinAt
  have hF : HasDerivWithinAt F (m + Complex.I * b) S t := hm.hasDerivWithinAt.add (hb.const_mul _)
  have hexp : HasDerivWithinAt (fun τ ↦ Complex.exp (F τ)) (Complex.exp (F t) * (m + Complex.I * b)) S t := by
    have hh := ((Complex.hasDerivAt_exp (F t)).hasFDerivAt.restrictScalars ℝ)
      |>.comp_hasDerivWithinAt t hF
    change HasDerivWithinAt (fun τ ↦ Complex.exp (F τ)) ((m + Complex.I * b) * Complex.exp (F t)) S t at hh
    simpa only [mul_comm] using hh
  have h := material_chain hT ht H.fieldSmooth (H.material t ht s y hy).1
  change _ = derivWithin (B.V x) S t + fderiv ℝ (B.V · t) x (B.Y x t) at h
  rw [← h,derivWithin_congr he (he t ht),((hexp.const_mul (GLSolvability.vortex w y)).derivWithin
    (uniqueDiffOn_Icc hT t ht)),show B.V x t = _ from he t ht]
  rw [← mul_assoc,mul_comm (GLSolvability.vortex w y * Complex.exp (F t)),
    mul_div_cancel_right₀ _ (mul_ne_zero hW (Complex.exp_ne_zero _))]
  simp [Complex.mul_re,m,S]

theorem real_log_slope_bound {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {p : Q} (hp : ‖p.2‖ ≤ Regional.radius B) {A D : ℝ} (hA : 0 ≤ A) (_hD : 0 ≤ D)
    (hN : ‖Complex.reCLM.comp (fieldNormalLog B t p.1 p.2)‖ ≤ A)
    (hS : |(deriv (fun s ↦ B.V (B.point t s p.2) t) p.1 / B.V (B.point t p.1 p.2) t).re| ≤ D)
    (v : ℝ³) :
    |(fderiv ℝ (B.V · t) (B.point t p.1 p.2) v / B.V (B.point t p.1 p.2) t).re| ≤
      (2 * K * B.ε * (D + K * A * ‖p.2‖) + 2 * A) * ‖v‖ := by
  let V := (B.V · t) ∘ uncurry (B.point t)
  let g := inverseMetric B t p
  let α := frameConnection (B.e₁ · t) (B.e₂ · t) p.1
  let d := ⟪v,B.tangent t p.1⟫_ℝ
  let u : ℝ² := !₂[⟪v,B.e₁ p.1 t⟫_ℝ,⟪v,B.e₂ p.1 t⟫_ℝ]
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have hK := zero_lt_one.trans_le (gram_background_K H)
  have he := H.scales.2.2.2.1
  have hv := ((Regional.slice_smooth Hs).comp (Regional.point_smooth Hs)).differentiable (by simp) p
  have hRD (z : ℝ²) : |(fieldNormalLog B t p.1 p.2 z).re| ≤ A * ‖z‖ :=
    ((Complex.reCLM.comp (fieldNormalLog B t p.1 p.2)).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right hN (norm_nonneg _))
  have hα := H.connection p.1
  have hU : |(along angularDirection V p / V p).re| ≤ A * ‖p.2‖ := by
    have hh := along_vertical_eq (g := fun s y ↦ V (s,y)) (p := p) (normalRotation p.2) hv
    change along angularDirection V p = _ at hh
    rw [hh]
    have h := hRD (normalRotation p.2)
    rw [fieldNormalLog_apply,normalRotation_eq,Exterior.norm_quarterTurn] at h
    simpa only [normalRotation_eq,V,comp_apply,uncurry_def] using h
  have hAx : |(along axialDirection V p / V p).re| ≤ D := by
    rcases p with ⟨s,y⟩
    rw [along_axialDirection_eq hv]
    exact hS
  have hInv := inverseMetric_bound H hp
  have hTan : |(along (tangentDirection B t) V p / V p).re| ≤ 2 * K * B.ε * (D + K * A * ‖p.2‖) := by
    change |(along (fun z ↦ inverseMetric B t z • horizontal (B.e₁ · t) (B.e₂ · t) z) V p / V p).re| ≤ _
    rw [along_smul_dir,horizontal_eq_axial_angular,along_sub_dir,along_smul_dir]
    simp only [Complex.real_smul,mul_div_assoc,sub_div,Complex.mul_re,Complex.sub_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,abs_mul]
    rw [abs_of_pos hInv.1]
    have hU' := mul_le_mul hα hU (abs_nonneg _) hK.le
    have hU'' : |frameConnection (B.e₁ · t) (B.e₂ · t) p.1 *
        (along angularDirection V p / V p).re| ≤ K*(A*‖p.2‖) := by
      rw [abs_mul]
      exact hU'
    have hh := (abs_sub ..).trans (add_le_add hAx hU'')
    exact mul_le_mul hInv.2.1 (hh.trans_eq (by ring)) (abs_nonneg _) (by positivity)
  have hd : |d| ≤ ‖v‖ :=
    (abs_real_inner_le_norm _ _).trans_eq (by rw [show ‖B.tangent t p.1‖ = 1 from H.tube.framed.norm_tangent _,mul_one])
  have hu (i : Fin 2) : |u i| ≤ ‖v‖ := by
    fin_cases i
    · have h₀ : ‖B.e₁ p.1 t‖ = 1 := by simpa [EuclideanSpace.single] using (H.tube.framed.normal_norm p.1 (en 0))
      exact (abs_real_inner_le_norm _ _).trans_eq (by rw [h₀,mul_one])
    · have h₁ : ‖B.e₂ p.1 t‖ = 1 := by simpa [EuclideanSpace.single] using (H.tube.framed.normal_norm p.1 (en 1))
      exact (abs_real_inner_le_norm _ _).trans_eq (by rw [h₁,mul_one])
  have hu' : ‖u‖ ≤ 2 * ‖v‖ := by
    have heq : u = u 0 • en 0 + u 1 • en 1 := by ext i; fin_cases i <;> simp [EuclideanSpace.single]
    calc
      ‖u‖ = ‖u 0 • en 0 + u 1 • en 1‖ := congrArg norm heq
      _ ≤ _ := (norm_add_le ..).trans (by
        rw [norm_smul,norm_smul,show ‖en 0‖ = 1 by simp,show ‖en 1‖ = 1 by simp,Real.norm_eq_abs,Real.norm_eq_abs,
          mul_one,mul_one]
        exact (add_le_add (hu 0) (hu 1)).trans_eq (by ring))
  have h := transfer_log_directions Hs hp v
  change _ = (d : ℂ) * (along (tangentDirection B t) V p / V p) + fieldNormalLog B t p.1 p.2 u at h
  change |(fderiv ℝ (B.V · t) (B.point t p.1 p.2) v / V p).re| ≤ _
  rw [h,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have hd' : |d * (along (tangentDirection B t) V p / V p).re| ≤
      ‖v‖ * (2 * K * B.ε * (D + K * A * ‖p.2‖)) := by
    rw [abs_mul]
    exact mul_le_mul hd hTan (abs_nonneg _) (norm_nonneg v)
  exact ((abs_add_le ..).trans (add_le_add hd' ((hRD u).trans (mul_le_mul_of_nonneg_left hu' hA)))).trans_eq
    (by ring)

end GPFilament.StaticLift

end
