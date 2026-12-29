/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftStaticFormTube
public import GPFilament.Linear.LiftStaticLongPullback
import GPFilament.Linear.LiftStaticAxial
import GPFilament.Linear.Lift
import GPFilament.Linear.LiftTube
import GPFilament.Linear.LiftEnergyTangentBounds

/-! # The transverse source represents the form with its longitudinal pairing removed -/

@[expose] public noncomputable section

open Set Metric Function Filter MeasureTheory
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.LiftStatic

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²

set_option maxHeartbeats 600000 in
theorem transverse_form_identity {w K P B μ t} (hw : IsVortexProfile w)
    (H : IsLiftBackground w K P B μ t) (hmod : B.ε ^ (3 / 4 : ℝ) ≤ 1 / 2)
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L)
    {u : ℝ³ → ℂ} (hu : IsSobolevSmooth u) :
    movingForm B.c (B.V · t) (B.Y · t) (B.θ · t) (B.lift t a) u -
      B.longPairing t (B.lift t a) u =
      sourcePairing B t (fun s y ↦ (B.area t s y : ℂ) * transverseSource B t
        (B.lift t a ∘ uncurry (B.point t)) (s,y)) u := by
  let f := B.lift t a
  let X := uncurry (B.point t)
  let f₀ := f ∘ X
  let u₀ := u ∘ X
  let V := (B.V · t) ∘ X
  let Op := movingOperator B.c (B.V · t) (B.Y · t) (B.θ · t) f
  let D := ball (0 : ℝ²) B.R
  let T := tangentDirection B t
  let J := Regional.jac B t
  let L := longPairingDensity B t f u
  let G (p : Q) := J p * ⟪Op (X p),u₀ p⟫_ℝ
  let S (p : Q) := J p * ⟪transverseSource B t f₀ p,u₀ p⟫_ℝ
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hL := H.scales.1.le
  have hε := H.scales.2.2.2.1
  have hR := LiftGeometry.radius_pos H.toIsMovingTube
  have hR' : B.R < Regional.radius B := by rw [Regional.radius,LiftGeometry.radius_eq]; linarith
  have hf := lift_contDiff_slice H.toIsMovingTube ht ha hp
  have hX : ContDiff ℝ ∞ X := Regional.point_smooth Hs
  have hf₀ : ContDiff ℝ ∞ f₀ := hf.comp hX
  have hu₀ : ContDiff ℝ ∞ u₀ := hu.1.comp hX
  obtain ⟨m,hm,hlower⟩ := Regional.lower_V_off_core hw
  have hv (p : Q) (hy : p.2 ∈ D) (hc : B.cut ‖p.2‖ ≠ 0) : m / 2 < ‖V p‖ := by
    have hr : B.r₁ ≤ ‖p.2‖ := le_of_not_ge fun h ↦ hc (Regional.cut_zero Hs (norm_nonneg _) h)
    have hdist : B.r₁ ≤ B.dist t (X p) := by
      change B.r₁ ≤ B.dist t (B.point t p.1 p.2)
      rw [Regional.dist_point Hs _ ((mem_ball_zero_iff.mp hy).trans hR')]
      exact hr
    exact (by linarith : m / 2 < m).trans_le (hlower Hs hmod _ hdist)
  let flux₀ := longitudinalFlux B t (m / 2) f₀ u₀
  let flux (p : Q) := matchingCutoff B.R p.2 * flux₀ p
  let Z (p : Q) := along (horizontal (B.e₁ · t) (B.e₂ · t)) flux p
  have hflux : ContDiff ℝ ∞ flux :=
    ((Matching.cutoff_smooth B.R).comp contDiff_snd).mul
      (longitudinalFlux_smooth Hs (half_pos hm) hf₀ hu₀)
  have hcA : Continuous Z := continuous_iff_continuousAt.mpr fun p ↦
    (along_smooth (X := horizontal (B.e₁ · t) (B.e₂ · t)) (f := flux)
      (horizontal_smooth Hs).contDiffAt hflux.contDiffAt (x := p)).continuousAt
  have hP (y : ℝ²) : Periodic (fun s ↦ flux (s,y)) B.L := by
    have hV : ContDiff ℝ ∞ V := (Regional.slice_smooth Hs).comp hX
    let q (p : Q) := f₀ p * smoothReciprocal (m / 2) (V p)
    have hq : ContDiff ℝ ∞ q := hf₀.mul ((smoothReciprocal_smooth (half_pos hm)).comp hV)
    have hfP (y : ℝ²) : Periodic (fun s ↦ f₀ (s,y)) B.L :=
      fun s ↦ congrArg f (point_periodic Hs y s)
    have hqP (y : ℝ²) : Periodic (fun s ↦ q (s,y)) B.L :=
      fun s ↦ congrArg (fun x ↦ f x * smoothReciprocal (m / 2) (B.V x t)) (point_periodic Hs y s)
    intro s
    have hx := point_periodic Hs y s
    change B.point t (s + B.L) y = B.point t s y at hx
    let Tc := smoothTangentDirection B t
    have hF : along Tc f₀ (s + B.L,y) = along Tc f₀ (s,y) :=
      along_periodic (smoothTangentDirection_periodic Hs) hfP (hf₀.differentiable (by simp)) y s
    have hQ : along Tc q (s + B.L,y) = along Tc q (s,y) :=
      along_periodic (smoothTangentDirection_periodic Hs) hqP (hq.differentiable (by simp)) y s
    have hU : u₀ (s + B.L,y) = u₀ (s,y) := congrArg u hx
    have hV' : V (s + B.L,y) = V (s,y) := congrArg (B.V · t) hx
    let g (p : Q) := u₀ p * smoothReciprocal (m / 2) (V p)
    have hG : g (s + B.L,y) = g (s,y) := by change _ * _ = _ * _; rw [hU,hV']
    change matchingCutoff B.R y * ((1 - B.cut ‖y‖) * ⟪along Tc f₀ (s + B.L,y),u₀ (s + B.L,y)⟫_ℝ +
      B.cut ‖y‖ * ‖V (s + B.L,y)‖ ^ 2 * ⟪along Tc q (s + B.L,y),g (s + B.L,y)⟫_ℝ) =
      matchingCutoff B.R y * ((1 - B.cut ‖y‖) * ⟪along Tc f₀ (s,y),u₀ (s,y)⟫_ℝ +
        B.cut ‖y‖ * ‖V (s,y)‖ ^ 2 * ⟪along Tc q (s,y),g (s,y)⟫_ℝ)
    rw [hF,hQ,hU,hV',hG]
  have hsupport (s : ℝ) (y : ℝ²) (hy : 15 / 16 * B.R ≤ ‖y‖) : flux (s,y) = 0 := by
    unfold flux
    rw [Matching.cutoff_zero hR hy,zero_mul]
  have hZ : (∫ s in (0 : ℝ)..B.L, ∫ y in D, Z (s,y)) = 0 := by
    have hz (s : ℝ) (y : ℝ²) : Z (s,y) =
        horizontalDeriv (B.e₁ · t) (B.e₂ · t) (fun v z ↦ flux (v,z)) s y :=
      along_horizontal_eq (g := fun v z ↦ flux (v,z)) (p := (s,y))
        (hflux.differentiable (by simp) (s,y))
    simp_rw [hz]
    exact axial_integral_zero (f := fun s y ↦ flux (s,y)) H.scales.1
      (by linarith : 15 / 16 * B.R < B.R) hflux hP hsupport
  have hZeq (s : ℝ) {y : ℝ²} (hy : y ∈ D) :
      Z (s,y) = along (horizontal (B.e₁ · t) (B.e₂ · t)) flux₀ (s,y) := by
    have he : flux =ᶠ[𝓝 (s,y)] flux₀ := by
      by_cases hyr : ‖y‖ < 7 / 8 * B.R
      · filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hyr] with p hp
        unfold flux
        rw [Matching.cutoff_one hR hp.le,one_mul]
      · have ho : 15 / 64 * B.R < ‖y‖ := by linarith [le_of_not_gt hyr]
        have hmem : y ∈ ball (0 : ℝ²) B.R := hy
        filter_upwards [(isOpen_lt continuous_const continuous_snd.norm).mem_nhds ho,
          (isOpen_lt continuous_snd.norm continuous_const).mem_nhds (mem_ball_zero_iff.mp hmem)] with p hp₁ hp₂
        have hN : f₀ =ᶠ[𝓝 p] 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_snd.norm).mem_nhds hp₁,
            (isOpen_lt continuous_snd.norm continuous_const).mem_nhds hp₂] with q hq₁ hq₂
          have hd : 15 / 64 * B.R ≤ B.dist t (X q) := by
            change 15 / 64 * B.R ≤ B.dist t (B.point t q.1 q.2)
            rw [Regional.dist_point Hs _ (hq₂.trans hR')]
            exact hq₁.le
          exact ((lift_tube H.toIsMovingTube ht hp).2 _ hd).2
        have hN' : (fun q ↦ f₀ q * smoothReciprocal (m / 2) (V q)) =ᶠ[𝓝 p] 0 :=
          hN.mono fun q hq ↦ by
            change f₀ q = 0 at hq
            change f₀ q * smoothReciprocal (m / 2) (V q) = 0
            rw [hq,zero_mul]
        have hder : fderiv ℝ f₀ p = 0 := by
          rw [hN.fderiv_eq]; exact fderiv_const_apply (0 : ℂ)
        have hder' : fderiv ℝ (fun q ↦ f₀ q * smoothReciprocal (m / 2) (V q)) p = 0 := by
          rw [hN'.fderiv_eq]; exact fderiv_const_apply (0 : ℂ)
        have hzero : flux₀ p = 0 := by
          let Tc := smoothTangentDirection B t
          change (1 - B.cut ‖p.2‖) * ⟪(fderiv ℝ f₀ p) (Tc p),u₀ p⟫_ℝ +
            B.cut ‖p.2‖ * ‖V p‖ ^ 2 * ⟪(fderiv ℝ (fun q ↦ f₀ q *
              smoothReciprocal (m / 2) (V q)) p) (Tc p),u₀ p * smoothReciprocal (m / 2) (V p)⟫_ℝ = 0
          rw [hder,hder']
          simp
        unfold flux
        rw [hzero,mul_zero]
    exact congrArg (fun A : Q →L[ℝ] ℝ ↦ A (horizontal (B.e₁ · t) (B.e₂ · t) (s,y))) he.fderiv_eq
  have hpoint (s : ℝ) (y : ℝ²) (hy : y ∈ D) : G (s,y) - L (s,y) = S (s,y) - Z (s,y) := by
    have hyr := (mem_ball_zero_iff.mp hy).trans hR'
    have hV' (h : B.cut ‖y‖ ≠ 0) : B.V (B.point t s y) t ≠ 0 :=
      norm_ne_zero_iff.mp ((half_pos hm).trans (hv (s,y) hy h)).ne'
    have hp' : ‖(s,y).2‖ < Regional.radius B := hyr
    have hVp : B.cut ‖(s,y).2‖ ≠ 0 → m / 2 < ‖B.V (B.point t (s,y).1 (s,y).2) t‖ := hv (s,y) hy
    have h₀ := longitudinalFlux_identity (p := (s,y)) Hs (half_pos hm) hf₀ hu₀ hp' hVp
    have h₁ := longPairingDensity_coord (p := (s,y)) Hs hyr.le hf hu.1 hV'
    have h₂ := cartTransverse_eq (p := (s,y)) Hs hyr hf
    have hL₀ : L (s,y) = J (s,y) * ⟪-along T (along T f₀) (s,y) -
      (B.cut ‖y‖ : ℂ) * longitudinalCorrection T V f₀ (s,y),u₀ (s,y)⟫_ℝ + Z (s,y) :=
      h₁.trans (h₀.trans (congrArg (fun z : ℝ ↦ J (s,y) * ⟪-along T (along T f₀) (s,y) -
        (B.cut ‖y‖ : ℂ) * longitudinalCorrection T V f₀ (s,y),u₀ (s,y)⟫_ℝ + z) (hZeq s hy).symm))
    have hc : cartTransverse B t f₀ (s,y) = Op (X (s,y)) + along T (along T f₀) (s,y) := h₂
    unfold G S transverseSource
    change _ = J (s,y) * ⟪cartTransverse B t f₀ (s,y) +
      (B.cut ‖y‖ : ℂ) * longitudinalCorrection T V f₀ (s,y),u₀ (s,y)⟫_ℝ - _
    rw [hc,hL₀,inner_sub_left,inner_neg_left,inner_add_left,inner_add_left]
    ring
  have hGc : Continuous G :=
    (Exterior.tubeJacobian_continuous H.tube.framed).mul
      (((movingOperator_continuous Hs hf).comp hX.continuous).inner hu₀.continuous)
  have hLc : ContinuousOn L (univ ×ˢ ball (0 : ℝ²) (Regional.radius B)) := by
    have he := longDensity_add Hs hm (hlower Hs hmod) hf hu.1
    have hc (v : ℝ³ → ℂ) (hv : ContDiff ℝ ∞ v) :=
      Regional.longDensity_continuousOn Hs hm (hlower Hs hmod) hv
    refine ((((hc (fun x ↦ f x + u x) (hf.add hu.1)).sub (hc f hf)).sub (hc u hu.1)).div_const 2).congr ?_
    intro p hp
    have h := he p (mem_ball_zero_iff.mp hp.2)
    change Regional.longDensity B t (fun x ↦ f x + u x) p =
      Regional.longDensity B t f p + Regional.longDensity B t u p + 2 * L p at h
    change L p = (Regional.longDensity B t (fun x ↦ f x + u x) p -
      Regional.longDensity B t f p - Regional.longDensity B t u p) / 2
    rw [h]
    ring
  let A := Icc 0 B.L ×ˢ closedBall (0 : ℝ²) B.R
  have hA : A ⊆ univ ×ˢ ball (0 : ℝ²) (Regional.radius B) := fun p hp ↦
    ⟨mem_univ _,mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hp.2).trans_lt hR')⟩
  have hcut : uIoc 0 B.L ×ˢ D ⊆ A :=
    prod_mono (by rw [uIoc_of_le hL]; exact Ioc_subset_Icc_self) ball_subset_closedBall
  have hIG (F : Q → ℝ) (hF : ContinuousOn F A) : IntervalIntegrable
      (fun s ↦ ∫ y in D, F (s,y)) volume 0 B.L :=
    Regional.intervalIntegrable_nested measurableSet_ball ((hF.integrableOn_compact
      (isCompact_Icc.prod (isCompact_closedBall _ _))).mono_set hcut)
  have hsection (s : ℝ) (F : Q → ℝ)
      (hF : ContinuousOn F (univ ×ˢ closedBall (0 : ℝ²) B.R)) :
      IntegrableOn (fun y ↦ F (s,y)) D :=
    ((hF.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy ↦ ⟨mem_univ _,hy⟩)).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hLc' : ContinuousOn L (univ ×ˢ closedBall (0 : ℝ²) B.R) :=
    hLc.mono (prod_mono subset_rfl fun y hy ↦
      mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hy).trans_lt hR'))
  have hsec (s : ℝ) : (∫ y in D, S (s,y)) =
      (∫ y in D, G (s,y)) - (∫ y in D, L (s,y)) + ∫ y in D, Z (s,y) := by
    have hs : (∫ y in D, S (s,y)) = ∫ y in D, G (s,y) - L (s,y) + Z (s,y) :=
      setIntegral_congr_fun measurableSet_ball fun y hy ↦ by linarith only [hpoint s y hy]
    rw [hs]
    have hsum := integral_add ((hsection s G hGc.continuousOn).sub (hsection s L hLc'))
      (hsection s Z hcA.continuousOn)
    simp only [Pi.sub_apply] at hsum
    rw [hsum,integral_sub (hsection s G hGc.continuousOn) (hsection s L hLc')]
  have hlocal (F : Q → ℂ) :
      sourcePairing B t (fun s y ↦ (B.area t s y : ℂ) * F (s,y)) u =
        ∫ s in (0 : ℝ)..B.L, ∫ y in D, J (s,y) * ⟪F (s,y),u₀ (s,y)⟫_ℝ := by
    unfold sourcePairing
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    change B.ε⁻¹ * (∫ y in D, ⟪(B.area t s y : ℂ) * F (s,y),u₀ (s,y)⟫_ℝ) = _
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_ball
    intro y _
    change B.ε⁻¹ * ⟪(B.area t s y : ℂ) * F (s,y),u₀ (s,y)⟫_ℝ = _
    rw [← Complex.real_smul,real_inner_smul_left,area_eq_scaled_jac Hs]
    field_simp [hε.ne']
    exact mul_comm _ _
  rw [form_lift_tube H ha hp hu,longPairing_eq_integral Hs hm (hlower Hs hmod) hf hu.1]
  erw [hlocal (Op ∘ X),hlocal (transverseSource B t f₀)]
  change (∫ s in (0 : ℝ)..B.L, ∫ y in D, G (s,y)) - (∫ s in (0 : ℝ)..B.L, ∫ y in D, L (s,y)) =
    ∫ s in (0 : ℝ)..B.L, ∫ y in D, S (s,y)
  simp_rw [hsec]
  have hG := hIG G hGc.continuousOn
  have hL' := hIG L (hLc.mono hA)
  have hsum := intervalIntegral.integral_add (hG.sub hL') (hIG Z hcA.continuousOn)
  rw [hsum,intervalIntegral.integral_sub hG hL',hZ,add_zero]

end GPFilament.LiftStatic

end
