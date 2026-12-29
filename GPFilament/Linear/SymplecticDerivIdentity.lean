/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftData
import GPFilament.Linear.LiftStaticAxial
import GPFilament.Linear.LiftStaticCommutator
public import GPFilament.Linear.LiftStaticDirections
public import GPFilament.Linear.LiftStaticRegularize
import GPFilament.Linear.LiftStaticRadialDirections
import GPFilament.Linear.LiftTube
import GPFilament.Linear.LiftMeasure
import GPFilament.Linear.ProjectionsSmooth
import GPFilament.Linear.ProjectionsTransport
import GPFilament.Linear.ProjectionsRegular
import GPFilament.Linear.RegionalGeometry
public import GPFilament.Linear.RegionalCoreEnergy
import GPFilament.Linear.MovingEnergy
import GPFilament.Linear.ExteriorPullback
import GPFilament.Linear.RegionalTransition

/-! # The axial differentiation formula for the symplectic measurements -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Function Filter
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.SymplecticDeriv

open LiftStatic Projections

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²

def axis (B : FilamentData) (t : ℝ) : Q → Q := horizontal (B.e₁ · t) (B.e₂ · t)

def test (B : FilamentData) (t : ℝ) (i : Fin 2) (p : Q) : ℂ :=
  B.area t p.1 p.2 • (Complex.I * B.translation t i p.1 p.2)

def rotatedField (B : FilamentData) (t : ℝ) (x : ℝ³) : ℂ := Complex.I * B.V x t

def regularizedQuotient (B : FilamentData) (t m : ℝ) (h : ℝ³ → ℂ) (x : ℝ³) : ℂ :=
  h x * smoothReciprocal m (rotatedField B t x)

def testRate (B : FilamentData) (t m : ℝ) (i : Fin 2) (p : Q) : ℂ :=
  let X := uncurry (B.point t)
  let W := rotatedField B t ∘ X
  along (axis B t) (test B t i) p +
    B.cut ‖p.2‖ • (star (along (axis B t) W p * smoothReciprocal m (W p)) * test B t i p)

def longTest (B : FilamentData) (t m : ℝ) (i : Fin 2) (h : ℝ³ → ℂ) (p : Q) : ℝ :=
  let X := uncurry (B.point t)
  let W := rotatedField B t ∘ X
  (1 - B.cut ‖p.2‖) * ⟪test B t i p, along (axis B t) (h ∘ X) p⟫_ℝ +
    B.cut ‖p.2‖ * ⟪test B t i p, W p * along (axis B t) (regularizedQuotient B t m h ∘ X) p⟫_ℝ

theorem test_smooth {K B t} (H : IsMovingTube K B) (ht : t ∈ Icc 0 B.T) (i : Fin 2) :
    ContDiff ℝ ∞ (test B t i) := by
  let X (p : Q) := (p,t)
  have hc : ContDiff ℝ ∞ X := contDiff_id.prodMk contDiff_const
  have hm : MapsTo X univ (univ ×ˢ Icc 0 B.T) := fun _ _ ↦ ⟨mem_univ _,ht⟩
  have ha := contDiffOn_univ.mp ((LiftGeometry.area_smooth H).comp hc.contDiffOn hm)
  have hf := contDiffOn_univ.mp ((LiftGeometry.translation_smooth H i).comp hc.contDiffOn hm)
  exact ha.smul (contDiff_const.mul hf)

theorem rotatedField_smooth {w K B t} (H : IsStaticBackground w K B t) :
    ContDiff ℝ ∞ (rotatedField B t) :=
  contDiff_const.mul (Regional.slice_smooth H)

theorem regularizedQuotient_smooth {w K B t m} (H : IsStaticBackground w K B t)
    (hm : 0 < m) {h : ℝ³ → ℂ} (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (regularizedQuotient B t m h) :=
  hh.mul ((smoothReciprocal_smooth hm).comp (rotatedField_smooth H))

theorem testRate_smooth {w K P B μ t m} (H : IsLiftBackground w K P B μ t)
    (hm : 0 < m) (i : Fin 2) : ContDiff ℝ ∞ (testRate B t m i) := by
  have HT := H.toIsRateBackground.toIsStaticBackground
  have hA := horizontal_smooth HT
  have hT := test_smooth H.toIsMovingTube H.scales.2.2.2.2.2.2.2.2 i
  have hW := (rotatedField_smooth HT).comp (Regional.point_smooth HT)
  have hd {f : Q → ℂ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (along (axis B t) f) :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply hA
  exact (hd hT).add (((Regional.cut_norm_smooth B).comp contDiff_snd).smul
    ((Complex.conjCLE.contDiff.comp ((hd hW).mul ((smoothReciprocal_smooth hm).comp hW))).mul hT))

theorem along_axis_pullback {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {g : ℝ³ → ℂ} (p : Q) (hg : DifferentiableAt ℝ g (B.point t p.1 p.2)) :
    along (axis B t) (g ∘ uncurry (B.point t)) p =
      Regional.jac B t p • fderiv ℝ g (B.point t p.1 p.2) (B.tangent t p.1) := by
  change along (axis B t) (uncurry fun u z ↦ g (B.point t u z)) p = _
  rw [axis,along_horizontal_eq (g := fun u z ↦ g (B.point t u z))
    (hg.comp p ((Regional.point_smooth H.toIsRateBackground.toIsStaticBackground).differentiable (by simp) p))]
  exact axialSection_pullback H p.1 p.2 hg

theorem test_zero {B : FilamentData} {t : ℝ} (hR : 0 < B.R)
    (i : Fin 2) {p : Q} (hp : 15 / 64 * B.R ≤ ‖p.2‖) : test B t i p = 0 := by
  unfold test FilamentData.translation
  rw [Matching.cutoff_zero (by positivity : 0 < B.R / 4) (by linarith : 15 / 16 * (B.R / 4) ≤ ‖p.2‖)]
  simp

set_option maxHeartbeats 800000 in
theorem moment_deriv_axial {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {h : ℝ³ → ℂ} (hh : ContDiff ℝ ∞ h) (i : Fin 2) (s : ℝ) :
    deriv (fun u ↦ B.symplecticMoment t h u i) s =
      ∫ y in ball 0 B.R, along (axis B t) (fun p ↦ ⟪test B t i p,h (B.point t p.1 p.2)⟫_ℝ) (s,y) := by
  let F (p : Q) := ⟪test B t i p,h (B.point t p.1 p.2)⟫_ℝ
  let D (p : Q) := fderiv ℝ F p (1,0)
  let A (p : Q) := fderiv ℝ F p (0,Exterior.quarterTurn p.2)
  have hR := LiftGeometry.radius_pos H.toIsMovingTube
  have hF : ContDiff ℝ ∞ F :=
    (test_smooth H.toIsMovingTube H.scales.2.2.2.2.2.2.2.2 i).inner ℝ
      (hh.comp (Regional.point_smooth H.toIsRateBackground.toIsStaticBackground))
  have hD : Continuous D := (hF.continuous_fderiv (by simp)).clm_apply continuous_const
  have hrotC : Continuous Exterior.quarterTurn := by
    rw [← funext normalRotation_eq]
    exact normalRotation.continuous
  have hA : Continuous A := (hF.continuous_fderiv (by simp)).clm_apply
    (continuous_const.prodMk (hrotC.comp continuous_snd))
  have hEq : (fun u ↦ B.symplecticMoment t h u i) = fun u ↦ ∫ y in ball 0 B.R, F (u,y) := by
    funext u
    apply setIntegral_congr_fun measurableSet_ball
    intro y _
    exact (real_inner_smul_left ..).symm
  have hI : HasDerivAt (fun u ↦ ∫ y in ball 0 B.R, F (u,y))
      (∫ y in ball 0 B.R, D (s,y)) s :=
    disc_hasDerivAt_integral (F := fun u y ↦ F (u,y)) (D := fun u y ↦ D (u,y))
      hF.continuous hD (fun u y ↦ by
        have h := (hF.differentiable (by simp) (u,y)).hasFDerivAt.comp_hasDerivAt u
          ((hasDerivAt_id u).prodMk (hasDerivAt_const u y))
        exact h) s
  rw [hEq,hI.deriv]
  have hzero (y : ℝ²) (hy : 15 / 64 * B.R < ‖y‖) : A (s,y) = 0 := by
    have H₀ : F =ᶠ[𝓝 (s,y)] fun _ ↦ 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_snd.norm).mem_nhds hy] with p hp
      simp only [F,test_zero hR i hp.le,inner_zero_left]
    rw [show A (s,y) = fderiv ℝ F (s,y) (0,Exterior.quarterTurn y) from rfl,H₀.fderiv_eq]
    exact congrArg (fun L : Q →L[ℝ] ℝ ↦ L (0,Exterior.quarterTurn y))
      (fderiv_const_apply (𝕜 := ℝ) (x := (s,y)) (0 : ℝ))
  have hAc : HasCompactSupport (fun y ↦ F (s,y)) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : ℝ²) (15 / 64 * B.R)) (by
      intro y hy
      have hy' : 15 / 64 * B.R < ‖y‖ := lt_of_not_ge (fun hh ↦ hy (mem_closedBall_zero_iff.mpr hh))
      have hz := test_zero (t := t) hR i (p := (s,y)) hy'.le
      change ⟪test B t i (s,y),h (B.point t s y)⟫_ℝ = 0
      rw [hz,inner_zero_left])
  have hrot : (∫ y in ball 0 B.R, A (s,y)) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy ↦
      hzero y (by
        have hh : B.R ≤ ‖y‖ := le_of_not_gt (fun hz ↦ hy (mem_ball_zero_iff.mpr hz))
        linarith only [hh,hR]))]
    have hEqA (y : ℝ²) : A (s,y) = angularDeriv (fun z ↦ F (s,z)) y := by
      unfold A angularDeriv
      have hh := ((hF.differentiable (by simp) (s,y)).hasFDerivAt.comp y
        ((hasFDerivAt_const s y).prodMk (hasFDerivAt_id y))).fderiv
      change fderiv ℝ (fun z ↦ F (s,z)) y = _ at hh
      rw [hh]
      rfl
    simp_rw [hEqA]
    exact angular_integral_zero (hF.comp (contDiff_prodMk_right s)) hAc
  let κ := frameConnection (B.e₁ · t) (B.e₂ · t) s
  have ha (y : ℝ²) : along (axis B t) F (s,y) = D (s,y) - κ * A (s,y) := by
    rw [show F = uncurry (fun u z ↦ F (u,z)) from rfl,axis,
      along_horizontal_eq (g := fun u z ↦ F (u,z)) (hF.differentiable (by simp) (s,y))]
    have h₁ := ((hF.differentiable (by simp) (s,y)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s y))).deriv
    have h₂ := ((hF.differentiable (by simp) (s,y)).hasFDerivAt.comp y
      ((hasFDerivAt_const s y).prodMk (hasFDerivAt_id y))).fderiv
    change deriv (fun u ↦ F (u,y)) s = D (s,y) at h₁
    change fderiv ℝ (fun z ↦ F (s,z)) y = _ at h₂
    unfold horizontalDeriv angularDeriv
    rw [h₁,h₂]
    rfl
  have hAx : (fun y ↦ along (axis B t) (fun p ↦ ⟪test B t i p,h (B.point t p.1 p.2)⟫_ℝ) (s,y)) =
      (fun y ↦ D (s,y) - κ * A (s,y)) := funext ha
  rw [hAx,integral_sub,integral_const_mul,hrot,mul_zero,sub_zero]
  · exact ((hD.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  · exact (((hA.comp (continuous_const.prodMk continuous_id)).const_mul κ).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall

theorem quotient_eventually {w K B t m} (_H : IsStaticBackground w K B t)
    (hm : 0 < m) (hlower : ∀ x, B.r₁ ≤ B.dist t x → m ≤ ‖B.V x t‖)
    (h : ℝ³ → ℂ) {x : ℝ³} (hx : B.r₁ < B.dist t x) :
    regularizedQuotient B t m h =ᶠ[𝓝 x] quotient (B.V · t) h := by
  filter_upwards [(isOpen_lt continuous_const (Metric.continuous_infDist_pt _)).mem_nhds hx] with z hz
  have hn : m ≤ ‖rotatedField B t z‖ := by
    simpa only [rotatedField,norm_mul,Complex.norm_I,one_mul] using hlower z (le_of_lt hz)
  rw [regularizedQuotient,smoothReciprocal_eq hm hn,quotient,div_eq_mul_inv,rotatedField]

set_option maxHeartbeats 650000 in
theorem testRate_split {w K P B μ t m} (H : IsLiftBackground w K P B μ t)
    (hm : 0 < m) (hlower : ∀ x, B.r₁ ≤ B.dist t x → m ≤ ‖B.V x t‖)
    {h : ℝ³ → ℂ} (hh : ContDiff ℝ ∞ h) (i : Fin 2) (p : Q)
    (hp : ‖p.2‖ < Regional.radius B) :
    along (axis B t) (fun p ↦ ⟪test B t i p,h (B.point t p.1 p.2)⟫_ℝ) p =
      longTest B t m i h p + ⟪testRate B t m i p,h (B.point t p.1 p.2)⟫_ℝ := by
  let X := uncurry (B.point t)
  let W := rotatedField B t ∘ X
  let Q₀ := regularizedQuotient B t m h ∘ X
  let T := test B t i
  let d := axis B t
  let x := X p
  let α := B.cut ‖p.2‖
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have hX := Regional.point_smooth Hs
  have hT := test_smooth H.toIsMovingTube H.scales.2.2.2.2.2.2.2.2 i
  have hW := (rotatedField_smooth Hs).comp hX
  have hQ := (regularizedQuotient_smooth Hs hm hh).comp hX
  rw [show (fun p ↦ ⟪test B t i p,h (B.point t p.1 p.2)⟫_ℝ) = fun p ↦ ⟪T p,(h ∘ X) p⟫_ℝ from rfl,
    along_inner (hT.differentiable (by simp) p) ((hh.comp hX).differentiable (by simp) p)]
  change ⟪along d T p,h x⟫_ℝ + ⟪T p,along d (h ∘ X) p⟫_ℝ =
    (1 - α) * ⟪T p,along d (h ∘ X) p⟫_ℝ + α * ⟪T p,W p * along d Q₀ p⟫_ℝ +
      ⟪along d T p + α • (star (along d W p * smoothReciprocal m (W p)) * T p), h x⟫_ℝ
  rw [inner_add_left,real_inner_smul_left]
  by_cases hα : α = 0
  · rw [hα,sub_zero,one_mul,zero_mul,add_zero,zero_mul,add_zero,add_comm]
  have hr : B.r₁ < ‖p.2‖ := lt_of_not_ge (fun hr ↦ hα (Regional.cut_zero Hs (norm_nonneg _) hr))
  have hx : B.r₁ < B.dist t x := by
    change B.r₁ < B.dist t (B.point t p.1 p.2)
    rwa [Regional.dist_point Hs p.1 hp]
  have hwq : (fun q ↦ W q * Q₀ q) =ᶠ[𝓝 p] (h ∘ X) := by
    have hopen : IsOpen {z : ℝ³ | B.r₁ < B.dist t z} :=
      isOpen_lt continuous_const (Metric.continuous_infDist_pt _)
    filter_upwards [(hX.continuous.continuousAt.eventually (hopen.mem_nhds hx))] with q hq
    have hhq : m ≤ ‖rotatedField B t (X q)‖ := by
      have hq' : B.r₁ ≤ B.dist t (X q) := le_of_lt hq
      simpa only [rotatedField,norm_mul,Complex.norm_I,one_mul] using hlower (X q) hq'
    have hne := norm_ne_zero_iff.mp (hm.trans_le hhq).ne'
    dsimp only [W,Q₀,Function.comp_apply,regularizedQuotient]
    rw [smoothReciprocal_eq hm hhq]
    field_simp [hne]
  have hder : along d (h ∘ X) p =
      W p * along d Q₀ p + (along d W p * smoothReciprocal m (W p)) * h x := by
    calc
      _ = along d (fun q ↦ W q * Q₀ q) p := by unfold along; rw [hwq.fderiv_eq]
      _ = _ := by
        rw [along_mul (hW.differentiable (by simp) p) (hQ.differentiable (by simp) p)]
        change W p * along d Q₀ p + along d W p * Q₀ p = _
        rw [show Q₀ p = h x * smoothReciprocal m (W p) from rfl]
        ring
  have hconj (z u v : ℂ) : ⟪star z * u,v⟫_ℝ = ⟪u,z * v⟫_ℝ := by
    simp [Complex.mul_re,Complex.mul_im]
    ring
  have hinner := congrArg (fun q : ℂ ↦ ⟪T p,q⟫_ℝ) hder
  rw [inner_add_right] at hinner
  rw [hconj]
  linarith only [congrArg (α * ·) hinner]

theorem longTest_continuous {w K P B μ t m} (H : IsLiftBackground w K P B μ t)
    (hm : 0 < m) {h : ℝ³ → ℂ} (hh : ContDiff ℝ ∞ h) (i : Fin 2) :
    Continuous (longTest B t m i h) := by
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have hX := Regional.point_smooth Hs
  have hT := test_smooth H.toIsMovingTube H.scales.2.2.2.2.2.2.2.2 i
  have hd := horizontal_smooth Hs
  have hs {f : Q → ℂ} (hf : ContDiff ℝ ∞ f) : Continuous (along (axis B t) f) :=
    (hf.continuous_fderiv (by simp)).clm_apply hd.continuous
  have hcut : Continuous (fun p : Q ↦ B.cut ‖p.2‖) :=
    ((Regional.cut_norm_smooth B).comp contDiff_snd).continuous
  exact ((continuous_const.sub hcut).mul (hT.continuous.inner (hs (hh.comp hX)))).add
    (hcut.mul (hT.continuous.inner (((rotatedField_smooth Hs).comp hX).continuous.mul
      (hs ((regularizedQuotient_smooth Hs hm hh).comp hX)))))

theorem moment_deriv_split {w K P B μ t m} (H : IsLiftBackground w K P B μ t)
    (hm : 0 < m) (hlower : ∀ x, B.r₁ ≤ B.dist t x → m ≤ ‖B.V x t‖)
    {h : ℝ³ → ℂ} (hh : ContDiff ℝ ∞ h) (i : Fin 2) (s : ℝ) :
    deriv (fun u ↦ B.symplecticMoment t h u i) s =
      (∫ y in ball 0 B.R, longTest B t m i h (s,y)) +
        ∫ y in ball 0 B.R, ⟪testRate B t m i (s,y),h (B.point t s y)⟫_ℝ := by
  rw [moment_deriv_axial H hh]
  have Hs := H.toIsRateBackground.toIsStaticBackground
  let X := uncurry (B.point t)
  have hX := Regional.point_smooth Hs
  have hL := longTest_continuous H hm hh i
  have hK : Continuous (fun p : Q ↦ ⟪testRate B t m i p,h (X p)⟫_ℝ) :=
    (testRate_smooth H hm i).continuous.inner (hh.comp hX).continuous
  have hI {F : Q → ℝ} (hf : Continuous F) : IntegrableOn (fun y ↦ F (s,y)) (ball 0 B.R) :=
    (((hf.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _))).mono_set ball_subset_closedBall
  change _ = (∫ y in ball 0 B.R, longTest B t m i h (s,y)) +
    ∫ y in ball 0 B.R, ⟪testRate B t m i (s,y),h (X (s,y))⟫_ℝ
  rw [← integral_add (hI hL) (hI hK)]
  apply setIntegral_congr_fun measurableSet_ball
  intro y hy
  exact testRate_split H hm hlower hh i (s,y) ((mem_ball_zero_iff.mp hy).trans (by
    rw [Regional.radius,LiftGeometry.radius_eq]
    linarith [LiftGeometry.radius_pos H.toIsMovingTube]))

end GPFilament.SymplecticDeriv

end
