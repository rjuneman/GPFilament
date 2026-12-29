/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftStaticCombine
public import GPFilament.Linear.LiftStaticSourceSplit
import GPFilament.Linear.LiftStaticRadialDirections
import GPFilament.Linear.LiftStaticLaplacianAlgebra
import GPFilament.Linear.LiftStaticFormTube
import GPFilament.Linear.LiftTube
import GPFilament.Linear.Lift
import GPFilament.Linear.LiftEnergyTangentBounds

/-! # The estimates for a linear combination of the two constant lifts -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped InnerProductSpace ContDiff Topology Laplacian

namespace GPFilament.StaticLift

open LiftStatic

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²

def basisSource (B : FilamentData) (t : ℝ) (i : Fin 2) (p : Q) : ℂ :=
  (B.area t p.1 p.2 : ℂ) * transverseSource B t (basisLift B t i) p

theorem basisSource_continuous {w K P B μ t} (hw : IsVortexProfile w)
    (H : IsLiftBackground w K P B μ t) (hmod : B.ε ^ (3 / 4 : ℝ) ≤ 1 / 2) (i : Fin 2) :
    ContinuousOn (basisSource B t i) (univ ×ˢ closedBall 0 B.R) := by
  let f := B.lift t (fun _ ↦ EuclideanSpace.single i (1 : ℝ))
  let X := uncurry (B.point t)
  let V := (B.V · t) ∘ X
  let T := tangentDirection B t
  let Tc := smoothTangentDirection B t
  let c (p : Q) := B.cut ‖p.2‖
  let q := f ∘ X
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hR : B.R < Regional.radius B := by rw [Regional.radius,LiftGeometry.radius_eq]; linarith [LiftGeometry.radius_pos H.toIsMovingTube]
  have hX : ContDiff ℝ ∞ X := Regional.point_smooth Hs
  have hV : ContDiff ℝ ∞ V := (Regional.slice_smooth Hs).comp hX
  have hf : ContDiff ℝ ∞ f := lift_contDiff_slice H.toIsMovingTube ht contDiff_const (fun _ ↦ rfl)
  have hq : ContDiff ℝ ∞ q := hf.comp hX
  have hT := smoothTangentDirection_smooth Hs
  have hc : Continuous c := (cut_radial_smooth B).continuous.comp continuous_snd
  have hOp : Continuous (movingOperator B.c (B.V · t) (B.Y · t) (B.θ · t) f ∘ X) :=
    (movingOperator_continuous Hs hf).comp hX.continuous
  have harea : Continuous (uncurry (B.area t)) :=
    (tubeMetric_smooth Hs).continuous.const_mul (speed B.γ t)
  obtain ⟨m,hm,hlower⟩ := Regional.lower_V_off_core hw
  intro p hp
  have hpR := (mem_closedBall_zero_iff.mp hp.2).trans_lt hR
  have heT : Tc =ᶠ[𝓝 p] T := tangentDirection_eq_nhds Hs hpR
  have heD (g : Q → ℂ) : along Tc (along Tc g) =ᶠ[𝓝 p] along T (along T g) := by
    have hu : ∀ᶠ z in 𝓝 p, ∀ᶠ u in 𝓝 z, Tc u = T u := eventually_eventually_nhds.mpr heT
    filter_upwards [heT,hu] with z hz hz'
    unfold along
    rw [hz,(EventuallyEq.fderiv_eq (𝕜 := ℝ) (hz'.mono (fun u hu ↦ congrArg (fderiv ℝ g u) hu)))]
  have hcart : ContinuousAt (cartTransverse B t q) p := by
    have hC : ContinuousAt (fun z ↦ movingOperator B.c (B.V · t) (B.Y · t) (B.θ · t) f (X z) +
        along Tc (along Tc q) z) p :=
      hOp.continuousAt.add
        (along_smooth (X := Tc) hT.contDiffAt (along_smooth (X := Tc) hT.contDiffAt hq.contDiffAt)).continuousAt
    apply hC.congr_of_eventuallyEq
    filter_upwards [heD q,(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hpR] with z hz hzr
    rw [cartTransverse_eq Hs hzr hf,← hz]
    rfl
  have hcorr : ContinuousAt (fun z ↦ (c z : ℂ) * longitudinalCorrection T V q z) p := by
    by_cases hr : ‖p.2‖ < B.r₁
    · apply (show ContinuousAt (fun _ : Q ↦ (0 : ℂ)) p from continuousAt_const).congr_of_eventuallyEq
      filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hr] with z hz
      have hh := Regional.cut_zero Hs (norm_nonneg _) hz.le
      change (B.cut ‖z.2‖ : ℂ) * _ = 0
      rw [hh,Complex.ofReal_zero,zero_mul]
    · have hdist : B.r₁ ≤ B.dist t (X p) := by
        change B.r₁ ≤ B.dist t (B.point t p.1 p.2)
        rw [Regional.dist_point Hs _ hpR]
        exact le_of_not_gt hr
      have hV₀ := norm_ne_zero_iff.mp (hm.trans_le (hlower Hs hmod _ hdist)).ne'
      have hV₀' : V p ≠ 0 := hV₀
      have hInv : ContDiffAt ℂ ∞ (fun z : ℂ ↦ z⁻¹) (V p) := contDiffAt_inv ℂ hV₀'
      have hVi : ContDiffAt ℝ ∞ (fun z ↦ (V z)⁻¹) p :=
        (hInv.restrict_scalars (𝕜 := ℝ)).comp p hV.contDiffAt
      have hquot : ContDiffAt ℝ ∞ (fun z ↦ q z / V z) p := by
        simp_rw [div_eq_mul_inv]
        exact hq.contDiffAt.mul hVi 
      have hDc (g : Q → ℂ) (hg : ContDiffAt ℝ ∞ g p) : ContinuousAt (along T g) p := by
        have hEq : along Tc g =ᶠ[𝓝 p] along T g :=
          heT.mono fun z hz ↦ congrArg (fderiv ℝ g z) hz
        exact (along_smooth hT.contDiffAt hg).continuousAt.congr_of_eventuallyEq hEq.symm
      have hDD : ContinuousAt (along T (along T V)) p :=
        (along_smooth hT.contDiffAt (along_smooth hT.contDiffAt hV.contDiffAt)).continuousAt.congr_of_eventuallyEq (heD V).symm
      have hI : ContinuousAt (fun z ↦ (((along T V z / V z).im : ℝ) : ℂ)) p :=
        Complex.continuous_ofReal.continuousAt.comp (Complex.continuous_im.continuousAt.comp
          ((hDc V hV.contDiffAt).div hV.continuous.continuousAt hV₀'))
      unfold longitudinalCorrection
      exact (Complex.continuous_ofReal.continuousAt.comp hc.continuousAt).mul
        (((hDD.neg).mul hquot.continuousAt).sub
          (((continuousAt_const.mul hI).mul hV.continuous.continuousAt).mul (hDc _ hquot)))
  exact ((Complex.continuous_ofReal.continuousAt.comp harea.continuousAt).mul
    (hcart.add hcorr)).continuousWithinAt

theorem basisSource_zero_near_boundary {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (i : Fin 2) {s : ℝ} {y : ℝ²} (hr : 15 / 64 * B.R < ‖y‖)
    (hy : ‖y‖ < Regional.radius B) : basisSource B t i (s,y) = 0 := by
  let a : ℝ → ℝ² := fun _ ↦ EuclideanSpace.single i 1
  let f := basisLift B t i
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have ht := H.scales.2.2.2.2.2.2.2.2
  have ha : Periodic a B.L := fun _ ↦ rfl
  have he : f =ᶠ[𝓝 (s,y)] (0 : Q → ℂ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_snd.norm).mem_nhds hr,
      (isOpen_lt continuous_snd.norm continuous_const).mem_nhds hy] with q hq hq'
    have hdist : 15 / 64 * B.R ≤ B.dist t (B.point t q.1 q.2) := by
      rw [Regional.dist_point Hs _ hq']
      exact hq.le
    exact ((lift_tube H.toIsMovingTube ht ha).2 _ hdist).2
  unfold basisSource
  rw [transverseSource_congr he]
  have hzero (X : Q → Q) : along X (0 : Q → ℂ) = 0 := by
    funext q
    unfold along
    simp
  have hz (X : Q → Q) : along X (fun _ : Q ↦ (0:ℂ)) = 0 := hzero X
  unfold transverseSource cartTransverse longitudinalCorrection
  simp [hz,hzero]

theorem staticSource_eq {B : FilamentData} {t s : ℝ} {a : ℝ → ℝ²} {y : ℝ²} :
    staticSource B t a s y = a s 0 • basisSource B t 0 (s,y) +
      a s 1 • basisSource B t 1 (s,y) := by
  simp only [staticSource,basisSource,Fin.sum_univ_two,Complex.real_smul]
  ring

theorem staticSource_envelope_of_basis {B : FilamentData} {t M : ℝ} (hM : 0 ≤ M)
    (hε : 0 < B.ε) {a : ℝ → ℝ²} (ha : Continuous a)
    (hcont : ∀ i, ContinuousOn (basisSource B t i) (univ ×ˢ closedBall 0 B.R))
    (hcore : ∀ i s y, ‖y‖ ≤ 2 * B.r₁ → ‖basisSource B t i (s,y)‖ ≤ M * B.c)
    (hext : ∀ i s y, 2 * B.r₁ ≤ ‖y‖ → ‖y‖ ≤ B.R →
      |⟪Complex.I * B.V (B.point t s y) t,basisSource B t i (s,y)⟫_ℝ| ≤ M * staticPhase B.ε ‖y‖ ∧
        |⟪B.V (B.point t s y) t,basisSource B t i (s,y)⟫_ℝ| ≤ M * staticAmplitude B.ε ‖y‖) :
    HasSourceEnvelope B t (staticSource B t a) a (2 * M * B.c)
      (fun r ↦ 2 * M * staticPhase B.ε r) (fun r ↦ 2 * M * staticAmplitude B.ε r) := by
  have hc : 0 ≤ B.c := by unfold FilamentData.c; positivity
  have hcoord (i : Fin 2) (s : ℝ) : |a s i| ≤ ‖a s‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (a s) i
  have ha' (i : Fin 2) : Continuous (fun p : Q ↦ a p.1 i) :=
    (EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ).continuous.comp (ha.comp continuous_fst)
  have hi : ContinuousOn (fun r : ℝ ↦ r⁻¹) (Icc 1 B.R) :=
    continuousOn_id.inv₀ (fun _ hr ↦ (zero_lt_one.trans_le hr.1).ne')
  have hp : ContinuousOn (staticPhase B.ε) (Icc 1 B.R) :=
    (hi.const_mul (B.ε ^ 2)).add ((hi.pow 2).const_mul B.c)
  have hq : ContinuousOn (staticAmplitude B.ε) (Icc 1 B.R) :=
    hi.const_mul (B.ε ^ 2 + B.c)
  have hab (u z₀ z₁ : ℂ) (s : ℝ) {k : ℝ}
      (h₀ : |⟪u,z₀⟫_ℝ| ≤ k) (h₁ : |⟪u,z₁⟫_ℝ| ≤ k) :
      |⟪u,a s 0 • z₀ + a s 1 • z₁⟫_ℝ| ≤ 2 * k * ‖a s‖ := by
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul]
    have h₀' := mul_le_mul (hcoord 0 s) h₀ (abs_nonneg _) (norm_nonneg _)
    have h₁' := mul_le_mul (hcoord 1 s) h₁ (abs_nonneg _) (norm_nonneg _)
    exact (add_le_add h₀' h₁').trans_eq (by ring)
  refine ⟨by positivity,?_,hp.const_mul _,hq.const_mul _,?_,?_,?_⟩
  · simp_rw [staticSource_eq]
    exact ((ha' 0).continuousOn.smul (hcont 0)).add ((ha' 1).continuousOn.smul (hcont 1))
  · intro r hr
    have hr' := zero_lt_one.trans_le hr.1
    unfold staticPhase staticAmplitude
    constructor <;> positivity
  · intro s y hy
    rw [staticSource_eq]
    refine (norm_add_le ..).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    have h₀ := mul_le_mul (hcoord 0 s) (hcore 0 s y hy) (norm_nonneg _) (norm_nonneg _)
    have h₁ := mul_le_mul (hcoord 1 s) (hcore 1 s y hy) (norm_nonneg _) (norm_nonneg _)
    exact (add_le_add h₀ h₁).trans_eq (by ring)
  · intro s y hy hR
    rw [staticSource_eq]
    exact ⟨(hab _ _ _ s (hext 0 s y hy hR).1 (hext 1 s y hy hR).1).trans_eq (by ring),
      (hab _ _ _ s (hext 0 s y hy hR).2 (hext 1 s y hy hR).2).trans_eq (by ring)⟩

end GPFilament.StaticLift

end
