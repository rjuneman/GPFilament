/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.RegionalTubePhase

/-! # The uncut moving density in the core -/

@[expose] public noncomputable section

open MeasureTheory Set Metric Function Filter InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.Regional

open Moving

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
variable {w : ℝ → ℝ} {K : ℝ} {B : FilamentData} {t : ℝ}

theorem rotateBack_jet (H : IsStaticBackground w K B t) (s : ℝ) {y : ℝ²}
    (hy : ‖y‖ < radius B) :
    HasFDerivAt (rotateBack B t s)
      (((-Complex.I * rotateBack B t s y) • Complex.ofRealCLM).comp
        (fderiv ℝ (fun z ↦ B.Θ s z t) y)) y := by
  have hm : (s,y) ∈ U B := ⟨mem_univ _,mem_ball_zero_iff.mpr hy⟩
  have hs : ContDiff ℝ ∞ (Prod.mk s : ℝ² → ℝ × ℝ²) := contDiff_prodMk_right s
  have hθ : ContDiffAt ℝ ∞ (fun z ↦ B.Θ s z t) y :=
    (H.smooth.1.contDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds hm)).comp y hs.contDiffAt
  have h := (Complex.ofRealCLM.hasFDerivAt.comp y (hθ.differentiableAt (by simp)).hasFDerivAt).const_smul (-Complex.I)
  have he := (Complex.hasStrictDerivAt_exp (-Complex.I * (B.Θ s y t : ℂ))).hasDerivAt
  have hz := (he.hasFDerivAt.restrictScalars ℝ).comp y h
  convert hz using 1
  · rfl
  · ext u
    unfold rotateBack
    simp [ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,smul_eq_mul]
    ring

theorem rotateBack_direction_error (H : IsStaticBackground w K B t) (s : ℝ)
    {h : ℝ³ → ℂ} (hh : ContDiff ℝ ∞ h) {y : ℝ²} (hy : ‖y‖ < radius B) (hr : ‖y‖ ≤ 2*B.r₁)
    (j : Fin 2) :
    let x := B.point t s y
    let u := fun z ↦ rotateBack B t s z * h (B.point t s z)
    let e := EuclideanSpace.single j (1:ℝ)
    ‖fderiv ℝ u y e-rotateBack B t s y*fderiv ℝ h x (normalDirection B t s j)‖
      ≤ B.ε^(7/8:ℝ)*‖h x‖ := by
  dsimp only
  let x := B.point t s y
  let e := EuclideanSpace.single j (1:ℝ)
  let A := fun z ↦ h (B.point t s z)
  have hA : DifferentiableAt ℝ A y :=
    (hh.differentiable (by simp) x).comp y ((H.tube.framed.hasFDerivAt_tubePoint s y).comp
      y (hasFDerivAt_prodMk_right s y)).differentiableAt
  have hrw := rotateBack_jet H s hy
  rw [direction_mul hrw.differentiableAt hA e]
  have hN := normal_direction_derivative H s y (hh.differentiable (by simp) x) j
  change fderiv ℝ A y e = _ at hN
  rw [hN,add_sub_cancel_left,hrw.fderiv]
  have hDir : ‖e‖ = 1 := by
    simpa only [e,EuclideanSpace.basisFun_apply] using (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one j
  have hb := ((fderiv ℝ (fun z ↦ B.Θ s z t) y).le_opNorm e).trans
    (mul_le_mul_of_nonneg_right (H.corePhase s y (mem_closedBall_zero_iff.mpr hr)).1 (norm_nonneg _))
  simp only [hDir,mul_one] at hb
  change ‖(-Complex.I * rotateBack B t s y) * (fderiv ℝ (fun z ↦ B.Θ s z t) y e : ℂ) * h x‖ ≤ _
  simp only [norm_mul,norm_neg,Complex.norm_I,norm_rotateBack,mul_one,one_mul,Complex.norm_real]
  exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

theorem rotated_inner (m a b : ℂ) (hm : ‖m‖ = 1) : ⟪m*a,m*b⟫_ℝ = ⟪a,b⟫_ℝ := by
  have hn : m.re^2 + m.im^2 = 1 := by
    have H := Complex.normSq_eq_norm_sq m
    rw [hm,one_pow,Complex.normSq_apply] at H
    nlinarith only [H]
  simp only [real_inner_complex,Complex.mul_re,Complex.mul_im]
  linear_combination (a.re*b.re+a.im*b.im) * hn

def planarPotential (a u : ℂ) : ℝ := (‖a‖^2-1)*‖u‖^2 + 2*⟪a,u⟫_ℝ^2

theorem abs_potential_change {a b u z : ℂ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (ha : ‖a‖ ≤ 2) (hb : ‖b‖ ≤ 2)
    (hab : ‖a-b‖ ≤ δ) (huz : ‖u-z‖ ≤ δ*‖z‖) :
    |planarPotential a u-planarPotential b z| ≤ 80*δ*‖z‖^2 := by
  have hz : 0 ≤ ‖z‖ := norm_nonneg _
  have hu : ‖u‖ ≤ 2*‖z‖ := by
    have H : ‖u‖ ≤ ‖u-z‖+‖z‖ := by simpa only [sub_add_cancel] using norm_add_le (u-z) z
    linarith only [H,huz,mul_le_of_le_one_left hz hδ']
  have h1 := (abs_norm_sq_diff a b).trans (mul_le_mul hab (by linarith : ‖a‖+‖b‖ ≤ 4)
    (by positivity) hδ)
  have h2 := perturbed_norm_sq hδ hδ' hz le_rfl huz
  have h3 : |‖b‖^2-1| ≤ 3 := abs_le.mpr ⟨by linarith [sq_nonneg ‖b‖],by
    linarith [pow_le_pow_left₀ (norm_nonneg _) hb 2]⟩
  have h4 : |(‖a‖^2-1)*‖u‖^2-(‖b‖^2-1)*‖z‖^2| ≤ 25*δ*‖z‖^2 := by
    rw [show (‖a‖^2-1)*‖u‖^2-(‖b‖^2-1)*‖z‖^2 =
      (‖a‖^2-‖b‖^2)*‖u‖^2+(‖b‖^2-1)*(‖u‖^2-‖z‖^2) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg ‖u‖)]
    have H := mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) hu 2) (sq_nonneg _) (by positivity)
    have H' := mul_le_mul h3 h2 (abs_nonneg _) (by norm_num)
    nlinarith only [H,H']
  let A := ⟪a,u⟫_ℝ
  let B := ⟪b,z⟫_ℝ
  have hA : |A| ≤ 4*‖z‖ := (abs_real_inner_le_norm a u).trans ((mul_le_mul ha hu (norm_nonneg _)
    (by norm_num)).trans_eq (by ring))
  have hB : |B| ≤ 2*‖z‖ := (abs_real_inner_le_norm b z).trans (mul_le_mul_of_nonneg_right hb hz)
  have hAB : |A-B| ≤ 4*δ*‖z‖ := by
    have he : A-B = ⟪a-b,u⟫_ℝ + ⟪b,u-z⟫_ℝ := by dsimp only [A,B]; rw [inner_sub_left (𝕜 := ℝ),inner_sub_right (𝕜 := ℝ)]; ring
    rw [he]
    refine ((abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))).trans ?_
    have H := add_le_add (mul_le_mul hab hu (norm_nonneg _) hδ)
      (mul_le_mul hb huz (norm_nonneg _) (by norm_num))
    nlinarith only [H]
  have h5 : |A^2-B^2| ≤ 24*δ*‖z‖^2 := by
    rw [show A^2-B^2 = (A-B)*(A+B) by ring,abs_mul]
    have hs : |A+B| ≤ 6*‖z‖ := (abs_add_le _ _).trans (by linarith only [hA,hB])
    exact (mul_le_mul hAB hs (abs_nonneg _) (by positivity)).trans_eq (by ring)
  unfold planarPotential
  have he : (‖a‖^2-1)*‖u‖^2 + 2*A^2 - ((‖b‖^2-1)*‖z‖^2+2*B^2) =
      ((‖a‖^2-1)*‖u‖^2-(‖b‖^2-1)*‖z‖^2) + 2*(A^2-B^2) := by ring
  change |(‖a‖^2-1)*‖u‖^2 + 2*A^2 - ((‖b‖^2-1)*‖z‖^2+2*B^2)| ≤ _
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  nlinarith only [h4,h5,mul_nonneg hδ (sq_nonneg ‖z‖)]

theorem raw_sub_long_eq (H : IsStaticBackground w K B t) (h : ℝ³ → ℂ) (s : ℝ) {y : ℝ²}
    (hy : ‖y‖ < radius B) :
    let x := B.point t s y
    let u := rotateBack B t s y * h x
    let A := fderiv ℝ h x
    raw B t h x-‖A (B.tangent t s)‖^2 =
      (‖A (B.e₁ s t)‖^2+‖A (B.e₂ s t)‖^2) + planarPotential (B.v s y t) u -
      B.c * ⟪Complex.I*h x,A (B.Y x t)⟫_ℝ + B.c*B.θ x t*‖h x‖^2 := by
  dsimp only
  let x := B.point t s y
  let u := rotateBack B t s y * h x
  have hn : ‖u‖ = ‖h x‖ := by dsimp only [u]; rw [norm_mul,norm_rotateBack,one_mul]
  have hi : ⟪B.v s y t,u⟫_ℝ = ⟪V B t x,h x⟫_ℝ := by
    rw [← rotateBack_mul_field H s hy]
    exact rotated_inner _ _ _ (norm_rotateBack s y)
  have hN := frame_norm_sq H s (fderiv ℝ h x)
  have hv := norm_V_point H s hy
  change ‖V B t x‖ = ‖B.v s y t‖ at hv
  unfold raw movingDensity planarPotential
  simp only [real_inner_self_eq_norm_sq]
  change ((∑ j, ‖fderiv ℝ h x (EuclideanSpace.single j 1)‖^2) +
      (‖V B t x‖^2-1)*‖h x‖^2 + 2*(⟪V B t x,h x⟫_ℝ * ⟪V B t x,h x⟫_ℝ) -
      B.c/2*(⟪Complex.I*h x,fderiv ℝ h x (B.Y x t)⟫_ℝ + ⟪Complex.I*h x,fderiv ℝ h x (B.Y x t)⟫_ℝ) +
      B.c*B.θ x t*‖h x‖^2) - ‖fderiv ℝ h x (B.tangent t s)‖^2 =
    _ + ((‖B.v s y t‖^2 - 1)*‖u‖^2+2*⟪B.v s y t,u⟫_ℝ^2) - _ + _
  rw [hN,hv,hn,hi]
  ring

theorem transport_core_bound (H : IsStaticBackground w K B t) (h : ℝ³ → ℂ) (s : ℝ) {y : ℝ²}
    (hy : ‖y‖ < radius B) (hr : ‖y‖ ≤ 2*B.r₁) :
    let x := B.point t s y
    let A := fderiv ℝ h x
    |-(B.c * ⟪Complex.I*h x,A (B.Y x t)⟫_ℝ) + B.c*B.θ x t*‖h x‖^2| ≤
      2*B.ε^(7/8:ℝ)*(‖A (B.tangent t s)‖^2+(‖A (B.e₁ s t)‖^2+‖A (B.e₂ s t)‖^2)+‖h x‖^2) := by
  dsimp only
  let x := B.point t s y
  let A := fderiv ℝ h x
  let δ := B.ε^(7/8:ℝ)
  have hδ : 0 ≤ δ := Real.rpow_nonneg (scales H).2.1.le _
  have hc : 0 ≤ B.c := by unfold FilamentData.c; positivity
  have hY : B.c*‖A (B.Y x t)‖ ≤ δ*‖A‖ := by
    have h := mul_le_mul_of_nonneg_left (A.le_opNorm (B.Y x t)) hc
    exact h.trans ((by ring : B.c*(‖A‖*‖B.Y x t‖) = (B.c*‖B.Y x t‖)*‖A‖).le.trans
      (mul_le_mul_of_nonneg_right (H.velocity x) (norm_nonneg _)))
  have ht := H.gauge x (by change B.dist t (B.point t s y) ≤ _; rw [dist_point H s hy]; exact hr)
  have hInner := abs_real_inner_le_norm (Complex.I*h x) (A (B.Y x t))
  rw [norm_mul,Complex.norm_I,one_mul] at hInner
  have hcur : B.c * |⟪Complex.I*h x,A (B.Y x t)⟫_ℝ| ≤ δ*(‖A‖*‖h x‖) :=
    (mul_le_mul_of_nonneg_left hInner hc).trans
      ((by ring : B.c*(‖h x‖*‖A (B.Y x t)‖) = (B.c*‖A (B.Y x t)‖)*‖h x‖).le.trans
        ((mul_le_mul_of_nonneg_right hY (norm_nonneg _)).trans_eq (by ring)))
  have hθ : B.c * |B.θ x t| * ‖h x‖^2 ≤ δ*‖h x‖^2 := mul_le_mul_of_nonneg_right ht (sq_nonneg _)
  have hA := norm_sq_le_frame H s A
  have hY' : δ*(‖A‖*‖h x‖) ≤ δ*((‖A‖^2+‖h x‖^2)/2) :=
    mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (‖A‖-‖h x‖)]) hδ
  change |-(B.c * ⟪Complex.I*h x,A (B.Y x t)⟫_ℝ) + B.c*B.θ x t*‖h x‖^2| ≤ _
  refine (abs_add_le _ _).trans ?_
  simp only [abs_neg,abs_mul,abs_of_nonneg hc,abs_of_nonneg (sq_nonneg ‖h x‖)]
  nlinarith only [hcur,hθ,hY',mul_le_mul_of_nonneg_left hA hδ,
    mul_nonneg hδ (sq_nonneg ‖h x‖),mul_nonneg hδ (sq_nonneg ‖A (B.tangent t s)‖),
    mul_nonneg hδ (sq_nonneg ‖A (B.e₁ s t)‖),mul_nonneg hδ (sq_nonneg ‖A (B.e₂ s t)‖)]

end GPFilament.Regional

end
