/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.SolidAnglePhase
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! # Gradient and Laplacian for the exterior of one curve -/

@[expose] public noncomputable section

open MeasureTheory Set Function Filter
open scoped ContDiff InnerProductSpace Matrix Laplacian Topology Interval ComplexConjugate

namespace GPFilament

open SolidAngle

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace SolidAngle

open GPFilament.Field

theorem exterior_open {L : ℝ} (hL : 0 < L) {c : ℝ → ℝ³} (hc : Continuous c) (hp : Periodic c L) :
    IsOpen (range c)ᶜ := by
  rw [← hp.image_Icc hL 0,zero_add]
  exact (isCompact_Icc.image hc).isClosed.isOpen_compl

set_option maxHeartbeats 700000 in
theorem phase_curve_local {L : ℝ} (hL : 0 < L) {c : ℝ → ℝ³} (hc : ContDiff ℝ ∞ c)
    (hp : Periodic c L) :
    ContDiffOn ℝ ∞ (loopPhase L c) (range c)ᶜ ∧
      ∀ x ∈ (range c)ᶜ, ‖loopPhase L c x‖ = 1 ∧ ∀ w : ℝ³,
        fderiv ℝ (loopPhase L c) x w = Complex.I * (⟪loopBiotSavart L c x,w⟫_ℝ : ℂ) * loopPhase L c x := by
  let γ (s : ℝ) (_ : ℝ) := c s
  let K : Set ℝ := univ
  let X : Set ℝ³ := (range c)ᶜ
  let ι : ℝ³ → ℝ³ × ℝ := fun x ↦ (x,0)
  have hK : UniqueDiffOn ℝ K := uniqueDiffOn_univ
  have hconv : Convex ℝ K := convex_univ
  have hγ : ContDiffOn ℝ ∞ (uncurry γ) (univ ×ˢ K) := (hc.comp contDiff_fst).contDiffOn
  have hper (t : ℝ) (_ : t ∈ K) : Periodic (γ · t) L := hp
  have H := solid_angle_phase hL hconv hK hγ hper
  have hX : MapsTo ι X (curveExterior K γ) := by
    intro x hx
    change x ∉ range c at hx
    change (0:ℝ) ∈ K ∧ ∀ s, x ≠ c s
    exact ⟨mem_univ 0,fun s hs ↦ hx ⟨s,hs.symm⟩⟩
  have hid : ContDiff ℝ ∞ (fun x : ℝ³ ↦ x) := contDiff_id
  have hzero : ContDiff ℝ ∞ (fun _ : ℝ³ ↦ (0:ℝ)) := contDiff_const
  have hι : ContDiff ℝ ∞ ι := hid.prodMk hzero
  let G (q : ℝ³ × ℝ) := loopPhase L (γ · q.2) q.1
  have hG : ContDiffOn ℝ ∞ G (curveExterior K γ) := H.1
  have hs : ContDiffOn ℝ ∞ (G ∘ ι) X := hG.comp hι.contDiffOn hX
  have heq : G ∘ ι = loopPhase L c := funext fun _ ↦ rfl
  rw [heq] at hs
  refine ⟨hs,fun x hx ↦ ⟨(H.2 (ι x) (hX hx)).1,fun w ↦ ?_⟩⟩
  let A : ℝ³ →L[ℝ] ℝ³ × ℝ := ContinuousLinearMap.inl ℝ ℝ³ ℝ
  have ha : HasFDerivAt ι A x := (hasFDerivAt_id x).prodMk (hasFDerivAt_const (0:ℝ) x)
  have hE : IsOpen X := exterior_open hL hc.continuous hp
  have HH := phase_affine_deriv hL hconv hK hγ hper (p := ι) (p' := A) (J := X)
    (hX hx) ha.hasFDerivWithinAt (fun _ _ ↦ mem_univ _)
  have hh : fderiv ℝ (loopPhase L c) x w =
      fderivWithin ℝ (fun q : ℝ³ × ℝ ↦ loopPhase L (γ · q.2) q.1)
        (curveExterior K γ) (ι x) (w,0) :=
    DFunLike.congr_fun (HH.hasFDerivAt (hE.mem_nhds hx)).fderiv w
  have hd := (H.2 (ι x) (hX hx)).2 (w,0)
  have hz : (fun s ↦ fderivWithin ℝ (γ s) K (0:ℝ) (0:ℝ)) = fun _ ↦ (0:ℝ³) :=
    funext fun _ ↦ map_zero _
  have hRate : loopPhaseRate L c (fun s ↦ fderivWithin ℝ (γ s) K (0:ℝ) (0:ℝ)) x = 0 := by
    rw [hz]
    simp [loopPhaseRate]
  change _ = Complex.I * ((⟪loopBiotSavart L c x,w⟫_ℝ +
    loopPhaseRate L c (fun s ↦ fderivWithin ℝ (γ s) K (0:ℝ) (0:ℝ)) x : ℝ) : ℂ) * loopPhase L c x at hd
  rw [hRate,add_zero] at hd
  exact hh.trans hd

def traceCLM : (ℝ³ →L[ℝ] ℝ³) →L[ℝ] ℝ :=
  ∑ j : Fin 3, (EuclideanSpace.proj j).comp
    (ContinuousLinearMap.apply ℝ ℝ³ (EuclideanSpace.single j 1))

private theorem traceCLM_apply (A : ℝ³ →L[ℝ] ℝ³) :
    traceCLM A = ∑ j : Fin 3, A (EuclideanSpace.single j 1) j := by
  simp [traceCLM]

private theorem source_trace (v b : ℝ³) (hv : v ≠ 0) :
    ∑ j : Fin 3, fderiv ℝ source (v,b) (EuclideanSpace.single j 1,0) j = 0 := by
  have H (j : Fin 3) : cross (EuclideanSpace.single j 1) b j = 0 := by
    fin_cases j <;> simp [crossProduct]
  have hi (j : Fin 3) : ⟪v,EuclideanSpace.single j 1⟫_ℝ = v j := by
    simp [EuclideanSpace.inner_single_right]
  have hd (j : Fin 3) : fderiv ℝ source (v,b) (EuclideanSpace.single j 1,0) j =
      -(3 * v j * (‖v‖^5)⁻¹) * (cross v b) j := by
    rw [source_deriv _ _ (show (v,b) ∈ sourceDomain from hv)]
    change ((‖v‖^3)⁻¹ • (cross (EuclideanSpace.single j 1) b + cross v 0) -
      (3 * ⟪v,EuclideanSpace.single j 1⟫_ℝ * (‖v‖^5)⁻¹) • cross v b) j = _
    simp only [map_zero,add_zero,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,H,mul_zero,zero_sub,hi,neg_mul]
  simp_rw [hd]
  have hzero : ∑ j : Fin 3, v j * (cross v b) j = 0 := by
    simpa [PiLp.inner_apply,Real.inner_apply] using inner_cross_self_left v b
  rw [show (∑ j : Fin 3, -(3 * v j * (‖v‖^5)⁻¹) * (cross v b) j) =
    (-(3*(‖v‖^5)⁻¹))*∑ j : Fin 3, v j * (cross v b) j by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring,hzero,mul_zero]

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
theorem biotSavart_local {L : ℝ} (hL : 0 < L) {c : ℝ → ℝ³} (hc : ContDiff ℝ ∞ c)
    (hp : Periodic c L) :
    ContDiffOn ℝ ∞ (loopBiotSavart L c) (range c)ᶜ ∧
      ∀ x ∈ (range c)ᶜ, traceCLM (fderiv ℝ (loopBiotSavart L c) x) = 0 := by
  let X := (range c)ᶜ
  have hX : IsOpen X := exterior_open hL hc.continuous hp
  let a (x : ℝ³) (s : ℝ) := (x-c s,deriv c s)
  let F (x : ℝ³) (s : ℝ) := source (a x s)
  have ha : ContDiff ℝ ∞ (uncurry a) :=
    (contDiff_fst.sub (hc.comp contDiff_snd)).prodMk ((smooth_deriv hc).comp contDiff_snd)
  have hm : MapsTo (uncurry a) (X ×ˢ [[(0:ℝ),L]]) sourceDomain :=
    fun p h ↦ sub_ne_zero.mpr (fun he ↦ h.1 ⟨p.2,he.symm⟩)
  have hF : ContDiffOn ℝ ∞ (uncurry F) (X ×ˢ [[(0:ℝ),L]]) :=
    source_smooth.comp ha.contDiffOn hm
  have hBS : loopBiotSavart L c = fun x ↦ (- (1/2:ℝ)) • ∫ s in (0:ℝ)..L, F x s := by
    funext x
    unfold loopBiotSavart
    rw [show (-(1/2:ℝ)) • (∫ s in (0:ℝ)..L, F x s) =
      (1/2:ℝ) • (∫ s in (0:ℝ)..L, -(F x s)) by rw [intervalIntegral.integral_neg,smul_neg,neg_smul] ]
    congr 1
    apply intervalIntegral.integral_congr
    intro s _
    change (‖x-c s‖^3)⁻¹ • cross (deriv c s) (x-c s) =
      -( (‖x-c s‖^3)⁻¹ • cross (x-c s) (deriv c s))
    rw [Field.cross_flip (deriv c s),smul_neg]
  refine ⟨by rw [hBS]; exact (hF.parametric_intervalIntegral hX).const_smul _,fun x hx ↦ ?_⟩
  rw [hBS]
  have h := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) (hX.mem_nhds hx)
    (hF.of_le (show (1:ℕ∞ω) ≤ ∞ by simp))
  have hh : HasFDerivAt (fun x ↦ -(1/2:ℝ) • ∫ s in (0:ℝ)..L, F x s)
      (-(1/2:ℝ) • ∫ s in (0:ℝ)..L, fderiv ℝ (F · s) x) x := h.const_smul (-(1/2:ℝ))
  rw [hh.fderiv,map_smul]
  have HE (s : ℝ) :
      fderiv ℝ (F · s) x = (fderiv ℝ source (a x s)).comp (ContinuousLinearMap.inl ℝ ℝ³ ℝ³) := by
    have hu : a x s ∈ sourceDomain := sub_ne_zero.mpr (fun he ↦ hx ⟨s,he.symm⟩)
    have H := ((source_smooth _ hu).contDiffAt (sourceDomain_open.mem_nhds hu)).differentiableAt (by simp)
    have hp₁ : HasFDerivAt (fun y : ℝ³ ↦ y-c s) (ContinuousLinearMap.id ℝ ℝ³) x := by
      have h := (hasFDerivAt_id (𝕜 := ℝ) x).sub (hasFDerivAt_const (c s) x)
      have heq : (id - (fun _ : ℝ³ ↦ c s)) = (fun y ↦ y-c s) := by
        funext y
        rw [Pi.sub_apply,id_eq]
      rw [heq,sub_zero] at h
      exact h
    have hp₂ : HasFDerivAt (fun y ↦ a y s) (ContinuousLinearMap.inl ℝ ℝ³ ℝ³) x :=
      hp₁.prodMk (hasFDerivAt_const (deriv c s) x)
    exact (H.hasFDerivAt.comp x hp₂).fderiv
  have hi : IntervalIntegrable (fun s ↦ fderiv ℝ (F · s) x) volume 0 L := by
    simp_rw [HE]
    have hcA : Continuous (a x) :=
      (continuous_const.sub hc.continuous).prodMk (smooth_deriv hc).continuous
    have H := (source_smooth.fderiv_of_isOpen sourceDomain_open (m := ∞) (by simp)).continuousOn
    have H' := H.comp_continuous hcA (fun s ↦ show a x s ∈ sourceDomain from
      sub_ne_zero.mpr (fun he ↦ hx ⟨s,he.symm⟩))
    exact (((ContinuousLinearMap.compL ℝ ℝ³ (ℝ³×ℝ³) ℝ³).flip
      (ContinuousLinearMap.inl ℝ ℝ³ ℝ³)).continuous.comp H').intervalIntegrable _ _
  rw [← traceCLM.intervalIntegral_comp_comm hi]
  have hz (s : ℝ) : traceCLM (fderiv ℝ (F · s) x) = 0 := by
    rw [HE,traceCLM_apply]
    exact source_trace _ _ (sub_ne_zero.mpr fun he ↦ hx ⟨s,he.symm⟩)
  simp_rw [hz,intervalIntegral.integral_zero,smul_zero]

end SolidAngle

set_option maxHeartbeats 600000 in
/-- The phase gradient is the Biot–Savart field. The local real angle is harmonic. -/
theorem loopPhase_curve {L : ℝ} (hL : 0 < L) {c : ℝ → ℝ³} (hc : ContDiff ℝ ∞ c) (hp : Periodic c L) {x : ℝ³} (hx : ∀ s, x ≠ c s) :
    phaseGradient (loopPhase L c) x = loopBiotSavart L c x ∧
      Δ (loopPhase L c) x = -((‖loopBiotSavart L c x‖ ^ 2 : ℝ) : ℂ) * loopPhase L c x ∧
      ∑ j : Fin 3, fderiv ℝ (loopBiotSavart L c) x (EuclideanSpace.single j 1) j = 0 := by
  let X := (range c)ᶜ
  have hX : IsOpen X := exterior_open hL hc.continuous hp
  have hxX : x ∈ X := fun ⟨s,hs⟩ ↦ hx s hs.symm
  let f := loopPhase L c
  let B := loopBiotSavart L c
  have hf := phase_curve_local hL hc hp
  have hB := biotSavart_local hL hc hp
  have hdiv : ∑ j : Fin 3, fderiv ℝ B x (EuclideanSpace.single j 1) j = 0 := by
    simpa only [traceCLM_apply] using hB.2 x hxX
  have hd (y : ℝ³) (hy : y ∈ X) (j : Fin 3) :
      fderiv ℝ f y (EuclideanSpace.single j 1) = Complex.I * (B y j : ℂ) * f y := by
    rw [(hf.2 y hy).2,EuclideanSpace.inner_single_right]
    simp [B,f]
  refine ⟨?_,?_,hdiv⟩
  · ext j
    unfold phaseGradient
    change (conj (f x) * fderiv ℝ f x (EuclideanSpace.single j 1)).im / ‖f x‖^2 = _
    rw [hd x hxX j,(hf.2 x hxX).1,one_pow,div_one]
    have hn : conj (f x) * f x = 1 := by
      rw [Complex.conj_mul', (hf.2 x hxX).1]
      norm_num
    rw [show conj (f x) * (Complex.I * (B x j : ℂ) * f x) =
        (Complex.I * (B x j : ℂ)) * (conj (f x) * f x) by ring,hn,mul_one]
    simp [Complex.mul_im,B]
  · have Hf := (hf.1 x hxX).contDiffAt (hX.mem_nhds hxX)
    have HB := (hB.1 x hxX).contDiffAt (hX.mem_nhds hxX)
    have h2 (j : Fin 3) :
        iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single j 1,EuclideanSpace.single j 1] =
          Complex.I * (fderiv ℝ B x (EuclideanSpace.single j 1) j : ℂ) * f x -
            ((B x j : ℂ)^2)*f x := by
      have hdf := Hf.differentiableAt_iteratedFDeriv (m := 1) (by simp)
      rw [hdf.iteratedFDeriv_succ_apply_left']
      have ht : Fin.tail ![EuclideanSpace.single j (1:ℝ),EuclideanSpace.single j 1] =
          ![EuclideanSpace.single j 1] := by
        funext i
        fin_cases i
        rfl
      rw [ht]
      simp only [Matrix.cons_val_zero]
      have hEq : (fun y ↦ iteratedFDeriv ℝ 1 f y ![EuclideanSpace.single j 1]) =ᶠ[𝓝 x]
          (fun y ↦ Complex.I * (B y j : ℂ) * f y) := by
        filter_upwards [hX.mem_nhds hxX] with y hy
        rw [iteratedFDeriv_one_apply]
        exact hd y hy j
      rw [hEq.fderiv_eq]
      let A : ℝ³ →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj j)
      have Hd := ((A.hasFDerivAt.comp x (HB.differentiableAt (by simp)).hasFDerivAt).const_mul
        Complex.I).mul (Hf.differentiableAt (by simp)).hasFDerivAt
      have H := DFunLike.congr_fun Hd.fderiv (EuclideanSpace.single j 1)
      change fderiv ℝ (fun y ↦ Complex.I * (B y j : ℂ) * f y) x (EuclideanSpace.single j 1) =
        (Complex.I * (B x j : ℂ)) * fderiv ℝ f x (EuclideanSpace.single j 1) +
          f x * (Complex.I * (fderiv ℝ B x (EuclideanSpace.single j 1) j : ℂ)) at H
      rw [H]
      rw [hd x hxX j]
      ring_nf
      linear_combination ((B x j : ℂ)^2*f x)*Complex.I_sq
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin 3) ℝ)]
    simp only [EuclideanSpace.basisFun_apply,h2,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,
      ← Complex.ofReal_sum,hdiv,Complex.ofReal_zero,mul_zero,zero_mul,zero_sub,neg_mul,
      ← Complex.ofReal_pow,EuclideanSpace.real_norm_sq_eq,B,f]

end GPFilament

end
