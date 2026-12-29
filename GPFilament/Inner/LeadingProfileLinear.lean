/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.LeadingProfileBase
public import GLSolvability.Proof.ModeRemainder.FiniteDirichlet

@[expose] public noncomputable section

open MeasureTheory Set Filter Function InnerProductSpace
open scoped ContDiff InnerProductSpace Laplacian Topology Matrix

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace LeadingProfile

private def directional (v : ℝ²) (f : ℝ² → ℂ) (x : ℝ²) : ℂ := fderiv ℝ f x v

private theorem partial_mul {f g : ℝ² → ℂ} {x v : ℝ²}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    directional v (fun x ↦ f x * g x) x = directional v f x * g x + f x * directional v g x := by
  change directional v (f * g) x = _
  simpa [directional, add_comm, mul_comm, smul_eq_mul] using
    congrArg (fun D : ℝ² →L[ℝ] ℂ ↦ D v) (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv

private theorem partial_twice {f : ℝ² → ℂ} {x v : ℝ²} (hf : ContDiffAt ℝ 2 f x) :
    iteratedFDeriv ℝ 2 f x ![v,v] = directional v (directional v f) x := by
  rw [iteratedFDeriv_two_apply]
  have H := (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp x
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  exact congrArg (fun D : ℝ² →L[ℝ] ℂ ↦ D v) H.fderiv |>.symm

theorem laplacian_mul {f g : ℝ² → ℂ} {x : ℝ²}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (b : OrthonormalBasis (Fin 2) ℝ ℝ²) :
    Δ (fun x ↦ f x * g x) x = Δ f x * g x + f x * Δ g x +
      2 * ∑ j, fderiv ℝ f x (b j) * fderiv ℝ g x (b j) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b, laplacian_eq_iteratedFDeriv_orthonormalBasis _ b,
    laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  let v := b j
  rw [partial_twice (hf.mul hg), partial_twice hf, partial_twice hg]
  have hd := hf.differentiableAt (by norm_num)
  have he := hg.differentiableAt (by norm_num)
  have hdf : DifferentiableAt ℝ (directional v f) x :=
    (ContinuousLinearMap.apply ℝ ℂ v).differentiableAt.comp x
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))
  have hdg : DifferentiableAt ℝ (directional v g) x :=
    (ContinuousLinearMap.apply ℝ ℂ v).differentiableAt.comp x
      ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))
  have H : directional v (fun x ↦ f x * g x) =ᶠ[𝓝 x]
      fun x ↦ directional v f x * g x + f x * directional v g x := by
    filter_upwards [hf.eventually (by norm_num),
      hg.eventually (by norm_num)] with y hy hy'
    exact partial_mul (hy.differentiableAt (by norm_num)) (hy'.differentiableAt (by norm_num))
  change directional v (directional v (fun x ↦ f x * g x)) x = _
  have H' := congrArg (fun D : ℝ² →L[ℝ] ℂ ↦ D v) (H.fderiv_eq (𝕜 := ℝ))
  change directional v (directional v (fun x ↦ f x * g x)) x =
    directional v (fun x ↦ directional v f x * g x + f x * directional v g x) x at H'
  rw [H']
  have Ha := congrArg (fun D : ℝ² →L[ℝ] ℂ ↦ D v) (fderiv_fun_add (hdf.mul he) (hd.mul hdg))
  simp only [add_apply] at Ha
  rw [show directional v (fun x ↦ directional v f x * g x + f x * directional v g x) x = _ from Ha]
  change directional v (fun x ↦ directional v f x * g x) x +
      directional v (fun x ↦ f x * directional v g x) x = _
  rw [partial_mul hdf he, partial_mul hd hdg]
  simp only [directional]
  ring

theorem op_add {w : ℝ → ℝ} {f g : ℝ² → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (y : ℝ²) : GLSolvability.linearizedOp w (f+g) y =
      GLSolvability.linearizedOp w f y + GLSolvability.linearizedOp w g y := by
  have H := (hf.contDiffAt (x := y) |>.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).laplacian_add
    (hg.contDiffAt.of_le (by simp))
  simp only [GLSolvability.linearizedOp, H, Pi.add_apply, inner_add_right, Complex.ofReal_add]
  ring

theorem op_sum {w : ℝ → ℝ} {ι : Type*} (s : Finset ι) (f : ι → ℝ² → ℂ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (y : ℝ²) :
    GLSolvability.linearizedOp w (∑ i ∈ s, f i) y = ∑ i ∈ s, GLSolvability.linearizedOp w (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    change GLSolvability.linearizedOp w (fun _ ↦ 0) y = 0
    simp [GLSolvability.linearizedOp, laplacian_const]
  | insert i s hi ih =>
    have H : ContDiff ℝ ∞ (∑ j ∈ s, f j) := by
      have HH : (∑ j ∈ s, f j) = fun x ↦ ∑ j ∈ s, f j x :=
        funext (fun x ↦ Finset.sum_apply x s f)
      rw [HH]
      exact ContDiff.sum (fun j _ ↦ hf j)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, op_add (hf i) H, ih]

def linearPhase (b : ℝ²) (y : ℝ²) : ℂ := ((1/2:ℝ) * ⟪b,y⟫_ℝ : ℝ)

private theorem linearPhase_smooth (b : ℝ²) : ContDiff ℝ ∞ (linearPhase b) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (innerSL ℝ b).contDiff)

set_option maxHeartbeats 1000000 in
theorem op_linearPhase {w : ℝ → ℝ} (hw : IsVortexProfile w) (b y : ℝ²) :
    GLSolvability.linearizedOp w (fun z ↦ Complex.I * linearPhase b z * vortex w z) y =
      Complex.I * fderiv ℝ (vortex w) y b := by
  let A : ℝ² →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM.comp ((1/2:ℝ) • innerSL ℝ b)
  have hA (z : ℝ²) : A z = Complex.I * linearPhase b z := by simp [A, linearPhase]
  change GLSolvability.linearizedOp w (fun z ↦ Complex.I * linearPhase b z * vortex w z) y = _
  simp_rw [← hA]
  let B := EuclideanSpace.basisFun (Fin 2) ℝ
  have hlapA : Δ (A : ℝ² → ℂ) y = 0 := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ B]
    have HD : fderiv ℝ (A : ℝ² → ℂ) = fun _ ↦ A := funext (fun z ↦ A.fderiv)
    simp [iteratedFDeriv_two_apply, HD]
  have hsum : ∑ j : Fin 2, A (B j) * fderiv ℝ (vortex w) y (B j) =
      (Complex.I / 2) * fderiv ℝ (vortex w) y b := by
    have H := B.sum_repr' b
    have H' := congrArg (fun z ↦ fderiv ℝ (vortex w) y z) H
    simp only [map_sum, map_smul] at H'
    rw [← H', Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hA, linearPhase, real_inner_comm (B j) b]
    simp [Complex.real_smul]
    ring
  have hi : ⟪vortex w y,A y * vortex w y⟫_ℝ = 0 := by
    rw [hA, Complex.inner, linearPhase]
    rw [show Complex.I * ((1/2:ℝ) * ⟪b,y⟫_ℝ : ℝ) * vortex w y * starRingEnd ℂ (vortex w y) =
      Complex.I * ((1/2:ℝ) * ⟪b,y⟫_ℝ : ℝ) * (vortex w y * starRingEnd ℂ (vortex w y)) by ring,
      Complex.mul_conj]
    simp [Complex.mul_re,Complex.mul_im]
  unfold GLSolvability.linearizedOp
  change Δ (fun z ↦ A z * vortex w z) y + ((1 - ‖vortex w y‖^2 : ℝ) : ℂ) * (A y * vortex w y) -
    2 * (⟪vortex w y,A y * vortex w y⟫_ℝ : ℂ) * vortex w y = _
  have hA2 : ContDiffAt ℝ 2 (A : ℝ² → ℂ) y := A.contDiff.contDiffAt
  have hW2 : ContDiffAt ℝ 2 (vortex w) y := hw.contDiff_vortex.contDiffAt.of_le (by simp)
  rw [laplacian_mul hA2 hW2 B, hlapA, zero_mul, zero_add, A.fderiv, hsum, hi]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, sub_zero]
  linear_combination A y * hw.laplacian_vortex y

def field (w : ℝ → ℝ) (k b : ℝ²) (y : ℝ²) : ℂ :=
  Complex.I * (leadingPhase k b y : ℂ) * vortex w y

theorem field_smooth {w : ℝ → ℝ} (hw : IsVortexProfile w) (k b : ℝ²) : ContDiff ℝ ∞ (field w k b) := by
  have hA : ContDiff ℝ ∞ (fun y : ℝ² ↦ ((k,b),y)) := contDiff_const.prodMk contDiff_id
  have H := phase_smooth.comp hA
  have H' : ContDiff ℝ ∞ (fun y ↦ leadingPhase k b y) := H
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp H')).mul hw.contDiff_vortex

set_option maxHeartbeats 1000000 in
theorem source_split {w : ℝ → ℝ} (hw : IsVortexProfile w) (R : ℝ) (k b y : ℝ²) :
    leadingSource w R k b y =
      GLSolvability.linearizedOp w (corePhase w b) y + leadingSource w R k 0 y := by
  let L (z : ℝ²) := Complex.I * linearPhase b z * vortex w z
  have hL : ContDiff ℝ ∞ L := (contDiff_const.mul (linearPhase_smooth b)).mul hw.contDiff_vortex
  have hA : ContDiff ℝ ∞ (fun y : ℝ² ↦ (b,y)) := contDiff_const.prodMk contDiff_id
  have hc' := (core_smooth w hw).comp hA
  have hc : ContDiff ℝ ∞ (corePhase w b) := hc'
  have he : field w k b = corePhase w b + (L + field w k 0) := by
    funext z
    simp [field, corePhase, leadingPhase, linearPhase, L]
    ring
  have hK := field_smooth hw k 0
  have hm : ContDiff ℝ ∞ (L + field w k 0) := hL.add hK
  have hl : GLSolvability.linearizedOp w L y = Complex.I * fderiv ℝ (vortex w) y b := op_linearPhase hw b y
  change GLSolvability.linearizedOp w (field w k b) y - _ - _ =
    GLSolvability.linearizedOp w (corePhase w b) y + (GLSolvability.linearizedOp w (field w k 0) y - _ - _)
  rw [he, op_add hc hm, op_add hL hK, hl]
  simp only [zero_add,map_add]
  ring

set_option maxHeartbeats 1000000 in
theorem source_curvature {w : ℝ → ℝ} (hw : IsVortexProfile w) (R : ℝ) (k y : ℝ²) :
    leadingSource w R k 0 y = ∑ i, (k i : ℂ) * leadingSource w R (EuclideanSpace.single i 1) 0 y := by
  let e (i : Fin 2) := (EuclideanSpace.single i 1 : ℝ²)
  have hk : k = k 0 • e 0 + k 1 • e 1 := by ext j; fin_cases j <;> simp [e]
  have hJ : rotPlane k = k 0 • rotPlane (e 0) + k 1 • rotPlane (e 1) := by
    conv_lhs => rw [hk]
    rw [projection_rot_add, projection_rot_smul, projection_rot_smul]
  have hf : field w k 0 = k 0 • field w (e 0) 0 + k 1 • field w (e 1) 0 := by
    funext z
    simp [field, leadingPhase, hJ, inner_add_left, real_inner_smul_left, Complex.real_smul]
    ring
  have hd : fderiv ℝ (vortex w) y k =
      k 0 • fderiv ℝ (vortex w) y (e 0) + k 1 • fderiv ℝ (vortex w) y (e 1) := by
    conv_lhs => rw [hk]
    rw [map_add,map_smul,map_smul]
  rw [Fin.sum_univ_two]
  unfold leadingSource
  change GLSolvability.linearizedOp w (field w k 0) y - _ - _ =
    (k 0 : ℂ) * (GLSolvability.linearizedOp w (field w (e 0) 0) y - _ - _) +
      (k 1 : ℂ) * (GLSolvability.linearizedOp w (field w (e 1) 0) y - _ - _)
  have h0 : ContDiff ℝ ∞ (k 0 • field w (e 0) 0) := (field_smooth hw (e 0) 0).const_smul (k 0)
  have h1 : ContDiff ℝ ∞ (k 1 • field w (e 1) 0) := (field_smooth hw (e 1) 0).const_smul (k 1)
  rw [hf, op_add h0 h1,
    GLSolvability.linearizedOp_smul ((field_smooth hw (e 0) 0).contDiffAt.of_le (by simp)),
    GLSolvability.linearizedOp_smul ((field_smooth hw (e 1) 0).contDiffAt.of_le (by simp)), hd, hJ]
  simp only [zero_add, smul_add, map_add, map_smul, Complex.real_smul]
  change _ = (k 0 : ℂ) * (GLSolvability.linearizedOp w (field w (e 0) 0) y -
      Complex.I * ((coreConstant w R : ℂ) * fderiv ℝ (vortex w) y (rotPlane (e 0))) -
      fderiv ℝ (vortex w) y (e 0)) +
    (k 1 : ℂ) * (GLSolvability.linearizedOp w (field w (e 1) 0) y -
      Complex.I * ((coreConstant w R : ℂ) * fderiv ℝ (vortex w) y (rotPlane (e 1))) -
      fderiv ℝ (vortex w) y (e 1))
  ring

end LeadingProfile

open LeadingProfile

/-- I2: the leading source is smooth, linear in the curvature and in `b`, and its part with `b` is the image of the core phase. -/
theorem leadingSource_linear {w : ℝ → ℝ} (hw : IsVortexProfile w) (R : ℝ) :
    ContDiff ℝ ∞ (fun p : (ℝ² × ℝ²) × ℝ² ↦ leadingSource w R p.1.1 p.1.2 p.2) ∧
      ∀ k b y, leadingSource w R k b y = GLSolvability.linearizedOp w (corePhase w b) y + ∑ i, (k i : ℂ) * leadingSource w R (EuclideanSpace.single i 1) 0 y := by
  refine ⟨source_smooth hw R,fun k b y ↦ ?_⟩
  rw [source_split hw, source_curvature hw]

end GPFilament
