/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.RelativePhaseLift

/-! # The transverse derivative after removal of the winding and phase jet -/

@[expose] public noncomputable section

open MeasureTheory Set Function Filter
open scoped ContDiff InnerProductSpace Real Topology ComplexConjugate Matrix

namespace GPFilament.RelativePhase

open NormalKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def puncturedDisc (ρ : ℝ) : Set ℝ² := {z | 0 < ‖z‖ ∧ ‖z‖ < ρ}

theorem puncturedDisc_open (ρ : ℝ) : IsOpen (puncturedDisc ρ) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

def polarUnit (z : ℝ²) : ℂ := planeToComplex z / (‖z‖ : ℂ)

theorem polarUnit_norm {z : ℝ²} (hz : 0 < ‖z‖) : ‖polarUnit z‖ = 1 := by
  rw [polarUnit,norm_div,norm_planeToComplex,Complex.norm_real,Real.norm_of_nonneg hz.le,div_self hz.ne']

theorem polarUnit_nonzero {z : ℝ²} (hz : 0 < ‖z‖) : polarUnit z ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [polarUnit_norm hz]; norm_num)

theorem polarUnit_smooth : ContDiffOn ℝ ∞ polarUnit {z : ℝ² | 0 < ‖z‖} := by
  let V : Set ℝ² := {z | 0 < ‖z‖}
  have hr : ContDiffOn ℝ ∞ (fun z : ℝ² ↦ ‖z‖⁻¹) V :=
    ((contDiff_id.contDiffOn (s := V)).norm ℝ fun z hz ↦ norm_pos_iff.mp hz).inv (fun _ hz ↦ hz.ne')
  have H : ContDiffOn ℝ ∞ (fun y ↦ planeToComplex y * ((‖y‖⁻¹:ℝ):ℂ)) V :=
    planeToComplex.contDiff.contDiffOn.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn hr)
  refine H.congr fun y _ ↦ ?_
  rw [polarUnit,div_eq_mul_inv,Complex.ofReal_inv]

theorem norm_hasFDeriv {z : ℝ²} (hz : 0 < ‖z‖) :
    HasFDerivAt (fun y : ℝ² ↦ ‖y‖) (‖z‖⁻¹ • innerSL ℝ z) z := by
  have H := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.sqrt (pow_ne_zero _ hz.ne')
  rw [Real.sqrt_sq hz.le] at H
  have he : (fun y : ℝ² ↦ Real.sqrt (‖y‖^2)) = fun y ↦ ‖y‖ := by
    funext y
    rw [Real.sqrt_sq (norm_nonneg y)]
  rw [he] at H
  refine H.congr_fderiv ?_
  ext w
  simp [smul_eq_mul, div_eq_mul_inv, mul_inv_rev, mul_left_comm, mul_assoc]

theorem polarUnit_derivative {z : ℝ²} (hz : 0 < ‖z‖) :
    ∃ D : ℝ² →L[ℝ] ℂ, HasFDerivAt polarUnit D z ∧
      ∀ w, D w = Complex.I * (⟪polarField z,w⟫_ℝ : ℂ) * polarUnit z := by
  let n := ‖z‖
  have H := planeToComplex.hasFDerivAt.mul
    (Complex.ofRealCLM.hasFDerivAt.comp z
      ((hasDerivAt_inv hz.ne').comp_hasFDerivAt z (norm_hasFDeriv hz)))
  have he : (fun y : ℝ² ↦ planeToComplex y * (Complex.ofRealCLM ∘ (fun q : ℝ² ↦ ‖q‖⁻¹)) y) =
      polarUnit := by
    funext y
    simp [polarUnit,div_eq_mul_inv]
  change HasFDerivAt (fun y : ℝ² ↦ planeToComplex y * (Complex.ofRealCLM ∘ (fun q : ℝ² ↦ ‖q‖⁻¹)) y) _ z at H
  rw [he] at H
  refine ⟨_,H,fun w ↦ ?_⟩
  change planeToComplex z * (((-(n^2)⁻¹) * (n⁻¹ * ⟪z,w⟫_ℝ) : ℝ) : ℂ) +
    ((n⁻¹ : ℝ) : ℂ) * planeToComplex w = _
  rw [polarUnit,polarField,real_inner_smul_left,innerPlane,innerPlane]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [planeToComplex_apply,planeToComplex_apply]
  dsimp [n] at *
  have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
  have hn2 : ‖z‖^2 = z 0^2+z 1^2 := by rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  push_cast
  field_simp [hn]
  apply Complex.ext
  · simp [Complex.mul_re, Complex.mul_im, pow_two]
    linear_combination w 0 * hn2
  · simp [Complex.mul_re, Complex.mul_im, pow_two]
    linear_combination w 1 * hn2

theorem polar_curvature_identity {z : ℝ²} (hz : 0 < ‖z‖) (k w : ℝ²) :
    ⟪k,z⟫_ℝ * ⟪polarField z,w⟫_ℝ - ⟪rotPlane k,w⟫_ℝ =
      -⟪rotPlane k,z⟫_ℝ * (‖z‖ ^ 2)⁻¹ * ⟪z,w⟫_ℝ := by
  rw [polarField,real_inner_smul_left]
  simp only [innerPlane,rotPlane,Matrix.cons_val_zero,Matrix.cons_val_one]
  field_simp [hz.ne']
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  ring

theorem phaseJet_derivative {L lam : ℝ} (hL : 0 < L) {c e₁ e₂ : ℝ → ℝ³}
    (h : IsFramedCurve lam c e₁ e₂) (s : ℝ) {z : ℝ²} (hz : 0 < ‖z‖) :
    ∃ D : ℝ² →L[ℝ] ℝ, HasFDerivAt (phaseJet L lam c e₁ e₂ s) D z ∧
      ∀ w, D w =
        ⟪biotSavartMain L lam c e₁ e₂ s z, columns (e₁ s) (e₂ s) w⟫_ℝ - ⟪polarField z,w⟫_ℝ := by
  let k := normalCurvature lam c e₁ e₂ s
  let N := columns (e₁ s) (e₂ s)
  let A := innerSL ℝ (rotPlane k)
  let T := (innerSL ℝ (loopField L c s)).comp N
  let r := ‖z‖
  have hlog := (norm_hasFDeriv hz).log hz.ne'
  have G : HasFDerivAt (fun y : ℝ² ↦ Real.log (L*lam/‖y‖)) (- (r⁻¹ • (r⁻¹ • innerSL ℝ z))) z := by
    have H := hlog.const_sub (Real.log (L*lam))
    apply H.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with y hy
    exact Real.log_div (mul_pos hL h.pos).ne' hy.ne'
  have H := ((A.hasFDerivAt.mul G).add T.hasFDerivAt).const_mul (1/2:ℝ)
  have H' : HasFDerivAt (phaseJet L lam c e₁ e₂ s) _ z := H
  refine ⟨_,H',fun w ↦ ?_⟩
  change (1/2:ℝ) * (⟪rotPlane k,z⟫_ℝ * -(r⁻¹*(r⁻¹*⟪z,w⟫_ℝ)) +
    Real.log (L*lam/r) * ⟪rotPlane k,w⟫_ℝ + ⟪loopField L c s,N w⟫_ℝ) = _
  let a := (1 + ⟪k,z⟫_ℝ / 2) • polarField z + ((Real.log (L*lam/r) - 1)/2) • rotPlane k
  change _ = ⟪N a + (1/2:ℝ) • loopField L c s,N w⟫_ℝ - ⟪polarField z,w⟫_ℝ
  have hN : ⟪N a,N w⟫_ℝ = ⟪a,w⟫_ℝ := by
    rw [columns_apply (e₁ s) (e₂ s) w,inner_add_right,real_inner_smul_right,real_inner_smul_right]
    change w 0 * ⟪a 0 • e₁ s + a 1 • e₂ s,e₁ s⟫_ℝ + w 1 * ⟪a 0 • e₁ s + a 1 • e₂ s,e₂ s⟫_ℝ = _
    rw [(h.normal_coeffs s a).2.1,(h.normal_coeffs s a).2.2,innerPlane]
    ring
  rw [inner_add_left,hN,real_inner_smul_left]
  simp only [a,inner_add_left,real_inner_smul_left]
  have he := polar_curvature_identity hz k w
  change ⟪k,z⟫_ℝ * ⟪polarField z,w⟫_ℝ - ⟪rotPlane k,w⟫_ℝ =
    -⟪rotPlane k,z⟫_ℝ * (r^2)⁻¹ * ⟪z,w⟫_ℝ at he
  rw [← inv_pow] at he
  linear_combination -(1/2:ℝ) * he

def correctedPhase (L lam : ℝ) (c e₁ e₂ : ℝ → ℝ³) (s : ℝ) (z : ℝ²) : ℂ :=
  loopPhase L c (tubePoint c e₁ e₂ s z) * conj (polarUnit z) * unitExp (-phaseJet L lam c e₁ e₂ s z)

def normalError (L lam : ℝ) (c e₁ e₂ : ℝ → ℝ³) (s : ℝ) (z : ℝ²) : ℝ² :=
  readComponents (e₁ s) (e₂ s)
    (loopBiotSavart L c (tubePoint c e₁ e₂ s z) - biotSavartMain L lam c e₁ e₂ s z)

theorem correctedPhase_norm {L lam : ℝ} (hL : 0 < L) {c e₁ e₂ : ℝ → ℝ³}
    (hf : IsFramedCurve lam c e₁ e₂) (hp : Periodic c L) (s : ℝ) {z : ℝ²}
    (hz : 0 < ‖z‖) (hx : ∀ t, tubePoint c e₁ e₂ s z ≠ c t) :
    ‖correctedPhase L lam c e₁ e₂ s z‖ = 1 := by
  have he : tubePoint c e₁ e₂ s z ∈ (range c)ᶜ := fun ⟨t,ht⟩ ↦ hx t ht.symm
  simp [correctedPhase,(SolidAngle.phase_curve_local hL hf.smooth hp).2 _ he |>.1,
    polarUnit_norm hz,unitExp_norm]

theorem correctedPhase_deriv {L lam : ℝ} (hL : 0 < L) {c e₁ e₂ : ℝ → ℝ³}
    (hf : IsFramedCurve lam c e₁ e₂) (hp : Periodic c L) (s : ℝ) {z : ℝ²}
    (hz : 0 < ‖z‖) (hx : ∀ t, tubePoint c e₁ e₂ s z ≠ c t) :
    ∃ D : ℝ² →L[ℝ] ℂ, HasFDerivAt (correctedPhase L lam c e₁ e₂ s) D z ∧
      ∀ w, D w = Complex.I * (⟪normalError L lam c e₁ e₂ s z,w⟫_ℝ : ℂ) *
        correctedPhase L lam c e₁ e₂ s z := by
  let x := tubePoint c e₁ e₂ s z
  let N := columns (e₁ s) (e₂ s)
  let U := loopPhase L c
  have hx' : x ∈ (range c)ᶜ := fun ⟨t,ht⟩ ↦ hx t ht.symm
  have hs := SolidAngle.phase_curve_local hL hf.smooth hp
  have hUd := ((hs.1 x hx').contDiffAt ((SolidAngle.exterior_open hL hf.smooth.continuous hp).mem_nhds hx')).differentiableAt
    (by simp)
  have hTd : HasFDerivAt (tubePoint c e₁ e₂ s) N z := by
    have he : tubePoint c e₁ e₂ s = fun y ↦ c s + N y := by
      funext y
      simp only [tubePoint, N,columns_apply,add_assoc]
    rw [he]
    exact N.hasFDerivAt.const_add (c s)
  obtain ⟨Dp,hpD,hpa⟩ := polarUnit_derivative hz
  obtain ⟨Dj,hjD,hja⟩ := phaseJet_derivative hL hf s hz
  have hG := hUd.hasFDerivAt.comp z hTd
  have hC := Complex.conjLIE.toContinuousLinearEquiv.hasFDerivAt.comp z hpD
  have hE := ((Complex.ofRealCLM.hasFDerivAt.comp z hjD.neg).const_mul Complex.I).cexp
  have H := (hG.mul hC).mul hE
  have H' : HasFDerivAt (correctedPhase L lam c e₁ e₂ s) _ z := H
  refine ⟨_,H',fun w ↦ ?_⟩
  change (U x * conj (polarUnit z)) * (unitExp (-phaseJet L lam c e₁ e₂ s z) *
      (Complex.I * (((-(Dj w)) : ℝ) : ℂ))) +
    unitExp (-phaseJet L lam c e₁ e₂ s z) *
      (U x * conj (Dp w) + conj (polarUnit z) * fderiv ℝ U x (N w)) = _
  rw [hpa,hja,(hs.2 x hx').2,map_mul,map_mul,Complex.conj_I,Complex.conj_ofReal]
  have he : ⟪normalError L lam c e₁ e₂ s z,w⟫_ℝ =
      ⟪loopBiotSavart L c x,N w⟫_ℝ - ⟪biotSavartMain L lam c e₁ e₂ s z,N w⟫_ℝ := by
    simp only [normalError,readComponents_apply,innerPlane,Matrix.cons_val_zero,Matrix.cons_val_one,
      inner_sub_left]
    rw [show N w = w 0 • e₁ s + w 1 • e₂ s from rfl,inner_add_right,inner_add_right,
      real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,real_inner_smul_right]
    ring
  rw [he]
  change _ = Complex.I * _ * (U x * conj (polarUnit z) * unitExp (-phaseJet L lam c e₁ e₂ s z))
  dsimp only [U,N] at *
  push_cast
  ring

end GPFilament.RelativePhase

end
