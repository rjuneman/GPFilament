/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateOperatorBlocks

/-! # The Fourier realization of forced tangential recovery -/

@[expose] public noncomputable section

open Function MeasureTheory Set
open scoped ContDiff

namespace GPFilament.Coordinate

open OpMatrix

local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)
local notation "EndC" => (ℂ³ →L[ℂ] ℂ³)
local notation "Mat" => OpMatrix ℂ³

variable {L : ℝ} [Fact (0 < L)]

def tangentCoeff (L : ℝ) [Fact (0 < L)] (f : ℝ → ℝ) : ℤ → ℂ³ :=
  AddCircle.fourierCoeff (toCircle L fun s ↦ complexTriple 0 (f s))

theorem tangentCoeff_bound {f : ℝ → ℝ} (n : ℤ) :
    ‖tangentCoeff L f n‖ ≤ ‖toCircle L (fun s ↦ complexTriple 0 (f s))‖ :=
  KernelFourier.norm_coefficient_le _ _

theorem tangentCoeff_add {f g : ℝ → ℝ} (hf : IsSmoothPeriodic L f) (hg : IsSmoothPeriodic L g) :
    tangentCoeff L (fun s ↦ f s + g s) = tangentCoeff L f + tangentCoeff L g := by
  have hF : IsSmoothPeriodic L (fun s ↦ complexTriple 0 (f s)) :=
    complexTriple_smooth_periodic (y := 0) IsSmoothPeriodic.zero hf
  have hG : IsSmoothPeriodic L (fun s ↦ complexTriple 0 (g s)) :=
    complexTriple_smooth_periodic (y := 0) IsSmoothPeriodic.zero hg
  have h : toCircle L (fun s ↦ complexTriple 0 (f s + g s)) =
      toCircle L (fun s ↦ complexTriple 0 (f s)) + toCircle L (fun s ↦ complexTriple 0 (g s)) := by
    apply toCircle_of_pointwise
    intro s
    rw [add_apply,toCircle_apply hF.smooth.continuous hF.periodic,
      toCircle_apply hG.smooth.continuous hG.periodic]
    ext i
    fin_cases i <;> simp [complexTriple]
  funext n
  exact (congrArg (KernelFourier.coefficient n) h).trans (map_add _ _ _)

theorem tangentCoeff_sub {f g : ℝ → ℝ} (hf : IsSmoothPeriodic L f) (hg : IsSmoothPeriodic L g) :
    tangentCoeff L (fun s ↦ f s - g s) = tangentCoeff L f - tangentCoeff L g := by
  have hF : IsSmoothPeriodic L (fun s ↦ complexTriple 0 (f s)) :=
    complexTriple_smooth_periodic (y := 0) IsSmoothPeriodic.zero hf
  have hG : IsSmoothPeriodic L (fun s ↦ complexTriple 0 (g s)) :=
    complexTriple_smooth_periodic (y := 0) IsSmoothPeriodic.zero hg
  have h : toCircle L (fun s ↦ complexTriple 0 (f s - g s)) =
      toCircle L (fun s ↦ complexTriple 0 (f s)) - toCircle L (fun s ↦ complexTriple 0 (g s)) := by
    apply toCircle_of_pointwise
    intro s
    rw [sub_apply,toCircle_apply hF.smooth.continuous hF.periodic,
      toCircle_apply hG.smooth.continuous hG.periodic]
    ext i
    fin_cases i <;> simp [complexTriple]
  funext n
  exact (congrArg (KernelFourier.coefficient n) h).trans (map_sub _ _ _)

theorem tangentMean_action_coeff {f : ℝ → ℝ} (hf : IsSmoothPeriodic L f) :
    tangentMean.apply (tangentCoeff L f) = tangentCoeff L (fun _ ↦ circleMean L f) := by
  let z (s : ℝ) := complexTriple 0 (f s)
  have hz : IsSmoothPeriodic L z := complexTriple_smooth_periodic
    (y := 0) ⟨contDiff_const,fun _ ↦ rfl⟩ hf
  have hmean : meanProjection.apply (tangentCoeff L f) = tangentCoeff L (fun _ ↦ circleMean L f) :=
    (meanProjection_coefficient (y := (0 : ℝ → EuclideanSpace ℝ (Fin 2))) IsSmoothPeriodic.zero hf).trans
      (directionCoeff_eq_coefficient IsSmoothPeriodic.zero _)
  rw [← hmean]
  funext n
  rw [tangentMean_apply,meanProjection_apply]
  have hzero (i : Fin 3) (hi : i ≠ 2) : AddCircle.fourierCoeff (toCircle L z) n i = 0 := by
    rw [coefficient_component hz.smooth.continuous hz.periodic]
    have he : (fun s ↦ z s i) = 0 := by
      funext s
      fin_cases i <;> simp_all [z,complexTriple]
    rw [he,show toCircle L (0 : ℝ → ℂ) = 0 from toCircle_of_pointwise _ (fun _ ↦ rfl),
      ← KernelFourier.coefficient_apply,map_zero]
  have hproj : normalProj (AddCircle.fourierCoeff (toCircle L z) n) = 0 := by
    ext i
    rw [normalProj_apply]
    fin_cases i
    · exact hzero 0 (by decide)
    · exact hzero 1 (by decide)
  by_cases hn : n = 0
  · rw [ite_eq_left hn,ite_eq_left hn,tangentialProjection_apply]
    ext i
    fin_cases i
    · exact (hzero 0 (by decide)).symm
    · exact (hzero 1 (by decide)).symm
    · rfl
  · rw [ite_eq_right hn,ite_eq_right hn]
    change (0 : ℂ³) = normalIncl (normalProj (AddCircle.fourierCoeff (toCircle L z) n))
    rw [hproj,map_zero]

theorem scalarTangential_action {a f : ℝ → ℝ} (ha : IsSmoothPeriodic L a) (hf : IsSmoothPeriodic L f) :
    (multiplyField (L := L) (scalarTangential ∘ a)).apply (tangentCoeff L f) =
      tangentCoeff L (fun s ↦ a s * f s) := by
  have hA : ContDiff ℝ ∞ (scalarTangential ∘ a) := scalarTangential_smooth.comp ha.smooth
  have hz : IsSmoothPeriodic L (fun s ↦ complexTriple 0 (f s)) :=
    complexTriple_smooth_periodic (y := 0) IsSmoothPeriodic.zero hf
  unfold tangentCoeff
  rw [multiplyField,multiplication_action (hA.of_le (by simp)) (ha.periodic.comp _) hz]
  simp_rw [Function.comp_apply,scalarTangential_apply]

theorem centerMatrix_action {d f : ℝ → ℝ} (hd : IsSmoothPeriodic L d) (hf : IsSmoothPeriodic L f) :
    (centeredMatrix (multiplyField (L := L) (scalarTangential ∘ (fun s ↦ d s / circleMean L d)))).apply
      (tangentCoeff L f) = tangentCoeff L (centerWithDensity L d f) := by
  have hD : IsSmoothPeriodic L (fun s ↦ d s / circleMean L d) :=
    ⟨hd.smooth.div_const _,fun s ↦ by rw [hd.periodic s]⟩
  have hunit : IsSmoothPeriodic L (fun _ ↦ circleMean L f) := ⟨contDiff_const,fun _ ↦ rfl⟩
  let D := multiplyField (L := L) (scalarTangential ∘ (fun s ↦ d s / circleMean L d))
  have hsub (n : ℤ) : (centeredMatrix D).apply (tangentCoeff L f) n =
      tangentCoeff L f n - (composition D tangentMean).apply (tangentCoeff L f) n := by
    unfold centeredMatrix OpMatrix.apply
    apply ((summable_action identity (tangentCoeff_bound (L := L) (f := f)) n).of_norm.tsum_sub
      (summable_action (composition D tangentMean) (tangentCoeff_bound (L := L) (f := f)) n).of_norm).trans
    rw [← OpMatrix.apply,identity_action]
  have hmul := scalarTangential_action hD hunit
  have hprod : IsSmoothPeriodic L (fun s ↦ d s / circleMean L d * circleMean L f) :=
    ⟨hD.smooth.mul contDiff_const,fun s ↦ by rw [hd.periodic s]⟩
  funext n
  rw [hsub,composition_action _ _ (tangentCoeff_bound (L := L) (f := f)),tangentMean_action_coeff hf]
  change tangentCoeff L f n - D.apply (tangentCoeff L fun _ ↦ circleMean L f) n = _
  rw [hmul,← Pi.sub_apply,← tangentCoeff_sub hf hprod]
  congr 2
  funext s
  dsimp only [centerWithDensity]
  ring

/-- The Fourier matrix recovers the forced tangential coefficient from the integrated equation. -/
theorem tangentDefectMatrix_action {V : ℤ → ℂ³} {BV : ℝ} (hV : ∀ n, ‖V n‖ ≤ BV)
    {d e φ w η : ℝ → ℝ}
    (hd : IsSmoothPeriodic L d) (he : IsSmoothPeriodic L e) (hφ : IsSmoothPeriodic L φ)
    (hw : IsSmoothPeriodic L w) (hη : IsSmoothPeriodic L η)
    {F G : Mat} (hF : F.apply V = tangentCoeff L φ) (hG : G.apply V = tangentCoeff L w)
    (hsolve : ∀ s, let v := fun x ↦ η x - φ x
      v s + meanPrimitive L (centerWithDensity L d (fun x ↦ e x * v x)) s =
        -circleMean L φ - meanPrimitive L (centerWithDensity L d w) s) :
    let D := multiplyField (L := L) (scalarTangential ∘ (fun s ↦ d s / circleMean L d))
    let E := multiplyField (L := L) (scalarTangential ∘ e)
    ‖tangentConstraintMatrix L D E‖ < 1 →
      (tangentDefectMatrix L D E F G).apply V = tangentCoeff L η := by
  intro D E hsmall
  let v (s : ℝ) := η s - φ s
  let J := tangentialPrimitive L
  let C := centeredMatrix D
  let K := tangentConstraintMatrix L D E
  let A := composition tangentMean F + composition J (composition C G)
  let I := inverseNearIdentity (identity + K)
  have hv : IsSmoothPeriodic L v := ⟨hη.smooth.sub hφ.smooth,fun s ↦ by
    change η (s+L) - φ (s+L) = _
    rw [hη.periodic s,hφ.periodic s]⟩
  have hv' : IsSmoothPeriodic L (fun x ↦ e x * v x) :=
    ⟨he.smooth.mul hv.smooth,fun x ↦ by rw [he.periodic x,hv.periodic x]⟩
  have hc (z : ℝ → ℝ) (hz : IsSmoothPeriodic L z) :
      IsSmoothPeriodic L (centerWithDensity L d z) :=
    ⟨hz.smooth.sub (contDiff_const.mul hd.smooth),fun s ↦ by
      unfold centerWithDensity
      rw [hd.periodic s,hz.periodic s]⟩
  have hp (z : ℝ → ℝ) (hz : IsSmoothPeriodic L z) : IsSmoothPeriodic L (meanPrimitive L z) :=
    ⟨ChartPrimitive.primitive_smooth hz.smooth,ChartPrimitive.primitive_periodic hz.smooth.continuous hz.periodic⟩
  have hK : K.apply (tangentCoeff L v) = tangentCoeff L (meanPrimitive L (centerWithDensity L d fun x ↦ e x * v x)) := by
    unfold K tangentConstraintMatrix
    rw [composition_action _ _ tangentCoeff_bound,composition_action _ _ tangentCoeff_bound]
    rw [show E.apply (tangentCoeff L v) = _ from scalarTangential_action he hv,
      show C.apply (tangentCoeff L fun x ↦ e x * v x) = _ from centerMatrix_action hd hv']
    exact tangentialPrimitive_coefficient IsSmoothPeriodic.zero (hc _ hv')
  have hA : A.apply V = tangentCoeff L (fun _ ↦ circleMean L φ) +
      tangentCoeff L (meanPrimitive L (centerWithDensity L d w)) := by
    unfold A
    rw [add_action _ _ hV,composition_action _ _ hV,composition_action _ _ hV,
      composition_action _ _ hV,hF,hG,tangentMean_action_coeff hφ,
      show C.apply (tangentCoeff L w) = _ from centerMatrix_action hd hw]
    exact congrArg (tangentCoeff L (fun _ ↦ circleMean L φ) + ·)
      (tangentialPrimitive_coefficient IsSmoothPeriodic.zero (hc w hw))
  have h0 : tangentCoeff L (0 : ℝ → ℝ) = 0 := by
    change AddCircle.fourierCoeff (toCircle L (fun _ : ℝ ↦ complexTriple 0 0)) = 0
    have h : toCircle L (fun _ : ℝ ↦ complexTriple 0 0) = 0 := toCircle_of_pointwise _ fun _ ↦ by
      ext i
      fin_cases i <;> simp [complexTriple]
    rw [h]
    funext n
    exact (KernelFourier.coefficient n).map_zero
  have hlin : (identity + K).apply (tangentCoeff L v) = (0 : ℤ → ℂ³) - A.apply V := by
    rw [add_action _ _ tangentCoeff_bound,identity_action,hK,hA]
    let m (s : ℝ) := circleMean L φ + meanPrimitive L (centerWithDensity L d w) s
    have hm : IsSmoothPeriodic L m :=
      (show IsSmoothPeriodic L (fun _ : ℝ ↦ circleMean L φ) from ⟨contDiff_const,fun _ ↦ rfl⟩).add (hp _ (hc _ hw))
    have hsum : tangentCoeff L m =
        tangentCoeff L (fun _ ↦ circleMean L φ) + tangentCoeff L (meanPrimitive L (centerWithDensity L d w)) :=
      tangentCoeff_add ⟨contDiff_const,fun _ ↦ rfl⟩ (hp _ (hc _ hw))
    rw [← tangentCoeff_add hv (hp _ (hc _ hv')),← hsum,← h0,← tangentCoeff_sub IsSmoothPeriodic.zero hm]
    congr 1
    funext s
    specialize hsolve s
    dsimp only [v,m,Pi.add_apply,Pi.zero_apply] at *
    linarith
  have hi : ‖(identity + K) - identity‖ < 1 := by simpa only [add_comm,add_sub_cancel_right] using hsmall
  have hh : tangentCoeff L v = -(composition I A).apply V := by
    have h' := congrArg I.apply hlin
    rw [← composition_action _ _ tangentCoeff_bound,inverseNearIdentity_composition hi,identity_action] at h'
    have hneg : I.apply ((0 : ℤ → ℂ³) - A.apply V) = -I.apply (A.apply V) := by
      rw [zero_sub]
      funext n
      let a := A.apply V
      have h := (summable_action I (apply_bound A hV) n).of_norm.hasSum.neg.tsum_eq
      change (∑' j, I j (n-j) (-a (n-j))) = -(∑' j, I j (n-j) (a (n-j)))
      simpa only [map_neg] using h
    rw [hneg,← composition_action _ _ hV] at h'
    exact h'
  change (F - composition I A).apply V = _
  rw [sub_action _ _ hV,hF,sub_eq_add_neg,← hh,← tangentCoeff_add hφ hv]
  congr 1
  funext s
  dsimp only [v]
  ring

omit [Fact (0 < L)] in
theorem tangentDefectMatrix_translate {a : ℝ} {D E F G D' E' F' G' : Mat}
    (hD : IsTranslate L a D D') (hE : IsTranslate L a E E') (hF : IsTranslate L a F F')
    (hG : IsTranslate L a G G') (hK : ‖tangentConstraintMatrix L D E‖ < 1) :
    IsTranslate L a (tangentDefectMatrix L D E F G) (tangentDefectMatrix L D' E' F' G') := by
  have hi : IsTranslate L a (identity : Mat) identity := diagonal_translate (fun _ ↦ ContinuousLinearMap.id ℂ ℂ³)
    (fun _ ↦ ContinuousLinearMap.norm_id_le) L a
  have hmean := tangentMean_translate L a
  have hJ := tangentialPrimitive_translate (L := L) a
  let τ : Mat →L[ℝ] Mat := translateCLM L a
  have hadd {A A' B B' : Mat} (hA : IsTranslate L a A A') (hB : IsTranslate L a B B') :
      IsTranslate L a (A+B) (A'+B') := by
    have he : A'+B' = τ (A+B) := by
      rw [map_add,show A' = τ A from eq_translate hA,show B' = τ B from eq_translate hB]
    rw [he]
    exact isTranslate_translate _ _ _
  have hsub {A A' B B' : Mat} (hA : IsTranslate L a A A') (hB : IsTranslate L a B B') :
      IsTranslate L a (A-B) (A'-B') := by
    have he : A'-B' = τ (A-B) := by
      rw [map_sub,show A' = τ A from eq_translate hA,show B' = τ B from eq_translate hB]
    rw [he]
    exact isTranslate_translate _ _ _
  have hC : IsTranslate L a (centeredMatrix D) (centeredMatrix D') := hsub hi (composition_translate hD hmean)
  have hk : IsTranslate L a (tangentConstraintMatrix L D E) (tangentConstraintMatrix L D' E') :=
    composition_translate hJ (composition_translate hC hE)
  have hI : IsTranslate L a (identity + tangentConstraintMatrix L D E)
      (identity + tangentConstraintMatrix L D' E') := hadd hi hk
  have hK' : ‖tangentConstraintMatrix L D' E'‖ < 1 := by
    rw [eq_translate hk,norm_translate]
    exact hK
  have h := inverseNearIdentity_translate (by simpa only [add_comm,add_sub_cancel_right] using hK)
    (by simpa only [add_comm,add_sub_cancel_right] using hK') hI
  have hA := composition_translate hmean hF
  have hB := composition_translate hJ (composition_translate hC hG)
  exact hsub hF (composition_translate h (hadd hA hB))

end GPFilament.Coordinate
