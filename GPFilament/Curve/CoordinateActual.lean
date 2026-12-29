/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateJetRates

/-! # The coordinate matrices on smooth graphs -/

@[expose] public noncomputable section

open Function Set
open scoped ContDiff InnerProductSpace Matrix

namespace GPFilament.Coordinate

open FieldChart FieldRecovery FieldMaps

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "ℂ²" => EuclideanSpace ℂ (Fin 2)
local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)
local notation "EndC" => (ℂ³ →L[ℂ] ℂ³)

variable {L : ℝ} [Fact (0 < L)]
variable {r σ R K : ℝ} (S : Solver L r σ (R+1) K)

/-- The value and spatial derivative of the retained input jet for the coordinate maps. -/
def coordinateInput (u : Path L InputJet) : Path L InputJet × Path L InputJet :=
  (cutInput 3 u,shiftRows 3 (by decide) u)

/-- The retained inputs are a bounded linear map of the untruncated jets. -/
def coordinateInputCLM : Path L InputJet →L[ℝ] (Path L InputJet × Path L InputJet) :=
  (ContinuousLinearMap.compLeftContinuous ℝ _ (truncateInputCLM 3)).prod
    (ContinuousLinearMap.compLeftContinuous ℝ _ (shiftedInputCLM 3 (by decide)))

theorem coordinateInputCLM_apply (u : Path L InputJet) : coordinateInputCLM u = coordinateInput u := by
  refine Prod.ext (ContinuousMap.ext fun x ↦ ?_) (ContinuousMap.ext fun x ↦ ?_)
  · exact (cutInput_apply 3 u x).symm
  · exact (superposition_apply (shiftedInput_smooth 3 (by decide)).continuous.continuousOn (fun _ ↦ mem_univ _) x).symm

omit [Fact (0 < L)] in
theorem coordinateInput_cut (u : Path L InputJet) : coordinateInput (cutInput 4 u) = coordinateInput u := by
  refine Prod.ext (ContinuousMap.ext fun x ↦ ?_) (ContinuousMap.ext fun x ↦ ?_)
  · change cutInput 3 (cutInput 4 u) x = cutInput 3 u x
    rw [cutInput_apply,cutInput_apply,cutInput_apply]
    refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)
    · funext i
      by_cases hi : i.val < 3
      · simp [truncateInput,hi,(show i.val < 4 by omega)]
      · simp [truncateInput,hi]
    · funext i j
      by_cases hi : i.val < 3 ∧ j.val < 3
      · simp [truncateInput,hi,(show i.val < 4 ∧ j.val < 3 from ⟨by omega,hi.2⟩)]
      · simp [truncateInput,hi]
  · change shiftRows 3 _ (cutInput 4 u) x = shiftRows 3 _ u x
    rw [shiftRows,shiftRows,
      superposition_apply (shiftedInput_smooth 3 _).continuous.continuousOn (fun _ ↦ mem_univ _),
      superposition_apply (shiftedInput_smooth 3 _).continuous.continuousOn (fun _ ↦ mem_univ _),cutInput_apply]
    exact shiftedInput_cut 3 4 (by decide) (by decide) _

theorem coordinateInput_smooth : ContDiff ℝ ∞ (coordinateInput (L := L)) :=
  contDiffOn_univ.mp ((cutInput_built (L := L) 3).1.prodMk ((shiftRows_built (L := L) 3 (by decide)).1))

theorem coordinateInput_translate (a : ℝ) (u : Path L InputJet) :
    coordinateInput (translateCircle a u) =
      (translateCircle a (coordinateInput u).1,translateCircle a (coordinateInput u).2) := by
  exact Prod.ext ((cutInput_built 3).2 a u (mem_univ _))
    ((shiftRows_built 3 (by decide)).2 a u (mem_univ _))

omit [Fact (0 < L)] in
theorem coordinateInput_actual {a δ 𝔠 β : ℝ} {b : Background} (hb : b.IsSmooth L a)
    {f : ℝ → ℝ²} (hf : ContDiff ℝ ∞ f) (hp : Periodic f L) :
    let p (s : ℝ) := truncateInput 3 (stateJet f β s,backgroundJet b δ 𝔠 s)
    IsSmoothPeriodic L p ∧ coordinateInput (input L b f β δ 𝔠) =
      (toCircle L p,toCircle L (deriv p)) := by
  intro p
  have hp' : IsSmoothPeriodic L p := ⟨(truncateInput_smooth 3).comp (input_smooth hb hf β δ 𝔠),
    (input_periodic hb hp β δ 𝔠).comp (truncateInput 3)⟩
  refine ⟨hp',Prod.ext ?_ ?_⟩
  · symm
    apply toCircle_of_pointwise
    intro s
    rw [coordinateInput,cutInput_apply,input_apply L hb hf hp]
  · symm
    apply toCircle_of_pointwise
    intro s
    change shiftRows 3 (by decide) (input L b f β δ 𝔠) (s : AddCircle L) = deriv p s
    rw [shiftRows, superposition_apply (shiftedInput_smooth 3 (by decide)).continuous.continuousOn (fun _ ↦ mem_univ _),
      input_apply L hb hf hp]
    exact (hasDerivAt_cutInput_jet hb hf β δ 𝔠 3 (by decide) s).deriv.symm

theorem buildCoordinateCorrection_actual {a δ 𝔠 β : ℝ} {b : Background} (hb : b.IsSmooth L a)
    {f : ℝ → ℝ²} (hf : ContDiff ℝ ∞ f) (hp : Periodic f L)
    {u : Path L InputJet} (hu : u = input L b f β δ 𝔠) (hD : u ∈ loopFrameDomain S)
    {A B C : ℝ → EndC} (hv : ∀ s : ℝ, recoveryValues S u (s : AddCircle L) = (A s,B s,C s)) :
    buildCoordinateCorrection S (coordinateInput u).1 (coordinateInput u).2 =
    multiplyField (L := L) A + OpMatrix.composition (multiplyField (L := L) B)
      (OpMatrix.composition (tangentialPrimitive L) (multiplyField (L := L) C)) := by
  let p (s : ℝ) := truncateInput 3 (stateJet f β s,backgroundJet b δ 𝔠 s)
  let q := coordinateInput u
  have hactual : IsSmoothPeriodic L p ∧ q = (toCircle L p,toCircle L (deriv p)) := by
    change IsSmoothPeriodic L p ∧ coordinateInput u = _
    rw [hu]
    exact coordinateInput_actual hb hf hp
  have hU : q.1 ∈ loopFrameDomain S := loopFrameDomain_cutInput S (by decide : 3 ≤ 3) hD
  have hcut : ∀ i, coefficientValue S i q.1 = coefficientValue S i u :=
    coefficientValue_cutInput S (by decide : 3 ≤ 3) hD
  have hpU : toCircle L p ∈ loopFrameDomain S := by simpa only [hactual.2] using hU
  have hcoeff (i : Fin 3) :
      coefficientJet (coefficientValue S i) q.1 q.2 =
        toCircle L fun s ↦ (![A s,B s,C s] i, deriv (fun z ↦ ![A z,B z,C z] i) s) := by
    rw [hactual.2]
    refine coefficientJet_actual (loopFrameDomain_open S) (coefficientValue_built S i).1
      (fun a z hz ↦ ⟨loopFrameDomain_translate S a hz,(coefficientValue_built S i).2 a z hz⟩)
      hactual.1 hpU fun s ↦ ?_
    rw [← show q.1 = toCircle L p from congrArg Prod.fst hactual.2, hcut i, coefficientValue_eval S hv s i]
  change buildCoordinateCorrection S q.1 q.2 = _
  simp only [buildCoordinateCorrection, hcoeff 0,hcoeff 1,hcoeff 2, Matrix.cons_val_zero, Matrix.cons_val_one]
  rfl

theorem loopCoeff_eq_directionCoeff {lam a a₀ : ℝ} {b : Background} (hb : b.IsSmooth L a₀)
    {f y : ℝ → ℝ²} {g η : ℝ → ℝ} (hy : IsSmoothPeriodic L y) (hη : IsSmoothPeriodic L η)
    (F : IsFramedLoop L lam a (b.graph f g) (b.loopFrame L lam f g).1 (b.loopFrame L lam f g).2) :
    let e := b.loopFrame L lam f g
    let X := b.variation y η
    let w := variationNormal e.1 e.2 X
    let γ := circleMean L fun s ↦ ⟪X s, framedTangent lam (b.graph f g) s⟫_ℝ
    b.loopCoeff L lam f g y η = directionCoeff L w γ := by
  intro e X w γ
  have hw : IsSmoothPeriodic L w := variationNormal_smooth_periodic ⟨F.framed.smooth_fst,F.periodic_fst⟩
    ⟨F.framed.smooth_snd,F.periodic_snd⟩ (b.variation_smooth_periodic hb hy hη)
  let z := frameComponents e.1 e.2 X
  have hz : IsSmoothPeriodic L z := by
    refine ⟨?_,fun s ↦ by
      change !₂[(w (s+L) 0 : ℂ),(w (s+L) 1 : ℂ)] = !₂[(w s 0 : ℂ),(w s 1 : ℂ)]
      rw [hw.periodic s]⟩
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℂ)).symm.contDiff.comp
      (contDiff_pi.mpr fun i ↦ ?_)
    fin_cases i
    · exact Complex.ofRealCLM.contDiff.comp ((EuclideanSpace.proj 0 : ℝ² →L[ℝ] ℝ).contDiff.comp hw.smooth)
    · exact Complex.ofRealCLM.contDiff.comp ((EuclideanSpace.proj 1 : ℝ² →L[ℝ] ℝ).contDiff.comp hw.smooth)
  funext n
  have h (i : Fin 2) : AddCircle.fourierCoeff (toCircle L z) n i =
      AddCircle.fourierCoeff (toCircle L fun s ↦ (w s i : ℂ)) n := by
    let P : ℂ² →L[ℂ] ℂ := EuclideanSpace.proj i
    have hp : toCircle L (fun s ↦ (w s i : ℂ)) = ContinuousLinearMap.compLeftContinuous ℂ _ P (toCircle L z) :=
      toCircle_of_pointwise _ fun s ↦ by
        change P (toCircle L z (s : AddCircle L)) = (w s i : ℂ)
        rw [toCircle_apply hz.smooth.continuous hz.periodic]
        fin_cases i <;> rfl
    rw [hp]
    exact (KernelFourier.coefficient_map P (toCircle L z) n).symm
  change !₂[AddCircle.fourierCoeff (toCircle L z) n 0, AddCircle.fourierCoeff (toCircle L z) n 1,
    if n = 0 then (γ : ℂ) else 0] = directionCoeff L w γ n
  rw [h 0,h 1]
  rfl

/-- On chart variations the recovery matrix maps the loop coefficients back to the original direction. -/
theorem recoveryMatrix_chartVariation {lam a a₀ β : ℝ} {b : Background} (hb : b.IsSmooth L a₀)
    {f y : ℝ → ℝ²} {g η : ℝ → ℝ} (hy : IsSmoothPeriodic L y)
    (F : IsFramedLoop L lam a (b.graph f g) (b.loopFrame L lam f g).1 (b.loopFrame L lam f g).2)
    (hη : b.IsChartVariation L f g y β η) :
    let e := b.loopFrame L lam f g
    let T := framedTangent lam (b.graph f g)
    let R := multiplyField (L := L) (frameCorrection b e.1 e.2 T) +
      OpMatrix.composition (multiplyField (L := L) (tangentCorrection b T))
        (OpMatrix.composition (tangentialPrimitive L) (multiplyField (L := L) (liftRow lam (b.graph f g) e.1 e.2)))
    (recoveryMatrix R).apply (b.loopCoeff L lam f g y η) = directionCoeff L y β := by
  intro e T R
  let X := b.variation y η
  let w := variationNormal e.1 e.2 X
  let γ := circleMean L fun s ↦ ⟪X s, T s⟫_ℝ
  have hX := b.variation_smooth_periodic hb hy hη.1
  have hw := variationNormal_smooth_periodic ⟨F.framed.smooth_fst,F.periodic_fst⟩
    ⟨F.framed.smooth_snd,F.periodic_snd⟩ hX
  obtain ⟨μ,hμ⟩ := hη.2.2
  have hEq := F.variation_eq_lift hX hμ
  have hRec := recoveryMatrix_lift hb F hw γ
  dsimp only at hEq hRec
  change X = (fun s ↦ constantSpeedLift L lam (b.graph f g) (frameField e.1 e.2 w) s + γ • T s) at hEq
  rw [loopCoeff_eq_directionCoeff hb hy hη.1 F]
  refine hRec.trans ?_
  rw [← hEq, b.variationCoordinates_eq hb hη.2.1]

end GPFilament.Coordinate
