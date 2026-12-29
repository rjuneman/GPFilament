/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateRemainderMap
public import GPFilament.Curve.CoordinateNormalFourier
public import GPFilament.Curve.CoordinateScalarActions
public import GPFilament.Curve.CoordinateAmbientRecovery

/-! # Action of the assembled bounded matrix -/

@[expose] public noncomputable section

open Function Set
open scoped ContDiff InnerProductSpace Matrix

namespace GPFilament.Coordinate

open FieldChart FieldRecovery FieldMaps OpMatrix

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℂ²" => EuclideanSpace ℂ (Fin 2)
local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)
local notation "Mat" => OpMatrix ℂ³

variable {L : ℝ} [Fact (0 < L)]

omit [Fact (0 < L)] in
theorem meanProjection_add_apply (V W : ℤ → ℂ³) :
    meanProjection.apply (V+W) = meanProjection.apply V + meanProjection.apply W := by
  funext n
  by_cases hn : n = 0 <;> simp [meanProjection_apply,hn]

omit [Fact (0 < L)] in
theorem assembleRemainder_action (P : RemainderBlocks) {W : ℤ → ℂ³} {B : ℝ}
    (hW : ∀ n, ‖W n‖ ≤ B) (hmean : HasMeanMode W) :
    let E := (loopLiftMatrix L P.liftRow).apply W
    let T := P.liftRow.apply W
    (assembleRemainder L P).apply W =
      meanProjection.apply (P.localNormal.apply W +
        P.localPrimitive.apply ((tangentialPrimitive L).apply T) +
        P.meanTangentNormal.apply (tangentMean.apply W) -
        P.speedNormal.apply (tangentMean.apply T) +
        P.fieldRemainder.apply W + tangentMean.apply (P.tangentOutput.apply E) +
        P.constraintCorrection.apply W - P.loopCoordinates.apply (meanProjection.apply (P.drift.apply E)) +
        P.coordinateRate.apply W) := by
  intro E T
  unfold assembleRemainder meanBlock
  rw [composition_action _ _ hW,composition_action _ _ hW,(hasMeanMode_iff _).mp hmean]
  simp only [add_action _ _ hW,sub_action _ _ hW,composition_action _ _ hW]
  rfl

theorem fourierCoeff_zero_field (n : ℤ) :
    AddCircle.fourierCoeff (toCircle L (fun _ : ℝ ↦ (0 : ℂ))) n = 0 := by
  have h : toCircle L (fun _ : ℝ ↦ (0 : ℂ)) = 0 := toCircle_of_pointwise _ (fun _ ↦ rfl)
  rw [h]
  exact (KernelFourier.coefficient n).map_zero

theorem directionCoeff_split {w : ℝ → ℝ²} (hw : IsSmoothPeriodic L w) (β : ℝ) (n : ℤ) :
    directionCoeff L w β n =
      normalIncl (AddCircle.fourierCoeff (toCircle L (complexComponents ∘ w)) n) +
        tangentCoeff L (fun _ ↦ β) n := by
  have hn := normalProj_directionCoeff hw β n
  have ht := congrFun (directionCoeff_eq_coefficient (L := L) IsSmoothPeriodic.zero β) n
  change directionCoeff L (0 : ℝ → ℝ²) β n = tangentCoeff L (fun _ ↦ β) n at ht
  rw [← hn,← ht]
  ext i
  fin_cases i
  · change directionCoeff L w β n (0 : Fin 2).castSucc =
      (normalIncl (normalProj (directionCoeff L w β n)) + directionCoeff L 0 β n) (0 : Fin 2).castSucc
    rw [PiLp.add_apply,normalIncl_apply,normalProj_apply]
    simp [directionCoeff,fourierCoeff_zero_field]
  · change directionCoeff L w β n (1 : Fin 2).castSucc =
      (normalIncl (normalProj (directionCoeff L w β n)) + directionCoeff L 0 β n) (1 : Fin 2).castSucc
    rw [PiLp.add_apply,normalIncl_apply,normalProj_apply]
    simp [directionCoeff,fourierCoeff_zero_field]
  · simp [directionCoeff]

theorem complexTriple_normal_fourier {w : ℝ → ℝ²} (hw : IsSmoothPeriodic L w) (n : ℤ) :
    AddCircle.fourierCoeff (toCircle L fun s ↦ complexTriple (w s) 0) n =
      normalIncl (AddCircle.fourierCoeff (toCircle L (complexComponents ∘ w)) n) := by
  have h (s : ℝ) : normalIncl (complexComponents (w s)) = complexTriple (w s) 0 := by
    ext i
    fin_cases i
    · exact normalIncl_apply _ 0
    · exact normalIncl_apply _ 1
    · exact normalIncl_last _
  have hwc : IsSmoothPeriodic L (complexComponents ∘ w) :=
    ⟨complexComponents.contDiff.comp hw.smooth,hw.periodic.comp _⟩
  rw [fourierCoeff_normalIncl hwc.smooth.continuous hwc.periodic]
  exact congrArg (fun z : ℝ → ℂ³ ↦ AddCircle.fourierCoeff (toCircle L z) n) (funext h).symm

theorem complexTriple_normal_mean (w : ℝ → ℝ²) :
    HasMeanMode (AddCircle.fourierCoeff (toCircle L fun s ↦ complexTriple (w s) 0)) := by
  let z (s : ℝ) := complexTriple (w s) 0
  intro j hj
  change AddCircle.fourierCoeff (toCircle L z) j 2 = 0
  by_cases h : Continuous z ∧ Periodic z L
  · rw [coefficient_component h.1 h.2]
    exact fourierCoeff_zero_field j
  · have hz : toCircle L z = 0 := by rw [toCircle,dite_eq_right h]
    rw [hz,show AddCircle.fourierCoeff (0 : C(AddCircle L,ℂ³)) j = 0 from (KernelFourier.coefficient j).map_zero]
    rfl

theorem tangentMean_directionCoeff (w : ℝ → ℝ²) (β : ℝ) :
    tangentMean.apply (directionCoeff L w β) = tangentCoeff L (fun _ ↦ β) := by
  have ht := directionCoeff_eq_coefficient (L := L) IsSmoothPeriodic.zero β
  change directionCoeff L (0 : ℝ → ℝ²) β = tangentCoeff L (fun _ ↦ β) at ht
  rw [← ht]
  funext n
  rw [tangentMean_apply]
  by_cases hn : n = 0
  · subst n
    ext i
    fin_cases i <;> simp [directionCoeff,tangentialProjection_apply,fourierCoeff_zero_field]
  · ext i
    fin_cases i <;> simp [directionCoeff,hn,fourierCoeff_zero_field]

theorem coefficients_add_field {f g : ℝ → ℂ³} (hf : IsSmoothPeriodic L f) (hg : IsSmoothPeriodic L g) :
    AddCircle.fourierCoeff (toCircle L (f+g)) =
      AddCircle.fourierCoeff (toCircle L f) + AddCircle.fourierCoeff (toCircle L g) := by
  have he : toCircle L (f+g) = toCircle L f + toCircle L g := by
    exact toCircle_of_pointwise _ fun s ↦ by
      rw [add_apply,toCircle_apply hf.smooth.continuous hf.periodic,toCircle_apply hg.smooth.continuous hg.periodic]
      rfl
  rw [he]
  funext n
  exact (KernelFourier.coefficient n).map_add _ _

theorem fullLoopCoefficients_mean {lam a : ℝ} {Γ e₁ e₂ Y : ℝ → EuclideanSpace ℝ (Fin 3)}
    (F : IsFramedLoop L lam a Γ e₁ e₂) (hY : IsSmoothPeriodic L Y) :
    meanProjection.apply (AddCircle.fourierCoeff (toCircle L (fullLoopComponents lam Γ e₁ e₂ Y))) =
      ambientLoopFourier (L := L) lam Γ e₁ e₂ Y := by
  have hY₀ := variationNormal_smooth_periodic ⟨F.framed.smooth_fst,F.periodic_fst⟩
    ⟨F.framed.smooth_snd,F.periodic_snd⟩ hY
  let T := framedTangent lam Γ
  have hΓ : IsSmoothPeriodic L Γ := ⟨F.framed.smooth,F.periodic⟩
  have hT : IsSmoothPeriodic L T := hΓ.deriv.const_smul _
  have hφ : IsSmoothPeriodic L (fun s ↦ ⟪Y s,T s⟫_ℝ) :=
    ⟨hY.smooth.inner ℝ hT.smooth,fun x ↦ by rw [hY.periodic x,hT.periodic x]⟩
  exact meanProjection_coefficient hY₀ hφ

end GPFilament.Coordinate
