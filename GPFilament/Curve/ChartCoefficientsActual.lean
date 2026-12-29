/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.ChartCoefficientsFields
public import GPFilament.Curve.CoordinateConstraintEval
public import GPFilament.Curve.CoordinateLeading

/-! # Evaluation of the coefficient matrices along an actual graph -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.ChartCoefficients

open Coordinate FieldChart FieldRecovery FieldMaps
open NormalKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "ℂ²" => EuclideanSpace ℂ (Fin 2)
local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)

local instance : CompleteSpace (ℂ² →L[ℂ] ℂ²) := FiniteDimensional.completeSpace ℂ _
local instance : CompleteSpace (ℂ³ →L[ℂ] ℂ³) := FiniteDimensional.completeSpace ℂ _

variable {L : ℝ} [Fact (0 < L)]
variable {r σ R K : ℝ} (S : Solver L r σ (R+1) K)
variable {a δ 𝔠 β lam : ℝ} {b : Background} {f : ℝ → ℝ²} {g : ℝ → ℝ}

/-- The transport coefficient uses the full finite-part field for the tangential subtraction. -/
theorem transportField_eval (hR : 0 < R) (hb : b.IsSmooth L a) (hf : IsSmoothPeriodic L f)
    (hg : IsSmoothPeriodic L g) (h : RecoveredGraph S b f g β lam δ 𝔠) (s : ℝ) :
    let Γ := b.graph f g
    transportField S (retainedField 6 (input L b f β δ 𝔠)) (s : AddCircle L) =
      normalScalar (((liftComponent L lam Γ (loopVelocity L δ 𝔠 lam Γ) s -
        δ * tangentialField L lam Γ s) / (L * lam) : ℝ) : ℂ) := by
  intro Γ
  let u := input L b f β δ 𝔠
  let v := retainedField 6 u
  let x : AddCircle L := s
  have hV : v ∈ ready S := (ready_retainedField_iff S (by decide : 4 ≤ 6) u).mpr h.ready
  have hSp : graphSpeedField S v x = lam := by
    change S.speed (read L (retainedField 6 u)) = lam
    rw [read_retainedField (by decide : 2 ≤ 6),h.speed]
  have hData : FieldVelocity.normalMap S (Coordinate.finitePart L) v =
      FieldVelocity.normalMap S (Coordinate.finitePart L) u := by
    rw [← normalData_cutInput S (show 4 ≤ 4 from le_rfl) hV,
      cutInput_retainedField (by decide : 4 ≤ 6),normalData_cutInput S (show 4 ≤ 4 from le_rfl) h.ready]
  have hA : tangentVelocityField S v x = liftComponent L lam Γ (loopVelocity L δ 𝔠 lam Γ) s := by
    unfold tangentVelocityField
    rw [hData]
    exact tangentVelocityField_eval S hb hf hg hR h s
  have hJ : jets S v = jets S u := by
    rw [← jets_cutInput S (show 4 ≤ 4 from le_rfl) hV.1,
      cutInput_retainedField (by decide : 4 ≤ 6),jets_cutInput S (show 4 ≤ 4 from le_rfl) h.ready.1]
  have hΓ : IsSmoothPeriodic L Γ := ⟨h.framed.framed.smooth,h.framed.periodic⟩
  have hne (s j : ℝ) (hj : j ∈ Field.HalfPeriod L) : dividedDiff Γ s j ≠ 0 :=
    norm_pos_iff.mp ((half_pos (inv_pos.mpr hR)).trans_le (h.chord_lower s j hj))
  have hJ₀ : jets S u = toCircle L (fieldJet Γ) :=
    (toCircle_of_pointwise _ (jets_recovered_eval S hb hf h)).symm
  have hT : graphTangent S v x = lam⁻¹ • deriv Γ s := by
    change (S.speed (read L (retainedField 6 u)))⁻¹ • graphRows S 0 (by decide) (retainedField 6 u) x = _
    rw [read_retainedField (by decide : 2 ≤ 6),h.speed,
      graphRows_retained S (by decide : 0+2 ≤ 6) (by decide) h.ready.1]
    have hr := graphRows_actual S hb hf.smooth hf.periodic rfl h.ready.1 h.graph h.speed
      h.graph_deriv h.point_domain 0 (by decide) s
    rw [iteratedDeriv_one] at hr
    rw [hr]
  have hN : tangentialFinitePart S v x = tangentialField L lam Γ s := by
    rw [tangentialFinitePart,innerField_apply,hJ,hJ₀,(finitePart_eval hΓ hne).2 s,hT]
    rfl
  change transportField S v x = _
  rw [transportField,superposition_apply transportPoint_smooth.continuousOn (fun _ ↦ hV.1.2.1)]
  change transportPoint L (tangentVelocityField S v x,graphDelta v x,tangentialFinitePart S v x,
    graphSpeedField S v x) = _
  rw [hA,graphDelta_retained_eval hb hf,hN,hSp]
  rfl

theorem logarithmicField_eval (hb : b.IsSmooth L a) (hf : IsSmoothPeriodic L f)
    (h : RecoveredGraph S b f g β lam δ 𝔠) (s : ℝ) :
    let e := b.loopFrame L lam f g
    logarithmicField S (retainedField 6 (input L b f β δ 𝔠)) (s : AddCircle L) =
      normalBlock (curvatureLog (normalCurvature lam (b.graph f g) e.1 e.2 s)) := by
  intro e
  have hc : Continuous (normalBlock ∘ curvatureLog) :=
    normalBlock.continuous.comp curvatureLog_smooth.continuous
  rw [logarithmicField,superposition_apply hc.continuousOn (fun _ ↦ mem_univ _)]
  change normalBlock (curvatureLog (loopCurvature S (retainedField 6 (input L b f β δ 𝔠)) (s : AddCircle L))) = _
  rw [loopCurvature_retainedField S (by decide : 3 ≤ 6) h.loopDomain,loopCurvature_actual S hb hf h]

theorem fourierCoeff_map_toCircle {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (A : E →L[ℂ] F)
    {c : ℝ → E} (hc : Continuous c) (hp : Periodic c L) (j : ℤ) :
    AddCircle.fourierCoeff (toCircle L (A ∘ c)) j =
      A (AddCircle.fourierCoeff (toCircle L c) j) := by
  let P := ContinuousLinearMap.compLeftContinuous ℂ (AddCircle L) A
  have he : toCircle L (A ∘ c) = P (toCircle L c) :=
    toCircle_of_pointwise _ fun s ↦ congrArg A (toCircle_apply hc hp s)
  rw [he]
  exact KernelFourier.coefficient_map A (toCircle L c) j

theorem transportMatrix_eval (hR : 0 < R) (hb : b.IsSmooth L a) (hf : IsSmoothPeriodic L f)
    (hg : IsSmoothPeriodic L g) (h : RecoveredGraph S b f g β lam δ 𝔠) (j k : ℤ) :
    let Γ := b.graph f g
    let c (s : ℝ) := (((liftComponent L lam Γ (loopVelocity L δ 𝔠 lam Γ) s -
      δ * tangentialField L lam Γ s) / (L * lam) : ℝ) : ℂ)
    multiplierMatrix (transportField S) (remainderInput (input L b f β δ 𝔠)) j k =
      AddCircle.fourierCoeff (toCircle L c) j • (normalIncl ∘L normalProj) := by
  intro Γ c
  have hΓ := h.framed
  have hne (s j : ℝ) (hj : j ∈ Field.HalfPeriod L) : dividedDiff Γ s j ≠ 0 :=
    norm_pos_iff.mp ((half_pos (inv_pos.mpr hR)).trans_le (h.chord_lower s j hj))
  have hA := ambientLiftComponent_smooth_periodic hΓ hne δ 𝔠
  have hN := tangentialField_continuous_periodic hΓ hne
  have hsub : Continuous (fun s ↦ (liftComponent L lam Γ (loopVelocity L δ 𝔠 lam Γ) s -
      δ * tangentialField L lam Γ s) / (L * lam)) :=
    (hA.smooth.continuous.sub (hN.1.const_mul δ)).div_const _
  have hc : Continuous c := Complex.ofRealCLM.continuous.comp hsub
  have hp : Periodic c L := by
    intro s
    unfold c
    rw [hA.periodic s,hN.2 s]
  have h := retainedMultiplier_entries (ready_open S finitePart_domain_open) (transportField_built S)
    (fun a _ h ↦ ready_translate S finitePart_translate a h) hb hf (by decide : 6 < 9)
    ((ready_retainedField_iff S (by decide : 4 ≤ 6) _).mpr h.ready) (transportField_eval S hR hb hf hg h) j k
  exact h.trans (fourierCoeff_map_toCircle normalScalar hc hp j)

theorem logarithmicMatrix_eval (hb : b.IsSmooth L a) (hf : IsSmoothPeriodic L f)
    (h : RecoveredGraph S b f g β lam δ 𝔠) (j k : ℤ) :
    let Γ := b.graph f g
    let e := b.loopFrame L lam f g
    let c (s : ℝ) := curvatureLog (normalCurvature lam Γ e.1 e.2 s)
    multiplierMatrix (logarithmicField S) (remainderInput (input L b f β δ 𝔠)) j k =
      normalIncl ∘L AddCircle.fourierCoeff (toCircle L c) j ∘L normalProj := by
  intro Γ e c
  let F := h.framed
  have hc : Continuous c := curvatureLog_smooth.continuous.comp (normalCurvature_smooth F).continuous
  have hp : Periodic c L := by
    intro s
    have hg : IsSmoothPeriodic L Γ := ⟨F.framed.smooth,F.periodic⟩
    unfold c normalCurvature
    rw [hg.deriv.deriv.periodic s,F.periodic_fst s,F.periodic_snd s]
  have h := retainedMultiplier_entries (loopFrameDomain_open S) (logarithmicField_built S)
    (loopFrameDomain_translate S) hb hf (by decide : 6 < 9)
    ((frameDomain_retainedField_iff S (by decide : 3 ≤ 6) _).mpr h.loopDomain) (logarithmicField_eval S hb hf h) j k
  exact h.trans (fourierCoeff_map_toCircle normalBlock hc hp j)

end GPFilament.ChartCoefficients
