/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateRemainderFields
public import GPFilament.Curve.CoordinateCurvatureActual
public import GPFilament.Curve.CoordinateAmbientData

/-! # Evaluation of the local coefficients in the frame of the loop -/

@[expose] public noncomputable section

open Function Set
open scoped ContDiff InnerProductSpace Matrix

namespace GPFilament.Coordinate

open FieldChart FieldRecovery FieldMaps
open NormalKernel hiding columns

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)

variable {L : ℝ} [Fact (0 < L)]
variable {r σ R K : ℝ} (S : Solver L r σ (R+1) K)
variable {a δ 𝔠 β lam : ℝ} {b : Background} {f : ℝ → ℝ²} {g : ℝ → ℝ}

omit [Fact (0 < L)] in
theorem graphDelta_retained_eval (hb : b.IsSmooth L a) (hf : IsSmoothPeriodic L f) (n : ℕ) (s : ℝ) :
    graphDelta (retainedField n (input L b f β δ 𝔠)) (s : AddCircle L) = δ := by
  change (retainedField n (input L b f β δ 𝔠) (s : AddCircle L)).2.2.1 = δ
  rw [retainedField_apply,input_apply L hb hf.smooth hf.periodic]
  rfl

omit [Fact (0 < L)] in
theorem graphCoreConstant_retained_eval (hb : b.IsSmooth L a) (hf : IsSmoothPeriodic L f) (n : ℕ) (s : ℝ) :
    graphCoreConstant (retainedField n (input L b f β δ 𝔠)) (s : AddCircle L) = 𝔠 := by
  change (retainedField n (input L b f β δ 𝔠) (s : AddCircle L)).2.2.2 = 𝔠
  rw [retainedField_apply,input_apply L hb hf.smooth hf.periodic]
  rfl

theorem frameInput_retainedField {n : ℕ} (hn : 3 ≤ n) {u : Path L InputJet} (hu : u ∈ loopFrameDomain S) :
    frameInput S (retainedField n u) = frameInput S u := by
  have h := (frameDomain_retainedField_iff S hn u).mpr hu
  rw [← frameInput_cutInput S le_rfl h.1,cutInput_retainedField hn,frameInput_cutInput S le_rfl hu.1]

theorem loopFrameRows_retainedField {n : ℕ} (hn : 3 ≤ n) {u : Path L InputJet} (hu : u ∈ loopFrameDomain S) :
    loopFrameRows S (retainedField n u) = loopFrameRows S u := by
  unfold loopFrameRows loopSecond loopFirst loopTangent
  rw [frameInput_retainedField S hn hu]

theorem normalCoefficientInput_actual (hR : 0 < R) (hb : b.IsSmooth L a) (hf : IsSmoothPeriodic L f)
    (hg : IsSmoothPeriodic L g) (h : RecoveredGraph S b f g β lam δ 𝔠) {n : ℕ} (hn : 4 ≤ n) (s : ℝ) :
    let Γ := b.graph f g
    let e := b.loopFrame L lam f g
    let a := frameConnection e.1 e.2 0
    let k := normalCurvature lam Γ e.1 e.2
    let c := binormalFactorAt (L := L) (δ,lam,𝔠)
    let A := liftComponent L lam Γ (loopVelocity L δ 𝔠 lam Γ) s
    normalCoefficientInput S (retainedField n (input L b f β δ 𝔠)) (s : AddCircle L) =
      (![c,a,A,lam],(k s,covariantDeriv a k s)) := by
  intro Γ e a' k c A
  let u := input L b f β δ 𝔠
  let v := retainedField n u
  let x : AddCircle L := s
  have hV : v ∈ ready S := (ready_retainedField_iff S hn u).mpr h.ready
  have hSp : graphSpeedField S v x = lam := by
    change S.speed (read L (retainedField n u)) = lam
    rw [read_retainedField (by omega : 2 ≤ n),h.speed]
  have hData : FieldVelocity.normalMap S (finitePart L) v = FieldVelocity.normalMap S (finitePart L) u := by
    rw [← normalData_cutInput S le_rfl hV,cutInput_retainedField hn,normalData_cutInput S le_rfl h.ready]
  have hA : tangentVelocityField S v x = A := by
    unfold tangentVelocityField
    rw [hData]
    exact tangentVelocityField_eval S hb hf hg hR h s
  have hC : binormalFactor S v x = c := by
    rw [binormalFactor,superposition_apply binormalFactorAt_smooth.continuousOn]
    · change binormalFactorAt (L := L) (graphDelta v x,graphSpeedField S v x,graphCoreConstant v x) = c
      rw [hSp,graphDelta_retained_eval hb hf,graphCoreConstant_retained_eval hb hf]
    · intro z
      exact hV.1.2.1
  have ha : graphConnection S v x = a' := by
    unfold graphConnection
    rw [frameInput_retainedField S (by omega : 3 ≤ n) h.loopDomain]
    exact (loop_frame_actual S hb h).1
  refine Prod.ext (funext fun i ↦ ?_) (Prod.ext ?_ ?_)
  · fin_cases i
    · exact hC
    · exact ha
    · exact hA
    · exact hSp
  · change loopCurvature S v x = _
    rw [loopCurvature_retainedField S (by omega : 3 ≤ n) h.loopDomain]
    exact loopCurvature_actual S hb hf h s
  · exact curvatureCovariant_actual S hb hf h (by omega : 3 < n) s

end GPFilament.Coordinate
