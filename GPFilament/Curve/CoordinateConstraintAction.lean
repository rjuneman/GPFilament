/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateConstraintEval
public import GPFilament.Curve.CoordinateMeanAction
public import GPFilament.Curve.CoordinateAmbientRecovery

/-! # The Fourier solve for the physical tangent correction -/

@[expose] public noncomputable section

open Function Set
open scoped ContDiff InnerProductSpace Matrix

namespace GPFilament.Coordinate

open FieldChart FieldRecovery FieldMaps OpMatrix
open NormalKernel hiding columns

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)
local notation "Mat" => OpMatrix ℂ³

variable {L : ℝ} [Fact (0 < L)]
variable {r σ R K : ℝ} (S : Solver L r σ (R+1) K)
variable {a δ 𝔠 β lam : ℝ} {b : Background} {f : ℝ → ℝ²} {g : ℝ → ℝ}

theorem physicalTangentConstraints (hb : b.IsSmooth L a) (hf : IsSmoothPeriodic L f)
    (h : RecoveredGraph S b f g β lam δ 𝔠)
    (hp : (coordinateInput (input L b f β δ 𝔠)).1 ∈ tangentDensityDomain S) :
    let p := coordinateInput (input L b f β δ 𝔠)
    let Γ := b.graph f g
    let A (s : ℝ) := ⟪deriv Γ s,deriv b.c s⟫_ℝ
    let B (s : ℝ) := ⟪deriv Γ s,deriv (deriv b.c) s⟫_ℝ
    let d (s : ℝ) := (A s)⁻¹
    let e (s : ℝ) := B s / A s
    (∀ s, 0 < A s) ∧ circleMean L d ≠ 0 ∧
      multiplierMatrix (tangentDensityCoefficient S) p =
        multiplyField (L := L) (scalarTangential ∘ (fun s ↦ d s / circleMean L d)) ∧
      multiplierMatrix (tangentRatioCoefficient S) p = multiplyField (L := L) (scalarTangential ∘ e) := by
  intro p Γ A B d e
  have hAp (s : ℝ) : tangentConstraintA S p.1 (s : AddCircle L) = A s :=
    (tangentConstraint_eval S hb hf h s).1
  have hBp (s : ℝ) : tangentConstraintB S p.1 (s : AddCircle L) = B s :=
    (tangentConstraint_eval S hb hf h s).2
  have hD (s : ℝ) : reciprocalTangent S p.1 (s : AddCircle L) = d s := by
    rw [reciprocalTangent_eval S hp.1,hAp]
  have hmean : ChartPrimitive.mean (reciprocalTangent S p.1) = circleMean L d := by
    rw [ChartPrimitive.mean_apply,funext hD]
  refine ⟨fun s ↦ hAp s ▸ hp.1.2 (s : AddCircle L),hmean ▸ hp.2,?_,?_⟩
  · apply multiplierMatrix_coordinate_eq (tangentDensityDomain_open S) (tangentDensityCoefficient_built S)
      (fun a _ h ↦ tangentDensityDomain_translate S a h) hb hf hp
    intro s
    rw [tangentDensityCoefficient,superposition_apply scalarTangential_smooth.continuous.continuousOn
      (fun _ ↦ mem_univ _)]
    change scalarTangential ((ChartPrimitive.mean (reciprocalTangent S p.1))⁻¹ •
      reciprocalTangent S p.1 (s : AddCircle L)) = _
    change scalarTangential ((ChartPrimitive.mean (reciprocalTangent S p.1))⁻¹ •
      reciprocalTangent S p.1 (s : AddCircle L)) = scalarTangential (d s / circleMean L d)
    rw [hmean,hD,smul_eq_mul,div_eq_inv_mul]
  · apply multiplierMatrix_coordinate_eq (tangentDensityDomain_open S) (tangentRatioCoefficient_built S)
      (fun a _ h ↦ tangentDensityDomain_translate S a h) hb hf hp
    intro s
    rw [tangentRatioCoefficient,superposition_apply scalarTangential_smooth.continuous.continuousOn
      (fun _ ↦ mem_univ _)]
    change scalarTangential (tangentConstraintB S p.1 (s : AddCircle L) *
      reciprocalTangent S p.1 (s : AddCircle L)) = scalarTangential (B s / A s)
    rw [hBp,hD,div_eq_mul_inv]

theorem liftRowMatrix_actual (hb : b.IsSmooth L a) (hf : IsSmoothPeriodic L f)
    (h : RecoveredGraph S b f g β lam δ 𝔠) :
    let u := input L b f β δ 𝔠
    let p := coordinateInput u
    let Γ := b.graph f g
    let e := b.loopFrame L lam f g
    multiplierMatrix (coefficientValue S 2) p = multiplyField (L := L) (liftRow lam Γ e.1 e.2) := by
  intro u p Γ e
  have hU : p.1 ∈ loopFrameDomain S := loopFrameDomain_cutInput S (by decide : 3 ≤ 3) h.loopDomain
  apply multiplierMatrix_coordinate_eq (loopFrameDomain_open S) (coefficientValue_built S 2)
    (loopFrameDomain_translate S) hb hf hU
  intro s
  have hr (x : ℝ) : graphRows S 1 (by decide) u (x : AddCircle L) = deriv (deriv Γ) x := by
    rw [graphRows_actual S hb hf.smooth hf.periodic rfl h.ready.1 h.graph h.speed h.graph_deriv h.point_domain,
      iteratedDeriv_succ (n := 1),iteratedDeriv_one]
  have hF := (loop_frame_actual S hb h).2
  have hV := recoveryValues_eval S h.loopDomain hb hf.smooth hf.periodic rfl h.speed hr hF
  change coefficientValue S 2 (cutInput 3 u) (s : AddCircle L) = _
  rw [coefficientValue_cutInput S (by decide : 3 ≤ 3) h.loopDomain]
  exact coefficientValue_eval S hV s 2

/-- The lift restores the oscillatory part of the tangent component while retaining its mean. -/
theorem loopLift_physical (hb : b.IsSmooth L a) (hf : IsSmoothPeriodic L f)
    (h : RecoveredGraph S b f g β lam δ 𝔠)
    {X : ℝ → ℝ³} (hX : IsSmoothPeriodic L X)
    {μ : ℝ} (hμ : ∀ s, ⟪deriv (b.graph f g) s,deriv X s⟫_ℝ = μ) :
    let u := input L b f β δ 𝔠
    let p := coordinateInput u
    let Γ := b.graph f g
    let e := b.loopFrame L lam f g
    let w := variationNormal e.1 e.2 X
    let w₀ := ambientLoopFourier (L := L) lam Γ e.1 e.2 X
    let C := multiplierMatrix (coefficientValue S 2) p
    (loopLiftMatrix L C).apply w₀ =
      AddCircle.fourierCoeff (toCircle L fun s ↦ complexTriple (w s) ⟪X s,framedTangent lam Γ s⟫_ℝ) := by
  intro u p Γ e w w₀ C
  have hw : IsSmoothPeriodic L w :=
    variationNormal_smooth_periodic ⟨h.framed.framed.smooth_fst,h.framed.periodic_fst⟩
      ⟨h.framed.framed.smooth_snd,h.framed.periodic_snd⟩ hX
  have hC : C = multiplyField (L := L) (liftRow lam Γ e.1 e.2) :=
    liftRowMatrix_actual S hb hf h
  rw [hC]
  let α := circleMean L fun s ↦ ⟪X s,framedTangent lam Γ s⟫_ℝ
  change (loopLiftMatrix L (multiplyField (L := L) (liftRow lam Γ e.1 e.2))).apply
    (directionCoeff L w α) = _
  rw [liftRow_apply_action h.framed hw]
  congr 3
  funext s
  have hT (s : ℝ) : ‖framedTangent lam Γ s‖ = 1 := by
    change ‖lam⁻¹ • deriv Γ s‖ = 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h.framed.framed.pos),
      h.framed.framed.speed s,inv_mul_cancel₀ h.framed.framed.pos.ne']
  have he := congrFun (h.framed.variation_eq_lift hX hμ) s
  conv_rhs => rw [he]
  have hOrth : ⟪frameField e.1 e.2 w s,framedTangent lam Γ s⟫_ℝ = 0 := by
    unfold frameField
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_comm (framedTangent lam Γ s) (e.1 s),
      real_inner_comm (framedTangent lam Γ s) (e.2 s),h.framed.framed.inner_tangent_fst,
      h.framed.framed.inner_tangent_snd]
    ring
  change complexTriple (w s) (α + liftComponent L lam Γ (frameField e.1 e.2 w) s) =
    complexTriple (w s) ⟪frameField e.1 e.2 w s + (liftComponent L lam Γ (frameField e.1 e.2 w) s / lam) •
      deriv Γ s + α • framedTangent lam Γ s,framedTangent lam Γ s⟫_ℝ
  rw [show (liftComponent L lam Γ (frameField e.1 e.2 w) s / lam) • deriv Γ s =
      liftComponent L lam Γ (frameField e.1 e.2 w) s • framedTangent lam Γ s by
    rw [framedTangent,smul_smul,div_eq_mul_inv]]
  simp [inner_add_left,real_inner_smul_left,hT,hOrth,add_comm]

end GPFilament.Coordinate
