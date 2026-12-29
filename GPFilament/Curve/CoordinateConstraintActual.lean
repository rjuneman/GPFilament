/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateConstraint

/-! # Evaluation of the tangential constraint on graphs and on the zero graph -/

@[expose] public noncomputable section

open Function Set Metric
open scoped ContDiff InnerProductSpace Matrix

namespace GPFilament.Coordinate

open FieldChart FieldRecovery FieldMaps
open OpMatrix

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)
local notation "Mat" => OpMatrix ℂ³

variable {L : ℝ} [Fact (0 < L)]
variable {r σ R K : ℝ} (S : Solver L r σ (R+1) K)
variable {a δ 𝔠 β lam : ℝ} {b : Background} {f : ℝ → ℝ²} {g : ℝ → ℝ}

theorem tangentConstraint_eval (hb : b.IsSmooth L a) (hf : IsSmoothPeriodic L f)
    (h : RecoveredGraph S b f g β lam δ 𝔠) (s : ℝ) :
    let p := coordinateInput (input L b f β δ 𝔠)
    let Γ := b.graph f g
    tangentConstraintA S p.1 (s : AddCircle L) = ⟪deriv Γ s,deriv b.c s⟫_ℝ ∧
      tangentConstraintB S p.1 (s : AddCircle L) = ⟪deriv Γ s,deriv (deriv b.c) s⟫_ℝ := by
  intro p Γ
  let u := input L b f β δ 𝔠
  have hg : graphRows S 0 (by decide) p.1 (s : AddCircle L) = deriv Γ s := by
    change graphRows S 0 (by decide) (cutInput 3 u) (s : AddCircle L) = _
    rw [graphRows_cutInput S (by decide : 0+2 ≤ 3) (by decide) h.ready.1,
      graphRows_actual S hb hf.smooth hf.periodic rfl h.ready.1 h.graph h.speed h.graph_deriv h.point_domain,
      iteratedDeriv_one]
  have hb₀ : backgroundRow 0 0 p.1 (s : AddCircle L) = deriv b.c s := by
    change (cutInput 3 u (s : AddCircle L)).2.1 0 0 = _
    rw [cutInput_apply,input_apply L hb hf.smooth hf.periodic]
    rfl
  have hb₁ : backgroundRow 1 0 p.1 (s : AddCircle L) = deriv (deriv b.c) s := by
    change (cutInput 3 u (s : AddCircle L)).2.1 1 0 = _
    rw [cutInput_apply,input_apply L hb hf.smooth hf.periodic]
    exact congrFun iteratedDeriv_one s
  exact ⟨by rw [tangentConstraintA,innerField_apply,hg,hb₀],by rw [tangentConstraintB,innerField_apply,hg,hb₁]⟩

theorem tangentConstraint_zero (hb : b.IsSmooth L a) (h : RecoveredGraph S b 0 0 0 1 δ 𝔠) :
    let p := coordinateInput (input L b 0 0 δ 𝔠)
    tangentConstraintA S p.1 = ContinuousMap.const (AddCircle L) 1 ∧ tangentConstraintB S p.1 = 0 := by
  intro p
  refine ⟨ContinuousMap.ext fun x ↦ ?_,ContinuousMap.ext fun x ↦ ?_⟩
  · obtain ⟨s,rfl⟩ := Quotient.exists_rep x
    have h' := (tangentConstraint_eval S hb IsSmoothPeriodic.zero h s).1
    rw [zeroGraph_eq,real_inner_self_eq_norm_sq,hb.loop.framed.speed s,one_pow] at h'
    exact h'
  · obtain ⟨s,rfl⟩ := Quotient.exists_rep x
    have h' := (tangentConstraint_eval S hb IsSmoothPeriodic.zero h s).2
    rw [zeroGraph_eq] at h'
    have hd := ((Field.smooth_deriv hb.loop.framed.smooth).differentiable (by simp) s).hasDerivAt
    have hc : HasDerivAt (fun x ↦ ⟪deriv b.c x,deriv b.c x⟫_ℝ) 0 s := by
      simpa only [real_inner_self_eq_norm_sq,hb.loop.framed.speed,one_pow] using (hasDerivAt_const s (1 : ℝ))
    have he := (hd.inner ℝ hd).unique hc
    have hi : ⟪deriv (deriv b.c) s,deriv b.c s⟫_ℝ = ⟪deriv b.c s,deriv (deriv b.c) s⟫_ℝ :=
      real_inner_comm _ _
    rw [hi] at he
    rw [h']
    change ⟪deriv b.c s,deriv (deriv b.c) s⟫_ℝ = 0
    linear_combination he / 2

theorem tangentDensity_mem (u : Path L InputJet) (hu : u ∈ chartReady S)
    (hA : tangentConstraintA S u = ContinuousMap.const (AddCircle L) 1) : u ∈ tangentDensityDomain S := by
  have hU : u ∈ tangentRatioDomain S := ⟨hu,fun x ↦ by rw [hA,ContinuousMap.const_apply]; exact zero_lt_one⟩
  have he : reciprocalTangent S u = ContinuousMap.const (AddCircle L) 1 := by
    have hId : ContDiffOn ℝ ∞ (id : ℝ → ℝ) (Ioi 0) := contDiff_id.contDiffOn
    have hInv : ContinuousOn (Inv.inv : ℝ → ℝ) (Ioi 0) :=
      (hId.inv fun x hx ↦ (show 0 < x from hx).ne').continuousOn
    apply ContinuousMap.ext
    intro x
    rw [reciprocalTangent,superposition_apply hInv hU.2,hA]
    change (1 : ℝ)⁻¹ = 1
    exact inv_one
  refine ⟨hU,?_⟩
  change ChartPrimitive.mean (reciprocalTangent S u) ≠ 0
  rw [he,ChartPrimitive.mean_apply]
  change circleMean L (fun _ : ℝ ↦ 1) ≠ 0
  rw [ChartPrimitive.mean_const]
  exact one_ne_zero

theorem tangentConstraintCorrection_zero (hb : b.IsSmooth L a) (h : RecoveredGraph S b 0 0 0 1 δ 𝔠) :
    let p := coordinateInput (input L b 0 0 δ 𝔠)
    p.1 ∈ tangentDensityDomain S ∧ tangentConstraintCorrection S p = 0 := by
  intro p
  have hp := (coordinateZero_actual S hb h).1.1
  have ⟨hA,hB⟩ := tangentConstraint_zero S hb h
  have hD := tangentDensity_mem S p.1 hp.1 hA
  have hz : tangentRatioCoefficient S p.1 = 0 := by
    have he : tangentRatio S p.1 = 0 := by rw [tangentRatio,hB,zero_mul]
    rw [tangentRatioCoefficient,he]
    apply ContinuousMap.ext
    intro x
    rw [superposition_apply scalarTangential_smooth.continuous.continuousOn (fun _ ↦ mem_univ _)]
    change (0 : ℂ) • tangentialProjection = 0
    exact zero_smul ℂ tangentialProjection
  let f' (s : ℝ) := truncateInput 3 (stateJet (0 : ℝ → ℝ²) 0 s,backgroundJet b δ 𝔠 s)
  have hco : IsSmoothPeriodic L f' ∧ p = (toCircle L f',toCircle L (deriv f')) :=
    coordinateInput_actual hb contDiff_const (fun _ ↦ rfl)
  have he : coefficientJet (tangentRatioCoefficient S) p.1 p.2 =
      toCircle L fun s : ℝ ↦ ((0 : ℂ³ →L[ℂ] ℂ³),deriv (fun _ : ℝ ↦ (0 : ℂ³ →L[ℂ] ℂ³)) s) := by
    rw [hco.2]
    have hp₁ : p.1 = toCircle L f' := congrArg Prod.fst hco.2
    exact coefficientJet_actual (tangentDensityDomain_open S) (tangentRatioCoefficient_built S).1
      (fun a z hz ↦ ⟨tangentDensityDomain_translate S a hz,(tangentRatioCoefficient_built S).2 a z hz⟩) hco.1
      (by rwa [← hp₁]) (fun s ↦ by rw [← hp₁,hz]; rfl)
  refine ⟨hD,?_⟩
  have hE : multiplierMatrix (tangentRatioCoefficient S) p = 0 := by
    rw [multiplierMatrix,he]
    exact multiplyField_zero
  rw [tangentConstraintCorrection,hE,tangentConstraintMatrix,map_zero,map_zero]

end GPFilament.Coordinate
