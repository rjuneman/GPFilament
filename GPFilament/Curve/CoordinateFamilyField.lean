/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateFamilyVariation
public import GPFilament.Curve.CoordinateLocal

/-! # The finite-part field along a differentiable constant-speed family -/

@[expose] public noncomputable section

open Function Filter Set
open scoped ContDiff Topology InnerProductSpace Matrix

namespace GPFilament.Coordinate

open FieldChart FieldRecovery FieldMaps FieldResult

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {L : ℝ} [Fact (0 < L)]
variable {r σ R K : ℝ} (S : Solver L r σ (R+1) K)
variable {b : Background} {f y : ℝ → ℝ²} {β βy δ 𝔠 a : ℝ}

theorem jets_recovered_eval {g : ℝ → ℝ} {lam : ℝ} (hb : b.IsSmooth L a) (hf : IsSmoothPeriodic L f)
    (h : RecoveredGraph S b f g β lam δ 𝔠) (s : ℝ) :
    jets S (input L b f β δ 𝔠) (s : AddCircle L) = fieldJet (b.graph f g) s := by
  have hg : (fun x : ℝ ↦ S.graph (read L (input L b f β δ 𝔠)) (x : AddCircle L)) = g := funext h.graph
  have hj := jets_eval S hb hf.smooth hf.periodic β δ 𝔠 (by rw [hg,h.speed]; exact h.graph_deriv)
    (by rw [hg,h.speed]; exact h.point_domain)
  rw [hg] at hj
  exact hj s

theorem fieldJet_parameter_deriv {Γ : ℝ → ℝ → ℝ³} {X : ℝ → ℝ³}
    (h : ∀ i s, i < 4 → HasDerivAt (fun τ ↦ iteratedDeriv i (Γ τ) s) (iteratedDeriv i X s) 0) (s : ℝ) :
    HasDerivAt (fun τ ↦ fieldJet (Γ τ) s) (fieldJet X s) 0 := by
  let e := (WithLp.linearEquiv 2 ℝ ((Fin 3 × Fin 3) → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hD (i : Fin 3 × Fin 3) : HasDerivAt (fun τ ↦ iteratedDeriv (i.1.val+1) (Γ τ) s i.2)
      (iteratedDeriv (i.1.val+1) X s i.2) 0 :=
    (EuclideanSpace.proj i.2 : ℝ³ →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 (h _ _ (by omega))
  exact e.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_pi.mpr hD)

/-- Variation commutes with the graph jet when the recovered graph represents the parameter family. -/
theorem recoveredJet_deriv {u : Path L InputJet} {p : ℝ → Path L InputJet} {v : Path L InputJet}
    {Γ : ℝ → ℝ → ℝ³} {X : ℝ → ℝ³}
    (hu : p 0 = u) (hp : HasDerivAt p v 0) (hU : u ∈ chartReady S)
    (hΓ : ∀ s : ℝ, (fun τ ↦ jets S (p τ) (s : AddCircle L)) =ᶠ[𝓝 0] fun τ ↦ fieldJet (Γ τ) s)
    (h : ∀ i s, i < 4 → HasDerivAt (fun τ ↦ iteratedDeriv i (Γ τ) s) (iteratedDeriv i X s) 0) :
    HasDerivAt (fun τ ↦ jets S (p τ)) (toCircle L (fieldJet X)) 0 := by
  have hD : HasFDerivAt (jets S) (fderiv ℝ (jets S) (p 0)) (p 0) := by
    rw [hu]
    exact (((jets_built S).1.differentiableOn (by simp) _ hU).differentiableAt
      ((chartReady_open S).mem_nhds hU)).hasFDerivAt
  have hJ := hD.comp_hasDerivAt 0 hp
  have hval : fderiv ℝ (jets S) (p 0) v = toCircle L (fieldJet X) := by
    symm
    apply toCircle_of_pointwise
    intro s
    have hJ' := (ContinuousMap.evalCLM ℝ (s : AddCircle L)).hasFDerivAt.comp_hasDerivAt 0 hJ
    exact (hJ'.congr_of_eventuallyEq (hΓ s).symm).unique (fieldJet_parameter_deriv h s)
  rw [hval] at hJ
  exact hJ

theorem finitePartFamily_deriv {Γ : ℝ → ℝ → ℝ³} {X : ℝ → ℝ³} {u : ℝ → Path L FieldJet}
    (hΓ : IsSmoothPeriodic L (Γ 0)) (hX : IsSmoothPeriodic L X)
    (hnear : ∀ s h, h ∈ Field.HalfPeriod L → dividedDiff (Γ 0) s h ≠ 0)
    (hu : HasDerivAt u (toCircle L (fieldJet X)) 0) (hu₀ : u 0 = toCircle L (fieldJet (Γ 0)))
    (hv : ∀ s : ℝ, (fun τ ↦ finitePart L (u τ) (s : AddCircle L)) =ᶠ[𝓝 0] fun τ ↦ loopField L (Γ τ) s)
    (s : ℝ) :
    HasDerivAt (fun τ ↦ loopField L (Γ τ) s) (loopFieldVariation L (Γ 0) X s) 0 := by
  have hU : u 0 ∈ fieldDomain L := by rw [hu₀]; exact (finitePart_eval hΓ hnear).1
  have h := ((finitePart_smooth.differentiableOn (by simp) _ hU).differentiableAt
    (finitePart_domain_open.mem_nhds hU)).hasFDerivAt.comp_hasDerivAt 0 hu
  have h' := (ContinuousMap.evalCLM ℝ (s : AddCircle L)).hasFDerivAt.comp_hasDerivAt 0 h
  change HasDerivAt (fun τ ↦ finitePart L (u τ) (s : AddCircle L))
    (fderiv ℝ (finitePart L) (u 0) (toCircle L (fieldJet X)) (s : AddCircle L)) 0 at h'
  rw [hu₀,finitePart_derivative_eval hΓ hX hnear] at h'
  exact h'.congr_of_eventuallyEq (hv s).symm

end GPFilament.Coordinate
