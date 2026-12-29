/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateLocalActual
public import GPFilament.Curve.CoordinateConstraintActual
public import GPFilament.Curve.CoordinateConstraintMaps

/-! # Evaluation of the forced tangent equation coefficients -/

@[expose] public noncomputable section

open Function Set
open scoped ContDiff InnerProductSpace Matrix

namespace GPFilament.Coordinate

open FieldChart FieldRecovery FieldMaps

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)

variable {L : ℝ} [Fact (0 < L)]
variable {r σ R K : ℝ} (S : Solver L r σ (R+1) K)
variable {a δ 𝔠 β lam : ℝ} {b : Background} {f : ℝ → ℝ²} {g : ℝ → ℝ}

theorem graphRows_retained {m n : ℕ} (hm : n+2 ≤ m) (hn : n+2 ≤ 9)
    {u : Path L InputJet} (hu : u ∈ chartReady S) :
    graphRows S n hn (retainedField m u) = graphRows S n hn u := by
  have he : retainedField m u ∈ chartReady S := by
    have hh := chartReady_cutInput S (by omega : 2 ≤ n+2) hu
    rw [← cutInput_retainedField hm] at hh
    exact (chartReady_cutInput_iff S (by omega : 2 ≤ n+2) _).mp hh
  rw [← graphRows_cutInput S le_rfl hn he,cutInput_retainedField hm,graphRows_cutInput S le_rfl hn hu]

theorem tangentConstraint_retained_eval (hb : b.IsSmooth L a) (hf : IsSmoothPeriodic L f)
    (h : RecoveredGraph S b f g β lam δ 𝔠) {m : ℕ} (hm : 2 ≤ m) (s : ℝ) :
    let u := retainedField m (input L b f β δ 𝔠)
    let Γ := b.graph f g
    tangentConstraintA S u (s : AddCircle L) = ⟪deriv Γ s,deriv b.c s⟫_ℝ ∧
      tangentConstraintB S u (s : AddCircle L) = ⟪deriv Γ s,deriv (deriv b.c) s⟫_ℝ := by
  intro u Γ
  let v := input L b f β δ 𝔠
  let x : AddCircle L := s
  have hΓ : graphRows S 0 (by decide) u x = deriv Γ s := by
    change graphRows S 0 (by decide) (retainedField m v) x = _
    rw [graphRows_retained S hm (by decide) h.ready.1,
      graphRows_actual S hb hf.smooth hf.periodic rfl h.ready.1 h.graph h.speed h.graph_deriv h.point_domain,
      iteratedDeriv_one]
  have hb₀ : backgroundRow 0 0 u x = deriv b.c s := by
    change (retainedField m v x).2.1 0 0 = _
    rw [retainedField_apply,input_apply L hb hf.smooth hf.periodic]
    simp [truncateFieldRows,show (0 : ℕ) < m by omega,backgroundJet]
  have hb₁ : backgroundRow 1 0 u x = deriv (deriv b.c) s := by
    change (retainedField m v x).2.1 1 0 = _
    rw [retainedField_apply,input_apply L hb hf.smooth hf.periodic]
    simp [truncateFieldRows,show (1 : ℕ) < m by omega,backgroundJet]
  refine ⟨?_,?_⟩
  · rw [tangentConstraintA,innerField_apply,hΓ,hb₀]
  · rw [tangentConstraintB,innerField_apply,hΓ,hb₁]

theorem reciprocalTangent_eval {u : Path L InputJet} (hu : u ∈ tangentRatioDomain S) (x : AddCircle L) :
    reciprocalTangent S u x = (tangentConstraintA S u x)⁻¹ := by
  have hs : ContDiffOn ℝ ∞ (Inv.inv : ℝ → ℝ) (Ioi 0) :=
    (contDiff_id.contDiffOn.inv fun _ (hp : 0 < (_ : ℝ)) ↦ hp.ne')
  exact superposition_apply hs.continuousOn hu.2 x

theorem tangentForcingVector_actual (hR : 0 < R) (hb : b.IsSmooth L a) (hf : IsSmoothPeriodic L f)
    (hg : IsSmoothPeriodic L g) (h : RecoveredGraph S b f g β lam δ 𝔠) {m : ℕ} (hm : 4 < m)
    (hD : retainedField m (input L b f β δ 𝔠) ∈ tangentForcingDomain S) (s : ℝ) :
    let u := input L b f β δ 𝔠
    let Γ := b.graph f g
    let V := constantSpeedLift L lam Γ (loopVelocity L δ 𝔠 lam Γ)
    let A (s : ℝ) := ⟪deriv Γ s,deriv b.c s⟫_ℝ
    tangentForcingVector S (retainedField m u) (s : AddCircle L) = (A s)⁻¹ • deriv V s := by
  intro u Γ V A
  change reciprocalTangent S (retainedField m u) (s : AddCircle L) •
    ambientVelocitySpatial S (retainedField m u) (s : AddCircle L) = _
  rw [reciprocalTangent_eval S hD.2,(tangentConstraint_retained_eval S hb hf h (by omega : 2 ≤ m) s).1,
    ambientVelocitySpatial_retainedField S hm,ambientVelocitySpatial_actual S hb hf hg hR h]

theorem tangentForcingDerivative_actual (hR : 0 < R) (hb : b.IsSmooth L a) (hf : IsSmoothPeriodic L f)
    (hg : IsSmoothPeriodic L g) (h : RecoveredGraph S b f g β lam δ 𝔠)
    (hD : retainedField 6 (input L b f β δ 𝔠) ∈ tangentForcingDerivativeDomain S) (s : ℝ) :
    let u := input L b f β δ 𝔠
    let Γ := b.graph f g
    let V := constantSpeedLift L lam Γ (loopVelocity L δ 𝔠 lam Γ)
    let A (s : ℝ) := ⟪deriv Γ s,deriv b.c s⟫_ℝ
    tangentForcingDerivative S (retainedField 6 u) (s : AddCircle L) =
      deriv (fun s ↦ (A s)⁻¹ • deriv V s) s := by
  intro u Γ V A
  have h₅ : retainedField 5 u ∈ tangentForcingDomain S := by
    rw [← retainedField_retainedField (by decide : 5 ≤ 6)]
    exact hD.2
  obtain ⟨hp,hp₀,hp₁⟩ := retainedField_actual (β := β) (δ := δ) (𝔠 := 𝔠) hb hf 5 (by decide)
  let p (x : ℝ) := truncateFieldRows 5 (stateJet f β x,backgroundJet b δ 𝔠 x)
  have hU : toCircle L p ∈ tangentForcingDomain S := hp₀ ▸ h₅
  have hE : TranslationEquivariant (tangentForcingDomain S) (tangentForcingVector S) := fun a u hu ↦
    ⟨tangentForcingDomain_translate S a hu,(tangentForcingVector_built S).2 a u hu⟩
  have hd := (hasDerivAt_evaluation (tangentForcingDomain_open S) (tangentForcingVector_built S).1 hE hp hU s).deriv
  have he : (fun x : ℝ ↦ tangentForcingVector S (toCircle L p) (x : AddCircle L)) =
      (fun x : ℝ ↦ (A x)⁻¹ • deriv V x) := by
    rw [← hp₀]
    exact funext (tangentForcingVector_actual S hR hb hf hg h (by decide) h₅)
  rw [he,← hp₀,← hp₁] at hd
  unfold tangentForcingDerivative
  rw [retainedField_retainedField (by decide : 5 ≤ 6),
    shiftedField_retainedField (by decide : 5 < 9) (by decide : 5 < 6)]
  exact hd.symm

end GPFilament.Coordinate
