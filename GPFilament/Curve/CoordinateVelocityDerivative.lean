/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateSpatialRows
public import GPFilament.Curve.CoordinateGeometry

/-! # The spatial derivative of the ambient velocity from a bounded number of graph rows -/

@[expose] public noncomputable section

open Function Set
open scoped ContDiff

namespace GPFilament.Coordinate

open FieldChart FieldRecovery FieldMaps

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {L : ℝ} [Fact (0 < L)]
variable {r σ R K : ℝ} (S : Solver L r σ (R+1) K)

theorem jets_cutInput {m : ℕ} (hm : 4 ≤ m) {u : Path L InputJet} (hu : u ∈ chartReady S) :
    jets S (cutInput m u) = jets S u := by
  have hm' : 2 ≤ m := by omega
  apply ContinuousMap.ext
  intro x
  rw [jets,jets,superposition_apply pointJet_smooth.continuousOn (chartReady_cutInput S hm' hu).2.2,
    superposition_apply pointJet_smooth.continuousOn hu.2.2,addChart_cutInput S hm']
  change FieldPoint.velocityJet (readPoint 2 (by decide)
    (truncateInput m (u x),(addChart S u x).2)) =
    FieldPoint.velocityJet (readPoint 2 (by decide) (addChart S u x))
  rw [readPoint_truncate m 2 hm (by decide) (u x,(addChart S u x).2)]
  rfl

theorem ready_cutInput {m : ℕ} (hm : 4 ≤ m) {u : Path L InputJet} (hu : u ∈ ready S) :
    cutInput m u ∈ ready S :=
  ⟨chartReady_cutInput S (by omega) hu.1,by
    rw [jets_cutInput S hm hu.1]
    exact hu.2⟩

theorem ready_cutInput_iff {m : ℕ} (hm : 4 ≤ m) (u : Path L InputJet) :
    cutInput m u ∈ ready S ↔ u ∈ ready S := by
  refine ⟨fun hu ↦ ?_,ready_cutInput S hm⟩
  have h := (chartReady_cutInput_iff S (show 2 ≤ m by omega) u).mp hu.1
  exact ⟨h,by rw [← jets_cutInput S hm h]; exact hu.2⟩

omit [Fact (0 < L)] in
theorem cutInput_retainedField {m n : ℕ} (h : m ≤ n) (u : Path L InputJet) :
    cutInput m (retainedField n u) = cutInput m u := by
  apply ContinuousMap.ext
  intro x
  rw [cutInput_apply,retainedField_apply,cutInput_apply]
  refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)
  · funext i
    by_cases hi : i.val < m
    · simp [truncateInput,truncateFieldRows,hi,hi.trans_le h]
    · simp [truncateInput,hi]
  · funext i j
    by_cases hi : i.val < m ∧ j.val < 3
    · simp [truncateInput,truncateFieldRows,hi,hi.1.trans_le h]
    · simp [truncateInput,hi]

theorem ready_retainedField_iff {m : ℕ} (hm : 4 ≤ m) (u : Path L InputJet) :
    retainedField m u ∈ ready S ↔ u ∈ ready S := by
  rw [← ready_cutInput_iff S (show 4 ≤ 4 by decide) (retainedField m u),cutInput_retainedField hm,
    ready_cutInput_iff S (show 4 ≤ 4 by decide)]

theorem frameDomain_retainedField_iff {m : ℕ} (hm : 3 ≤ m) (u : Path L InputJet) :
    retainedField m u ∈ loopFrameDomain S ↔ u ∈ loopFrameDomain S := by
  rw [← loopFrameDomain_cutInput_iff S (show 3 ≤ 3 by decide) (retainedField m u),cutInput_retainedField hm,
    loopFrameDomain_cutInput_iff S (show 3 ≤ 3 by decide)]

theorem normalData_cutInput {m : ℕ} (hm : 4 ≤ m) {u : Path L InputJet} (hu : u ∈ ready S) :
    FieldVelocity.normalMap S (finitePart L) (cutInput m u) = FieldVelocity.normalMap S (finitePart L) u := by
  have hcut := ready_cutInput S hm hu
  apply ContinuousMap.ext
  intro x
  rw [FieldVelocity.normalMap,FieldVelocity.normalMap,jets_cutInput S hm hu.1,
    superposition_apply FieldVelocity.normalData_smooth.continuousOn (fun _ ↦ hcut.1.2.1),
    superposition_apply FieldVelocity.normalData_smooth.continuousOn (fun _ ↦ hu.1.2.1)]
  simp only [ContinuousMap.prod_eval,addChart_cutInput S (by omega : 2 ≤ m)]
  rfl

theorem ambientVelocity_cutInput {m : ℕ} (hm : 4 ≤ m) {u : Path L InputJet} (hu : u ∈ ready S) :
    ambientVelocityField S (cutInput m u) = ambientVelocityField S u := by
  have hn := normalData_cutInput S hm hu
  unfold ambientVelocityField normalVelocityField tangentVelocityField graphTangent
  rw [hn,read_cutInput (by omega : 2 ≤ m),graphRows_cutInput S (by omega : 0+2 ≤ m) (by decide) hu.1]

/-- Read the first spatial derivative of the lifted velocity, using the fifth input row. -/
def ambientVelocitySpatial (u : Path L InputJet) : Path L ℝ³ :=
  fderiv ℝ (ambientVelocityField S) (cutInput 4 u) (shiftRows 4 (by decide) u)

theorem ambientVelocitySpatial_built : Built (ready S) (ambientVelocitySpatial S) := by
  have hU := ready_open S finitePart_domain_open
  have hV := (ambientVelocityField_built S).1
  have hE : TranslationEquivariant (ready S) (ambientVelocityField S) := fun a u hu ↦
    ⟨ready_translate S finitePart_translate a hu,(ambientVelocityField_built S).2 a u hu⟩
  have hM : MapsTo (cutInput 4) (ready S) (ready S) := fun _ h ↦ ready_cutInput S le_rfl h
  refine ⟨((hV.fderiv_of_isOpen (m := ∞) hU (by simp)).comp
    ((cutInput_built 4).1.mono (subset_univ _)) hM).clm_apply
      ((shiftRows_built 4 (by decide)).1.mono (subset_univ _)),fun a u hu ↦ ?_⟩
  unfold ambientVelocitySpatial
  rw [(cutInput_built 4).2 a u (mem_univ _),(shiftRows_built 4 (by decide)).2 a u (mem_univ _)]
  exact fderiv_translate hU hV hE a (hM hu) _

theorem ambientVelocitySpatial_actual {a δ 𝔠 β lam : ℝ} {b : Background} (hb : b.IsSmooth L a)
    {f : ℝ → ℝ²} {g : ℝ → ℝ} (hf : IsSmoothPeriodic L f) (hg : IsSmoothPeriodic L g)
    (hR : 0 < R) (h : RecoveredGraph S b f g β lam δ 𝔠) (s : ℝ) :
    let Γ := b.graph f g
    ambientVelocitySpatial S (input L b f β δ 𝔠) (s : AddCircle L) =
      deriv (constantSpeedLift L lam Γ (loopVelocity L δ 𝔠 lam Γ)) s := by
  intro Γ
  let u := input L b f β δ 𝔠
  let p := fun s ↦ truncateInput 4 (stateJet f β s,backgroundJet b δ 𝔠 s)
  have hp : IsSmoothPeriodic L p := ⟨(truncateInput_smooth 4).comp (input_smooth hb hf.smooth β δ 𝔠),
    (input_periodic hb hf.periodic β δ 𝔠).comp (truncateInput 4)⟩
  have h₀ : toCircle L p = cutInput 4 u := toCircle_of_pointwise _ fun x ↦ by
    rw [cutInput_apply,input_apply L hb hf.smooth hf.periodic]
  have h₁ : toCircle L (deriv p) = shiftRows 4 (by decide) u := toCircle_of_pointwise _ fun x ↦ by
    rw [shiftRows,superposition_apply (shiftedInput_smooth 4 (by decide)).continuous.continuousOn
      (fun _ ↦ mem_univ _),input_apply L hb hf.smooth hf.periodic,
      (hasDerivAt_cutInput_jet hb hf.smooth β δ 𝔠 4 (by decide) x).deriv]
  have hU : toCircle L p ∈ ready S := h₀ ▸ ready_cutInput S le_rfl h.ready
  have hE : TranslationEquivariant (ready S) (ambientVelocityField S) := fun a u hu ↦
    ⟨ready_translate S finitePart_translate a hu,(ambientVelocityField_built S).2 a u hu⟩
  have hd := (hasDerivAt_evaluation (ready_open S finitePart_domain_open)
    (ambientVelocityField_built S).1 hE hp hU s).deriv
  rw [h₀,h₁,ambientVelocity_cutInput S le_rfl h.ready,
    funext (ambientVelocityField_eval S hb hf.smooth hf.periodic hg rfl h.ready h.graph h.speed
      h.graph_deriv h.point_domain
      (fun z k hk ↦ norm_pos_iff.mp ((half_pos (inv_pos.mpr hR)).trans_le (h.chord_lower z k hk))))] at hd
  exact hd.symm

end GPFilament.Coordinate
