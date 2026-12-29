/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateCoefficientJets

/-! # The finite jet reserve for the change of coordinates -/

@[expose] public noncomputable section

open Function Set
open scoped ContDiff

namespace GPFilament.Coordinate

open FieldChart FieldRecovery FieldMaps

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {L : ℝ} [Fact (0 < L)]
variable {r σ R K : ℝ} (S : Solver L r σ (R+1) K)

/-- Drop rows that are above the spatial derivative order needed for the coordinate values. -/
def cutInput (m : ℕ) (u : Path L InputJet) : Path L InputJet :=
  superposition univ (truncateInput m) u

theorem cutInput_built (m : ℕ) : Built (L := L) univ (cutInput m) :=
  Built.global (truncateInput_smooth m)

omit [Fact (0 < L)] in
theorem cutInput_apply (m : ℕ) (u : Path L InputJet) (x : AddCircle L) :
    cutInput m u x = truncateInput m (u x) :=
  superposition_apply (truncateInput_smooth m).continuous.continuousOn (fun _ ↦ mem_univ _) _

/-- The retained jet rows depend linearly on the full jet. -/
def truncateInputCLM (m : ℕ) : InputJet →L[ℝ] InputJet :=
  (show InputJet →ₗ[ℝ] InputJet from
    { toFun := truncateInput m
      map_add' := fun u v ↦ by
        refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)
        · funext i
          by_cases hi : i.val < m <;> simp [truncateInput,hi]
        · funext i j
          by_cases hi : i.val < m ∧ j.val < 3 <;> simp [truncateInput,hi]
      map_smul' := fun a u ↦ by
        refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)
        · funext i
          by_cases hi : i.val < m <;> simp [truncateInput,hi]
        · funext i j
          by_cases hi : i.val < m ∧ j.val < 3 <;> simp [truncateInput,hi] }).toContinuousLinearMap

omit [Fact (0 < L)] in
theorem read_cutInput {m : ℕ} (hm : 2 ≤ m) (u : Path L InputJet) :
    read L (cutInput m u) = read L u := by
  apply ContinuousMap.ext
  intro x
  rw [read_apply,read_apply,cutInput_apply,chartInput_truncate m hm]

theorem addChart_cutInput {m : ℕ} (hm : 2 ≤ m) (u : Path L InputJet) (x : AddCircle L) :
    addChart S (cutInput m u) x = (truncateInput m (u x),(addChart S u x).2) := by
  unfold addChart
  rw [read_cutInput hm]
  exact Prod.ext (cutInput_apply m u x) rfl

theorem chartReady_cutInput {m : ℕ} (hm : 2 ≤ m) {u : Path L InputJet} (hu : u ∈ chartReady S) :
    cutInput m u ∈ chartReady S := by
  refine ⟨?_,?_,?_⟩
  · change read L (cutInput m u) ∈ chartDomain L σ (R+1)
    rw [read_cutInput hm]
    exact hu.1
  · rw [read_cutInput hm]
    exact hu.2.1
  · intro x
    change readPoint 2 (by decide) (addChart S (cutInput m u) x) ∈ FieldPoint.domain 2
    apply readPoint_domain
    rw [addChart_cutInput S hm, readPoint_truncate m 0 (by omega : 0+2 ≤ m)
      (by decide) (u x,(addChart S u x).2)]
    exact hu.2.2 x

theorem chartReady_cutInput_iff {m : ℕ} (hm : 2 ≤ m) (u : Path L InputJet) :
    cutInput m u ∈ chartReady S ↔ u ∈ chartReady S := by
  refine ⟨fun hu ↦ ?_,chartReady_cutInput S hm⟩
  have hr := read_cutInput hm u
  refine ⟨?_,?_,?_⟩
  · change read L u ∈ chartDomain L σ (R+1)
    rw [← hr]
    exact hu.1
  · rw [← hr]
    exact hu.2.1
  · intro x
    change readPoint 2 (by decide) (addChart S u x) ∈ FieldPoint.domain 2
    apply readPoint_domain
    have hp := hu.2.2 x
    change readPoint 0 (by decide) (addChart S (cutInput m u) x) ∈ FieldPoint.domain 0 at hp
    rw [addChart_cutInput S hm,readPoint_truncate m 0 hm (by decide) (u x,(addChart S u x).2)] at hp
    exact hp

theorem graphRows_cutInput {m n : ℕ} (hm : n+2 ≤ m) (hn : n+2 ≤ 9)
    {u : Path L InputJet} (hu : u ∈ chartReady S) :
    graphRows S n hn (cutInput m u) = graphRows S n hn u := by
  have hm' : 2 ≤ m := by omega
  apply ContinuousMap.ext
  intro x
  rw [graphRows,graphRows,
    superposition_apply (graphVelocity_smooth n hn).continuousOn (chartReady_cutInput S hm' hu).2.2,
    superposition_apply (graphVelocity_smooth n hn).continuousOn hu.2.2,
    addChart_cutInput S hm',graphVelocity,graphVelocity,
    readPoint_truncate m n hm hn (u x,(addChart S u x).2)]
  rfl

theorem frameInput_cutInput {m : ℕ} (hm : 3 ≤ m) {u : Path L InputJet} (hu : u ∈ chartReady S) :
    frameInput S (cutInput m u) = frameInput S u := by
  have hm' : 2 ≤ m := by omega
  apply ContinuousMap.ext
  intro x
  have hcut := chartReady_cutInput S hm' hu
  have hrow₀ := readPoint_truncate m 0 (by omega) (by decide) (u x,(addChart S u x).2)
  have hrow₁ := readPoint_truncate m 1 (by omega) (by decide) (u x,(addChart S u x).2)
  rw [frameInput,frameInput,
    superposition_apply frameInputPoint_smooth.continuousOn (fun x ↦ ⟨hcut.2.2 x,hcut.2.1⟩),
    superposition_apply frameInputPoint_smooth.continuousOn (fun x ↦ ⟨hu.2.2 x,hu.2.1⟩),
    addChart_cutInput S hm']
  unfold frameInputPoint graphVelocity
  rw [hrow₀,hrow₁]
  have h0 : (0 : ℕ) < m := by omega
  have h1 : (1 : ℕ) < m := by omega
  simp [truncateInput,h0,h1]
  rfl

theorem loopFrameDomain_cutInput {m : ℕ} (hm : 3 ≤ m) {u : Path L InputJet} (hu : u ∈ loopFrameDomain S) :
    cutInput m u ∈ loopFrameDomain S :=
  ⟨chartReady_cutInput S (by omega) hu.1,
    show frameInput S (cutInput m u) ∈ frameDomain L from frameInput_cutInput S hm hu.1 ▸ hu.2⟩

theorem loopFrameDomain_cutInput_iff {m : ℕ} (hm : 3 ≤ m) (u : Path L InputJet) :
    cutInput m u ∈ loopFrameDomain S ↔ u ∈ loopFrameDomain S := by
  refine ⟨fun hu ↦ ?_,loopFrameDomain_cutInput S hm⟩
  have h := (chartReady_cutInput_iff S (show 2 ≤ m by omega) u).mp hu.1
  refine ⟨h,?_⟩
  change frameInput S u ∈ frameDomain L
  rw [← frameInput_cutInput S hm h]
  exact hu.2

theorem coefficientValue_cutInput {m : ℕ} (hm : 3 ≤ m) {u : Path L InputJet} (hu : u ∈ loopFrameDomain S)
    (i : Fin 3) : coefficientValue S i (cutInput m u) = coefficientValue S i u := by
  have hbg : backgroundFrameRows (cutInput m u) = backgroundFrameRows u := by
    apply ContinuousMap.ext
    intro x
    have h₀ : (0 : ℕ) < m := by omega
    have hs : Continuous (fun p : InputJet ↦ ![p.2.1 0 1,p.2.1 0 2,p.2.1 0 0]) := by
      refine continuous_pi fun i ↦ ?_
      have h (j : Fin 6) : Continuous (fun p : InputJet ↦ p.2.1 0 j) := by fun_prop
      fin_cases i
      · exact h 1
      · exact h 2
      · exact h 0
    rw [backgroundFrameRows,backgroundFrameRows,
      superposition_apply hs.continuousOn (fun _ ↦ mem_univ _),
      superposition_apply hs.continuousOn (fun _ ↦ mem_univ _),cutInput_apply]
    simp [truncateInput,h₀]
  have he := frameInput_cutInput S hm hu.1
  unfold coefficientValue recoveryValues recoveryInput loopFrameRows loopSecond loopFirst loopTangent speedField
  rw [hbg,he,graphRows_cutInput S hm (by decide : 1+2 ≤ 9) hu.1,read_cutInput (by omega : 2 ≤ m)]

end GPFilament.Coordinate
