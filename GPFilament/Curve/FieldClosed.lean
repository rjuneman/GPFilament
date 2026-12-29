/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.FieldResult
import all GPFilament.Curve.FinitePart
import all GPFilament.Curve.FinitePartIntegrals

/-! # A closed set of jets inside the domain of the reduced field

The domain of the reduced field is open. The jets of all small graphs over bounded backgrounds lie in a closed subset of it, which is
invariant under translations: the bounds hold there with a reserve. So a set of such jets that is relatively compact in `C⁰` has its closure
in the domain. -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace Matrix

namespace GPFilament.FieldClosed

open FieldChart FieldPoint FieldRecovery FieldMaps FieldVelocity FieldResult
open _root_.GPFilament.Field

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {L : ℝ} [Fact (0 < L)]

/-- The jets whose low chart components are at most `ε` and whose other chart components are at most `R`. -/
def bounded (L ε R : ℝ) : Set (Path L InputJet) :=
  {u | ∀ x, (∀ i : Fin 8, i.val < 5 → |read L u x i| ≤ ε) ∧ ∀ i : Fin 8, 5 ≤ i.val → |read L u x i| ≤ R}

/-- The jets in `bounded` for which the divided differences of the curve have the lower bound `R⁻¹ / 2`. -/
def inside {r ρ R K : ℝ} (S : Solver L r ρ (R+1) K) (ε : ℝ) : Set (Path L InputJet) :=
  bounded L ε R ∩ {u | ∀ y : OffsetSpace L, R⁻¹/2 ≤ ‖(averageJets L (jets S u) y).1‖}

omit [Fact (0 < L)] in
theorem bounded_translate {ε R : ℝ} (a : ℝ) {u : Path L InputJet} (hu : u ∈ bounded L ε R) :
    translateCircle a u ∈ bounded L ε R := by
  intro x
  rw [read_translate,translateCircle_apply]
  exact hu _

theorem bounded_closed (ε R : ℝ) : IsClosed (bounded L ε R) := by
  have hc (x : AddCircle L) (i : Fin 8) : Continuous fun u : Path L InputJet ↦ |read L u x i| :=
    ((ChartPoint.coord_smooth i).continuous.comp
      ((continuous_eval_const x).comp (read_smooth L).continuous)).abs
  simp only [bounded,ofPred_forall,ofPred_and]
  exact isClosed_iInter fun x ↦ (isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ isClosed_le (hc x i) continuous_const).inter
    (isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ isClosed_le (hc x i) continuous_const)

/-- `chartNormal` does not depend on the coordinate with the number 4, the angle. -/
private theorem chartNormal_congr {u v : ChartJet} (h : ∀ i : Fin 8, i ≠ 4 → u i = v i) (φ : ℝ) :
    chartNormal u φ = chartNormal v φ := by
  unfold chartNormal
  rw [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),h 5 (by decide),
    h 6 (by decide),h 7 (by decide)]

/-- The bounds of the solver make the radicand positive, so the graph and its derivatives are defined on `bounded`. -/
theorem bounded_ready {r ρ R K ε : ℝ} (S : Solver L r ρ (R+1) K) (hε : ε < ρ) : bounded L ε R ⊆ chartReady S := by
  intro u hu
  have hc : read L u ∈ chartDomain L ρ (R+1) := fun x ↦
    ⟨fun i hi ↦ ((hu x).1 i hi).trans_lt hε, fun i hi ↦ ((hu x).2 i hi).trans_lt (lt_add_one R)⟩
  obtain ⟨hn,hl⟩ := S.localBounds _ hc
  refine ⟨hc,by linarith,fun x ↦ ?_⟩
  have hx := hn x
  rw [read_apply] at hx
  let w : Point 0 := restrict 0 (restrict 1 (truncate (addChart S u x)))
  have hw (i : Fin 8) (hi : i ≠ 4) : controls w i = chartInput (u x) i := by
    fin_cases i <;> simp [controls,chartInput] at hi ⊢ <;> rfl
  change 0 < S.speed (read L u) ^ 2 - (chartNormal (controls w) (S.graph (read L u) x)).1 ^ 2 -
    (chartNormal (controls w) (S.graph (read L u) x)).2 ^ 2
  rw [chartNormal_congr hw]
  nlinarith

theorem inside_translate {r ρ R K ε : ℝ} (S : Solver L r ρ (R+1) K) (hε : ε < ρ) (a : ℝ) {u : Path L InputJet}
    (hu : u ∈ inside S ε) : translateCircle a u ∈ inside S ε := by
  refine ⟨bounded_translate a hu.1,fun y ↦ ?_⟩
  rw [(jets_built S).2 a u (bounded_ready S hε hu.1),jets_translate]
  exact hu.2 _

theorem inside_closed {r ρ R K ε : ℝ} (S : Solver L r ρ (R+1) K) (hε : ε < ρ) : IsClosed (inside S ε) := by
  have hj : ContinuousOn (fun u ↦ averageJets L (jets S u)) (bounded L ε R) :=
    (averageJets L).continuous.comp_continuousOn ((jets_built S).1.continuousOn.mono (bounded_ready S hε))
  have hF : IsClosed {v : C(OffsetSpace L,ℝ³ × ℝ³ × ℝ³) | ∀ y, R⁻¹/2 ≤ ‖(v y).1‖} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun y ↦ isClosed_le continuous_const (continuous_eval_const y).fst.norm
  exact hj.preimage_isClosed_of_isClosed (bounded_closed ε R) hF

theorem inside_ready {r ρ R K ε : ℝ} (hR : 0 < R) (S : Solver L r ρ (R+1) K) (hε : ε < ρ) : inside S ε ⊆ ready S :=
  fun _ hu ↦ ⟨bounded_ready S hε hu.1,(domain_iff _).mpr fun y ↦
    norm_pos_iff.mp ((half_pos (inv_pos.mpr hR)).trans_le (hu.2 y))⟩

/-- The jet of a graph is in the closed set if its curve is close to the background. -/
theorem input_inside {r ρ R K ε 𝔞 δ C : ℝ} (S : Solver L r ρ (R+1) K) {b : Background} (hb : b.IsSmooth L 𝔞)
    (hB : b.IsBounded L R δ C) {f : ℝ → ℝ²} {β : ℝ} (hf : ContDiff ℝ ∞ f) (hp : Periodic f L)
    (h₀ : ∀ s, ‖f s‖ < ε) (h₁ : ∀ s, ‖deriv f s‖ < ε) (hβ : |β| < ε) {g : ℝ → ℝ} (hg : IsSmoothPeriodic L g)
    (hJ : ∀ s : ℝ, jets S (input L b f β δ C) (s : AddCircle L) = fieldJet (b.graph f g) s)
    (hclose : ∀ s, ‖deriv (b.graph f g) s - deriv b.c s‖ < R⁻¹/2) : input L b f β δ C ∈ inside S ε := by
  constructor
  · intro x
    obtain ⟨s,rfl⟩ := Quotient.exists_rep x
    rw [read_input L hb hf hp]
    exact ⟨fun i hi ↦ (chart_low_strict (h₀ s) (h₁ s) hβ i hi).le,chart_high_bound hb hB f β s⟩
  · intro y
    obtain ⟨x,h⟩ := y
    obtain ⟨s,rfl⟩ := Quotient.exists_rep x
    have hΓ := graph_smooth hb hf hg.smooth
    rw [← toCircle_of_eval hJ,averageJets_curve ⟨hΓ,graph_periodic hb hp hg.periodic⟩]
    exact graph_chord_lower hB hb.loop.framed.smooth hΓ hclose s h.val h.property

end GPFilament.FieldClosed

end
