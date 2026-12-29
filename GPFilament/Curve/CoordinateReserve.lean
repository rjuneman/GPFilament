/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateBaseline
import all GPFilament.Curve.Frame

/-! # A compact family of zero-graph coordinate inputs -/

@[expose] public noncomputable section

open Function Set Metric
open scoped ContDiff

namespace GPFilament.Coordinate

open FieldChart FieldRecovery FieldMaps

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {L : ℝ} [Fact (0 < L)]
variable {r σ R K : ℝ} (S : Solver L r σ (R+1) K)

theorem norm_truncateInput_le (m : ℕ) (u : InputJet) : ‖truncateInput m u‖ ≤ ‖u‖ := by
  have hr : 0 ≤ ‖u‖ := norm_nonneg _
  change max (max ‖(truncateInput m u).1.1‖ ‖u.1.2‖)
    (max ‖(truncateInput m u).2.1‖ ‖u.2.2‖) ≤ _
  refine (max_le_iff).mpr ⟨max_le ?_ ((norm_snd_le u.1).trans (norm_fst_le u)),
    max_le ?_ ((norm_snd_le u.2).trans (norm_snd_le u))⟩
  · refine (pi_norm_le_iff_of_nonneg hr).mpr fun i ↦ ?_
    by_cases hi : i.val < m
    · simp only [truncateInput,ite_eq_left hi]
      exact ((norm_le_pi_norm u.1.1 _).trans (norm_fst_le u.1)).trans (norm_fst_le u)
    · simp [truncateInput,hi]
  · refine (pi_norm_le_iff_of_nonneg hr).mpr fun i ↦ (pi_norm_le_iff_of_nonneg hr).mpr fun j ↦ ?_
    by_cases hij : i.val < m ∧ j.val < 3
    · simp only [truncateInput,ite_eq_left hij]
      exact (((norm_le_pi_norm _ j).trans (norm_le_pi_norm u.2.1 _)).trans (norm_fst_le u.2)).trans (norm_snd_le u)
    · simp [truncateInput,hij]

private theorem stateJet_zero (s : ℝ) : stateJet (0 : ℝ → ℝ²) 0 s = 0 := by
  refine Prod.ext ?_ rfl
  funext i
  change iteratedDeriv i.val (fun _ : ℝ ↦ (0 : ℝ²)) s = 0
  simp

omit [Fact (0 < L)] in
private theorem baselineJet_norm {δ 𝔠 : ℝ} {b : Background} (hB : b.IsBounded L R δ 𝔠) (s : ℝ) :
    ‖(stateJet (0 : ℝ → ℝ²) 0 s,backgroundJet b δ 𝔠 s)‖ ≤ R := by
  rw [stateJet_zero,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
  exact (hB.1 s).le

/-- Coordinate inputs of the zero graphs over the admissible backgrounds. -/
def baselineInputs (L R : ℝ) [Fact (0 < L)] : Set (CoordinateInput L) :=
  {p | ∃ (b : Background) (a δ 𝔠 : ℝ), b.IsSmooth L a ∧ b.IsBounded L R δ 𝔠 ∧
    p = coordinateInput (input L b 0 0 δ 𝔠)}

/-- Both parts of a zero-graph input have the same uniform bounds. -/
theorem baselineInputs_lipschitz (hR : 0 ≤ R) :
    let B : NNReal := ⟨R,hR⟩
    let D : Set (Path L InputJet) := {u | (∀ x, ‖u x‖ ≤ B) ∧ LipschitzWith B u}
    baselineInputs L R ⊆ D ×ˢ D := by
  intro B D p hp
  obtain ⟨b,a,δ,𝔠,hb,hB,rfl⟩ := hp
  have hf : ContDiff ℝ ∞ (0 : ℝ → ℝ²) := contDiff_const
  have hp0 : Periodic (0 : ℝ → ℝ²) L := fun _ ↦ rfl
  let u (s : ℝ) := (stateJet (0 : ℝ → ℝ²) 0 s,backgroundJet b δ 𝔠 s)
  let p₀ (s : ℝ) := truncateInput 3 (u s)
  let p₁ (s : ℝ) := shiftedInput 3 (by decide) (u s)
  have hactual : IsSmoothPeriodic L p₀ ∧ coordinateInput (input L b 0 0 δ 𝔠) =
      (toCircle L p₀,toCircle L (deriv p₀)) := coordinateInput_actual hb hf hp0
  have hrate (s : ℝ) : deriv p₀ s = p₁ s := (hasDerivAt_cutInput_jet hb hf 0 δ 𝔠 3 (by decide) s).deriv
  have h₁ : IsSmoothPeriodic L p₁ := (show deriv p₀ = p₁ from funext hrate) ▸ hactual.1.deriv
  rw [hactual.2,show deriv p₀ = p₁ from funext hrate]
  have h₁d (s : ℝ) : ‖deriv p₁ s‖ ≤ B := by
    have h := (hasDerivAt_shiftedInput_jet hb hf 0 δ 𝔠 s).deriv
    change ‖deriv (fun x ↦ shiftedInput 3 _ (u x)) s‖ ≤ _
    rw [h]
    exact (norm_shiftedInput_le _ _ _).trans ((norm_shiftedInput_le _ _ _).trans (baselineJet_norm hB s))
  refine ⟨⟨fun x ↦ ?_,lipschitz_circle_of_deriv hactual.1 fun s ↦ ?_⟩,
    ⟨fun x ↦ ?_,lipschitz_circle_of_deriv h₁ h₁d⟩⟩
  · obtain ⟨s,rfl⟩ := Quotient.exists_rep x
    rw [toCircle_apply hactual.1.smooth.continuous hactual.1.periodic]
    exact (norm_truncateInput_le _ _).trans (baselineJet_norm hB s)
  · rw [hrate]
    exact (norm_shiftedInput_le _ _ _).trans (baselineJet_norm hB s)
  · obtain ⟨s,rfl⟩ := Quotient.exists_rep x
    rw [toCircle_apply h₁.smooth.continuous h₁.periodic]
    exact (norm_shiftedInput_le _ _ _).trans (baselineJet_norm hB s)

/-- Uniform transversality for the loop frame on a closed set of retained jets. -/
def frameReserve (ε : ℝ) : Set (Path L InputJet) :=
  {u ∈ FieldClosed.bounded L ε R |
    ∀ x, (1/2 : ℝ) ≤ ‖Field.cross (frameRow 0 (frameInput S u x)) (frameRow 2 (frameInput S u x))‖}

theorem frameReserve_closed {ε : ℝ} (hε : ε < σ) : IsClosed (frameReserve S ε) := by
  have hC (x : AddCircle L) : Continuous fun v : Path L FrameJet ↦
      ‖Field.cross (frameRow 0 (v x)) (frameRow 2 (v x))‖ := by
    let e : Continuous (fun v : Path L FrameJet ↦ v x) := continuous_eval_const x
    exact ((Field.cross.continuous.comp ((frameRow 0).continuous.comp e)).clm_apply
      ((frameRow 2).continuous.comp e)).norm
  have hF : IsClosed {v : Path L FrameJet | ∀ x, (1/2 : ℝ) ≤
      ‖Field.cross (frameRow 0 (v x)) (frameRow 2 (v x))‖} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun x ↦ isClosed_le continuous_const (hC x)
  exact ((frameInput_built S).1.continuousOn.mono (FieldClosed.bounded_ready S hε)).preimage_isClosed_of_isClosed
    (FieldClosed.bounded_closed ε R) hF

theorem frameReserve_domain {ε : ℝ} (hε : ε < σ) : frameReserve S ε ⊆ loopFrameDomain S :=
  fun _ hu ↦ ⟨FieldClosed.bounded_ready S hε hu.1,fun x ↦
    norm_pos_iff.mp ((show (0 : ℝ) < 1/2 by norm_num).trans_le (hu.2 x))⟩

theorem frameReserve_translate {ε : ℝ} (hε : ε < σ) (a : ℝ) {u : Path L InputJet}
    (hu : u ∈ frameReserve S ε) : translateCircle a u ∈ frameReserve S ε := by
  refine ⟨FieldClosed.bounded_translate a hu.1,fun x ↦ ?_⟩
  rw [(frameInput_built S).2 a u (FieldClosed.bounded_ready S hε hu.1),translateCircle_apply]
  exact hu.2 _

theorem baseline_mem_frameReserve {a δ 𝔠 : ℝ} {b : Background} (hb : b.IsSmooth L a)
    (hB : b.IsBounded L R δ 𝔠) (h : RecoveredGraph S b 0 0 0 1 δ 𝔠) :
    (coordinateInput (input L b 0 0 δ 𝔠)).1 ∈ frameReserve S 0 := by
  let u := input L b 0 0 δ 𝔠
  refine ⟨?_,?_⟩
  · intro x
    obtain ⟨s,rfl⟩ := Quotient.exists_rep x
    change (∀ i : Fin 8, i.val < 5 → |read L (cutInput 3 u) (s : AddCircle L) i| ≤ 0) ∧
      ∀ i : Fin 8, 5 ≤ i.val → |read L (cutInput 3 u) (s : AddCircle L) i| ≤ R
    rw [read_cutInput (by decide),show u = input L b (fun _ ↦ 0) 0 δ 𝔠 from rfl,
      read_input L hb contDiff_const (fun _ ↦ rfl)]
    exact ⟨chart_low_bound (by simp) (by simp) (by simp),chart_high_bound hb hB 0 0 s⟩
  · intro x
    obtain ⟨s,rfl⟩ := Quotient.exists_rep x
    change (1/2 : ℝ) ≤ ‖Field.cross (frameRow 0 (frameInput S (cutInput 3 u) (s : AddCircle L)))
      (frameRow 2 (frameInput S (cutInput 3 u) (s : AddCircle L)))‖
    have h₀ := h.frameInput
    rw [zeroGraph_eq] at h₀
    rw [frameInput_cutInput S (by decide) h.ready.1,h₀]
    have hT : IsSmoothPeriodic L (framedTangent 1 b.c) := by
      rw [show framedTangent 1 b.c = deriv b.c from funext fun _ ↦ by simp [framedTangent]]
      exact (show IsSmoothPeriodic L b.c from ⟨hb.loop.framed.smooth,hb.loop.periodic⟩).deriv
    have hj := frameJet_smooth_periodic hT ⟨hb.loop.framed.smooth_fst,hb.loop.periodic_fst⟩
    rw [toCircle_apply hj.smooth.continuous hj.periodic]
    change (1/2 : ℝ) ≤ ‖Field.cross (framedTangent 1 b.c s) (b.e₁ s)‖
    rw [show Field.cross (framedTangent 1 b.c s) (b.e₁ s) = b.e₂ s by
      simpa [framedTangent,NormalKernel.columns_apply,NormalKernel.rotR_apply] using
        NormalKernel.cross_tangent_columns hb.loop.framed s !₂[1,0]]
    have hnorm : ‖b.e₂ s‖ = 1 := (hb.loop.framed.orthonormal s).norm_eq_one 1
    norm_num [hnorm]

/-- In the low chart norm, both coordinate inputs stay close to the zero graph. -/
theorem coordinateInput_near_zero {a δ 𝔠 β ε : ℝ} {b : Background} {f : ℝ → ℝ²}
    (hb : b.IsSmooth L a) (hf : ContDiff ℝ ∞ f) (hp : Periodic f L) (hε : 0 ≤ ε)
    (hsmall : ∀ s i, i ≤ 3 → ‖iteratedDeriv i f s‖ ≤ ε) (hβ : |β| ≤ ε) :
    dist (coordinateInput (input L b f β δ 𝔠)) (coordinateInput (input L b 0 0 δ 𝔠)) ≤ ε := by
  rw [dist_eq_norm,Prod.norm_def,max_le_iff]
  have hbase (s : ℝ) : input L b 0 0 δ 𝔠 (s : AddCircle L) = (0,backgroundJet b δ 𝔠 s) := by
    change input L b (fun _ ↦ 0) 0 δ 𝔠 (s : AddCircle L) = _
    rw [input_apply L hb contDiff_const (fun _ ↦ rfl),show stateJet (fun _ ↦ 0) 0 s = 0 from stateJet_zero s]
  constructor
  · refine (ContinuousMap.norm_le _ hε).2 fun x ↦ ?_
    obtain ⟨s,rfl⟩ := Quotient.exists_rep x
    change ‖cutInput 3 (input L b f β δ 𝔠) (s : AddCircle L) -
      cutInput 3 (input L b 0 0 δ 𝔠) (s : AddCircle L)‖ ≤ ε
    rw [cutInput_apply,cutInput_apply,input_apply L hb hf hp,hbase]
    change ‖truncateInputCLM 3 (stateJet f β s,backgroundJet b δ 𝔠 s) -
      truncateInputCLM 3 (0,backgroundJet b δ 𝔠 s)‖ ≤ ε
    rw [← map_sub,show ((stateJet f β s,backgroundJet b δ 𝔠 s) -
      ((0 : StateJet),backgroundJet b δ 𝔠 s)) = (stateJet f β s,0) by simp]
    change max (max ‖(fun i : Fin 9 ↦ if i.val < 3 then iteratedDeriv i.val f s else 0)‖ |β|)
      ‖(truncateInput 3 (stateJet f β s,0)).2‖ ≤ ε
    have hzero : (truncateInput 3 (stateJet f β s,0)).2 = 0 := by
      refine Prod.ext ?_ rfl
      funext i j
      simp [truncateInput]
    rw [hzero,norm_zero,max_le_iff,max_le_iff]
    refine ⟨⟨(pi_norm_le_iff_of_nonneg hε).2 fun i ↦ ?_,hβ⟩,hε⟩
    · by_cases hi : i.val < 3
      · simpa only [ite_eq_left hi] using hsmall s i.val (by omega)
      · simp [hi,hε]
  · refine (ContinuousMap.norm_le _ hε).2 fun x ↦ ?_
    obtain ⟨s,rfl⟩ := Quotient.exists_rep x
    change ‖shiftRows 3 _ (input L b f β δ 𝔠) (s : AddCircle L) -
      shiftRows 3 _ (input L b 0 0 δ 𝔠) (s : AddCircle L)‖ ≤ ε
    rw [shiftRows,shiftRows]
    rw [superposition_apply (shiftedInput_smooth 3 _).continuous.continuousOn (fun _ ↦ mem_univ _),
      superposition_apply (shiftedInput_smooth 3 _).continuous.continuousOn (fun _ ↦ mem_univ _),
      input_apply L hb hf hp,hbase]
    change ‖shiftedInputCLM 3 (by decide) (stateJet f β s,backgroundJet b δ 𝔠 s) -
      shiftedInputCLM 3 (by decide) (0,backgroundJet b δ 𝔠 s)‖ ≤ ε
    rw [← map_sub,show ((stateJet f β s,backgroundJet b δ 𝔠 s) -
      ((0 : StateJet),backgroundJet b δ 𝔠 s)) = (stateJet f β s,0) by simp]
    change max (max ‖(shiftedInput 3 (by decide) (stateJet f β s,0)).1.1‖ ‖(0 : ℝ)‖)
      ‖(shiftedInput 3 (by decide) (stateJet f β s,0)).2‖ ≤ ε
    have hzero : (shiftedInput 3 (by decide) (stateJet f β s,0)).2 = 0 := by
      refine Prod.ext ?_ rfl
      funext i j
      simp [shiftedInput]
    rw [hzero,norm_zero,norm_zero,max_le_iff,max_le_iff]
    refine ⟨⟨(pi_norm_le_iff_of_nonneg hε).2 fun i ↦ ?_,hε⟩,hε⟩
    · by_cases hi : i.val < 3
      · simpa only [shiftedInput,dite_eq_left hi,stateJet,derivs] using hsmall s (i.val+1) (by omega)
      · simp [shiftedInput,hi,hε]

end GPFilament.Coordinate
