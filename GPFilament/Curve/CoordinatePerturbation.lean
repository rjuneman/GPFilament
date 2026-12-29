/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateGeometry
public import GPFilament.Curve.CoordinateTimeDerivatives

/-! # Smooth chart perturbations in a fixed background -/

@[expose] public noncomputable section

open Function Filter Set
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.Coordinate

open FieldChart FieldRecovery FieldMaps

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {L : ℝ} [Fact (0 < L)]
variable {r σ R K : ℝ} (S : Solver L r σ (R+1) K)

/-- The change of the state jets in one fixed chart direction. -/
def perturbationJet (L : ℝ) (y : ℝ → ℝ²) (β : ℝ) : Path L InputJet :=
  toCircle L fun s ↦ (stateJet y β s,0)

omit [Fact (0 < L)] in
theorem perturbationJet_smooth_periodic {y : ℝ → ℝ²} (hy : IsSmoothPeriodic L y) (β : ℝ) :
    IsSmoothPeriodic L (fun s ↦ (stateJet y β s,(0 : BackgroundJet))) := by
  have h : IsSmoothPeriodic L (derivs 9 y) :=
    ⟨contDiff_pi.mpr fun i ↦ (hy.iteratedDeriv i.val).smooth,
      fun s ↦ funext fun i ↦ (hy.iteratedDeriv i.val).periodic s⟩
  exact ⟨(h.smooth.prodMk contDiff_const).prodMk contDiff_const,
    fun s ↦ Prod.ext (Prod.ext (h.periodic s) rfl) rfl⟩

omit [Fact (0 < L)] in
theorem input_perturbation {a δ 𝔠 β βy : ℝ} {b : Background} (hb : b.IsSmooth L a)
    {f y : ℝ → ℝ²} (hf : IsSmoothPeriodic L f) (hy : IsSmoothPeriodic L y) (τ : ℝ) :
    input L b (f + τ • y) (β + τ*βy) δ 𝔠 = input L b f β δ 𝔠 + τ • perturbationJet L y βy := by
  have h := hf.add (hy.const_smul τ)
  have h' := perturbationJet_smooth_periodic hy βy
  apply ContinuousMap.ext
  intro x
  obtain ⟨s,rfl⟩ := Quotient.exists_rep x
  rw [input_apply L hb h.smooth h.periodic,add_apply,smul_apply,input_apply L hb hf.smooth hf.periodic,
    perturbationJet,toCircle_apply h'.smooth.continuous h'.periodic]
  refine Prod.ext (Prod.ext ?_ rfl) (by simp)
  funext i
  change iteratedDeriv i.val (f + τ • y) s = iteratedDeriv i.val f s + τ • iteratedDeriv i.val y s
  rw [iteratedDeriv_add (hf.smooth.of_le (by simp)).contDiffAt ((hy.const_smul τ).smooth.of_le (by simp)).contDiffAt,
    iteratedDeriv_const_smul (hy.smooth.of_le (by simp)).contDiffAt]

/-- Evaluation of a smooth equivariant map along a smooth affine family of periodic inputs. -/
theorem affine_evaluation_smooth {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (Path L E)} {G : Path L E → Path L F} (hG : ContDiffOn ℝ ∞ G U)
    (he : TranslationEquivariant U G) {u v : ℝ → E} (hu : IsSmoothPeriodic L u) (hv : IsSmoothPeriodic L v)
    {I : Set ℝ} (hI : ∀ t ∈ I, toCircle L u + t • toCircle L v ∈ U) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ G (toCircle L u + p.2 • toCircle L v) (p.1 : AddCircle L))
      (univ ×ˢ I) := by
  let ev : Path L F →L[ℝ] F := ContinuousMap.evalCLM ℝ 0
  let w (p : ℝ × ℝ) := translateCircle p.1 (toCircle L u) + p.2 • translateCircle p.1 (toCircle L v)
  have hw : ContDiff ℝ ∞ w :=
    ((translateCircle_smooth hu).comp contDiff_fst).add
      (contDiff_snd.smul ((translateCircle_smooth hv).comp contDiff_fst))
  have heq (p : ℝ × ℝ) : w p = translateCircle p.1 (toCircle L u + p.2 • toCircle L v) := by
    apply ContinuousMap.ext
    intro x
    rfl
  refine (ev.contDiff.comp_contDiffOn (hG.comp hw.contDiffOn fun p hp ↦ ?_)).congr (fun p hp ↦ ?_)
  · rw [heq]
    exact (he p.1 _ (hI p.2 hp.2)).1
  · change _ = ev (G (w p))
    rw [heq,(he p.1 _ (hI p.2 hp.2)).2]
    change G (toCircle L u + p.2 • toCircle L v) (p.1 : AddCircle L) =
      translateCircle p.1 (G (toCircle L u + p.2 • toCircle L v)) 0
    rw [translateCircle_apply,zero_add]

/-- The recovered tangent graph as a function of the input jets. -/
def recoveredTangentGraph (u : Path L InputJet) : Path L ℝ :=
  S.graph (read L u)

theorem recoveredTangentGraph_smooth :
    ContDiffOn ℝ ∞ (recoveredTangentGraph S) (chartSet L σ (R+1)) :=
  S.graph_smooth.comp (read_smooth L).contDiffOn (mapsTo_preimage _ _)

theorem recoveredTangentGraph_translate :
    TranslationEquivariant (chartSet L σ (R+1)) (recoveredTangentGraph S) := by
  intro a u hu
  change read L u ∈ chartDomain L σ (R+1) at hu
  refine ⟨?_,?_⟩
  · change read L (translateCircle a u) ∈ chartDomain L σ (R+1)
    rw [read_translate]
    exact (S.graph_translate a _ hu).1
  · unfold recoveredTangentGraph
    rw [read_translate,(S.graph_translate a _ hu).2]

theorem input_perturbation_small {ε : ℝ} {f y : ℝ → ℝ²} {β βy : ℝ}
    (hf : IsSmoothPeriodic L f) (hy : IsSmoothPeriodic L y)
    (hsmall : ∀ s i, i ≤ 3 → ‖iteratedDeriv i f s‖ < ε) (hβ : |β| < ε) :
    ∃ d > 0, ∀ τ, |τ| < d →
      (∀ s i, i ≤ 3 → ‖iteratedDeriv i (f + τ • y) s‖ < ε) ∧ |β + τ*βy| < ε := by
  let F (i : Fin 4) := toCircle L (iteratedDeriv i.val f)
  let Y (i : Fin 4) := toCircle L (iteratedDeriv i.val y)
  have hF (i : Fin 4) : ‖F i‖ < ε := by
    obtain ⟨x,_,hx⟩ := (isCompact_univ (X := AddCircle L)).exists_isMaxOn univ_nonempty
      (F i).continuous.norm.continuousOn
    have hnorm : ‖F i‖ ≤ ‖F i x‖ := (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t ↦ hx (mem_univ t)
    obtain ⟨s,rfl⟩ := Quotient.exists_rep x
    refine hnorm.trans_lt ?_
    rw [show F i (s : AddCircle L) = iteratedDeriv i.val f s from
      toCircle_apply (hf.iteratedDeriv i.val).smooth.continuous (hf.iteratedDeriv i.val).periodic s]
    exact hsmall s i.val (by omega)
  let U : Set ℝ := {τ | ∀ i : Fin 4, ‖F i + τ • Y i‖ < ε} ∩ {τ | |β + τ*βy| < ε}
  have hU : IsOpen U := by
    have hβopen : IsOpen {τ : ℝ | |β + τ*βy| < ε} :=
      isOpen_lt ((continuous_const.add (continuous_id.mul continuous_const)).abs) continuous_const
    have hFopen (i : Fin 4) : IsOpen {τ : ℝ | ‖F i + τ • Y i‖ < ε} :=
      isOpen_lt ((continuous_const.add (continuous_id.smul continuous_const)).norm) continuous_const
    change IsOpen ({τ | ∀ i : Fin 4, ‖F i + τ • Y i‖ < ε} ∩ _)
    rw [show {τ : ℝ | ∀ i : Fin 4, ‖F i + τ • Y i‖ < ε} =
      ⋂ i : Fin 4, {τ : ℝ | ‖F i + τ • Y i‖ < ε} by ext τ; simp]
    exact (isOpen_iInter_of_finite hFopen).inter hβopen
  have hz : (0 : ℝ) ∈ U := ⟨fun i ↦ by simpa only [zero_smul,add_zero] using hF i,by simpa using hβ⟩
  obtain ⟨d,hd,hsub⟩ := Metric.isOpen_iff.mp hU 0 hz
  refine ⟨d,hd,fun τ hτ ↦ ?_⟩
  have hh : τ ∈ U := hsub (by simpa [Metric.mem_ball,Real.dist_eq] using hτ)
  refine ⟨fun s i hi ↦ ?_,hh.2⟩
  let k : Fin 4 := ⟨i,by omega⟩
  have he : (F k + τ • Y k) (s : AddCircle L) = iteratedDeriv i (f + τ • y) s := by
    rw [add_apply,smul_apply,show F k (s : AddCircle L) = iteratedDeriv i f s from
      toCircle_apply (hf.iteratedDeriv i).smooth.continuous (hf.iteratedDeriv i).periodic s,
      show Y k (s : AddCircle L) = iteratedDeriv i y s from
        toCircle_apply (hy.iteratedDeriv i).smooth.continuous (hy.iteratedDeriv i).periodic s]
    rw [iteratedDeriv_add (hf.smooth.of_le (by simp)).contDiffAt ((hy.const_smul τ).smooth.of_le (by simp)).contDiffAt,
      iteratedDeriv_const_smul (hy.smooth.of_le (by simp)).contDiffAt]
  rw [← he]
  exact ((F k + τ • Y k).norm_coe_le_norm _).trans_lt (hh.1 k)

end GPFilament.Coordinate
