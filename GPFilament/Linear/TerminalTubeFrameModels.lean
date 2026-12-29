/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TerminalTubeFrameJets
public import GPFilament.Approximation.InnerFieldFinitePart
import GPFilament.Approximation.ModulationTime
import GPFilament.Phase.IntegratedRest
import GPFilament.Inner.RelativePhaseFamily
import GPFilament.Approximation.MotionTaylorState

/-! # Slow jets of the curvature and finite-part coefficient of the first profile -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace NNReal

namespace GPFilament.TerminalTube

open PhaseKernel ProfileUpdate MotionTaylor InnerField Coordinate ContinuousLinearMap

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private theorem timeJets_pi {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T A : ℝ} {n : ℕ} (hT : 0 < T) (hA : 0 ≤ A) {J : ℝ → ℝ → Fin 3 → E}
    (hG : ∀ i, TimeJets T univ n (fun s t ↦ J s t i) A A A) :
    TimeJets T univ n J A A A := by
  have hJs : ContDiffOn ℝ ∞ (uncurry J) (uSet (Icc 0 T)) :=
    contDiffOn_pi.mpr fun i ↦ (hG i).smooth
  have h₁ (i : Fin 3) (s t : ℝ) (ht : t ∈ Icc 0 T) :
      timeRate T (fun s t ↦ J s t i) s t = timeRate T J s t i :=
    rate_map (g := J) hT ht hJs (mem_univ s) (ContinuousLinearMap.proj i)
  have h₂ (i : Fin 3) (s t : ℝ) (ht : t ∈ Icc 0 T) :
      timeRate T (timeRate T (fun s t ↦ J s t i)) s t = timeRate T (timeRate T J) s t i := by
    change derivWithin (timeRate T (fun s t ↦ J s t i) s) (Icc 0 T) t = _
    rw [derivWithin_congr (fun u hu ↦ h₁ i s u hu) (h₁ i s t ht)]
    exact rate_map (g := timeRate T J) hT ht
      (timeRate_smooth hT uniqueDiffOn_univ hJs) (mem_univ s) (ContinuousLinearMap.proj i)
  refine ⟨hJs, ?_, ?_, ?_⟩
  · intro t ht
    exact jet_pi (f := fun i s ↦ J s t i) uniqueDiffOn_univ hA (fun i ↦ (hG i).value t ht)
  · intro t ht
    exact (jet_pi (f := fun i s ↦ timeRate T (fun s t ↦ J s t i) s t)
      uniqueDiffOn_univ hA (fun i ↦ (hG i).rate t ht)).congr (fun s _ ↦ funext (fun i ↦ (h₁ i s t ht).symm))
  · intro t ht
    exact (jet_pi (f := fun i s ↦ timeRate T (timeRate T (fun s t ↦ J s t i)) s t)
      uniqueDiffOn_univ hA (fun i ↦ (hG i).accel t ht)).congr (fun s _ ↦ funext (fun i ↦ (h₂ i s t ht).symm))

set_option maxHeartbeats 950000
set_option maxSynthPendingDepth 4

theorem finite_part_slow_jets {L m₀ : ℝ} [Fact (0 < L)] (hm₀ : 0 < m₀)
    (n : ℕ) (M : ℕ → ℝ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ B ≥ 0, ∀ {T T' c : ℝ} {ell : ℝ → ℝ} {γ e₁ e₂ : ℝ → ℝ → ℝ³},
      0 < T → 0 < T' → 0 < c → c*T' = T →
      IsTubeFamily L 4 M m₀ (Icc 0 T') ell γ e₁ e₂ →
      TimeJets T univ (n+3) (fun s t ↦ γ s (t/c)) A A A →
      TimeJets T univ n (fun s t ↦ loopField L (γ · (t/c)) s) B B B := by
  obtain ⟨C,hC,hJB⟩ := boundedFamily_jetBound (H := ℝ) (E := ℝ³) 4 M
  let R : NNReal := ⟨‖packFieldJet‖*C,by positivity⟩
  let P₀ := ‖packFieldJet‖*A
  have hP₀ : 0 ≤ P₀ := by dsimp [P₀]; positivity
  let F : FieldPath (L := L) → ℝ³ := (ContinuousMap.evalCLM ℝ (0 : AddCircle L)) ∘ Coordinate.finitePart L
  have hF : ContDiffOn ℝ ∞ F (fieldDomain L) :=
    (ContinuousMap.evalCLM ℝ (0 : AddCircle L)).contDiff.comp_contDiffOn finitePart_smooth
  obtain ⟨B,hB,hModel⟩ := compose_time_model (H := ℝ) finitePart_domain_open
    (fieldOrbitCompact_compact R m₀) (fieldOrbitCompact_subset hm₀) hF n hP₀
  refine ⟨B,hB,?_⟩
  intro T T' c ell γ e₁ e₂ hT hT' hc hcT hTube hγ
  let Γ (s t : ℝ) := γ s (t/c)
  let J (s t : ℝ) (j : Fin 3) := iteratedDeriv (j.val+1) (Γ · t) s
  have hG (j : Fin 3) : TimeJets T univ n (fun s t ↦ J s t j) A A A := by
    exact timeJets_spatial_iterate (g := Γ) (k := j.val+1) (n := n) hT
      (hγ.of_le_order (by have := j.isLt; omega))
  have hJ := timeJets_pi (J := J) hT hA hG
  let f (s t : ℝ) := curveJetFamily Γ (s,t)
  have hf : TimeJets T univ n f P₀ P₀ P₀ := hJ.map hT uniqueDiffOn_univ packFieldJet
  have ht' {t : ℝ} (ht : t ∈ Icc 0 T) : t/c ∈ Icc 0 T' := ModulationTime.div_mem hc hcT ht
  have hp : ∀ t ∈ Icc 0 T, Periodic (f · t) L :=
    fun t ht ↦ curveJetFamily_periodic
      (K := Icc 0 T) (fun u hu ↦ (hTube.periodic _ (ht' hu)).1) t ht
  have hLift := lift_timeJets hT hf hp
  have hjFast : JetBound 1 (Domain (Icc 0 T')) (curveJetFamily γ) R :=
    curveJetFamily_jet (uniqueDiffOn_Icc hT') (hJB hTube.curve)
  have eq_orbit (s t : ℝ) :
      circleFamily L (uncurry f) (s,t) = circleFamily L (curveJetFamily γ) (s,t/c) := by
    rfl
  have hm : MapsTo (circleFamily L (uncurry f)) (uSet (Icc 0 T)) (fieldOrbitCompact (L := L) R m₀) :=
    fun p hp' ↦ (eq_orbit _ _).symm ▸
      fieldOrbit (uniqueDiffOn_Icc hT') hTube hm₀ hjFast ⟨mem_univ _,ht' hp'.2⟩
  have H := hModel (D := (univ : Set ℝ)) (g := curry (circleFamily L (uncurry f)))
    hT uniqueDiffOn_univ hm hLift
  have he (s t : ℝ) (ht : t ∈ Icc 0 T) :
      loopField L (γ · (t/c)) s = F (circleFamily L (uncurry f) (s,t)) := by
    rw [eq_orbit s t]
    change loopField L (γ · (t/c)) s =
      Coordinate.finitePart L (circleFamily L (curveJetFamily γ) (s,t/c)) 0
    exact (fieldOrbit_eval hTube hm₀ hjFast (x := (s,t/c)) ⟨mem_univ _,ht' ht⟩).symm
  have he₁ (s t : ℝ) (ht : t ∈ Icc 0 T) :
      timeRate T (fun s t ↦ loopField L (γ · (t/c)) s) s t =
        timeRate T (fun s t ↦ F (circleFamily L (uncurry f) (s,t))) s t :=
    derivWithin_congr (he s) (he s t ht)
  refine ⟨H.smooth.congr (fun p hp ↦ he p.1 p.2 hp.2),
    fun t ht ↦ (H.value t ht).congr (fun s _ ↦ he s t ht),
    fun t ht ↦ (H.rate t ht).congr (fun s _ ↦ he₁ s t ht), ?_⟩
  intro t ht
  exact (H.accel t ht).congr (fun s _ ↦ derivWithin_congr (he₁ s) (he₁ s t ht))

end GPFilament.TerminalTube
