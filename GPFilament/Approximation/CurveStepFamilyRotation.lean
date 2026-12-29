/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CurveStepRotation
public import GPFilament.Approximation.CurveStepFamilyPath
import GPFilament.Phase.ProjectionIdentity
import GPFilament.Inner.RelativePhaseTurn
import GPFilament.Approximation.ModulationTime
import GPFilament.Approximation.MotionTaylorState
import GPFilament.Approximation.MotionTaylorRemainder
import GPFilament.Approximation.DefectIncrementBounds

/-! # Joint bounds for normal turns and rates -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff InnerProductSpace Matrix Real

namespace GPFilament.CurveStep

open ModulationTime MotionTaylor PhaseKernel ChartMotion RelativePhase EuclideanSpace

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem family_normal_turn_bound {L : ℝ} {n : ℤ} {D B : ℝ} {K : Set P} {k : ℕ}
    (hK : UniqueDiffOn ℝ K) (hD : 1 ≤ D) (hn : |turnFrequency L n| ≤ D)
    {f : ℝ → P → ℝ²} (hf : JetBound k (Domain K) (uncurry f) B) :
    JetBound k (Domain K) (uncurry fun s t ↦ normalTurn (turnFrequency L n*s) (f s t))
      (rotationBound k D ℝ² * B) := by
  have hS : UniqueDiffOn ℝ (Domain K) := uniqueDiffOn_univ.prod hK
  let Q := (planeRotation (Real.pi/2)).toLinearIsometry.toContinuousLinearMap
  have hQ : ‖Q‖ ≤ 1 := by
    refine Q.opNorm_le_bound zero_le_one fun x ↦ ?_
    change ‖planeRotation (Real.pi/2) x‖ ≤ 1*‖x‖
    rw [LinearIsometryEquiv.norm_map,one_mul]
  have ha := trig_jetBound hK (N := k) hD hn
    Real.contDiff_cos Real.abs_iteratedDeriv_cos_le_one
  have hb := trig_jetBound hK (N := k) hD hn
    Real.contDiff_sin Real.abs_iteratedDeriv_sin_le_one
  have hc := ha.bilinear (lsmul ℝ ℝ (E := ℝ²)) hf hS
  have hd := hb.bilinear (lsmul ℝ ℝ (E := ℝ²)) (jet_clm hS hf Q hQ) hS
  refine ((hc.add (jet_const_smul hd hS (by norm_num : |(-1:ℝ)| ≤ 1)) hS).mono (le_of_eq ?_)).congr ?_
  · unfold rotationBound
    ring
  · intro p _
    change normalTurn (turnFrequency L n*p.1) (f p.1 p.2) =
      Real.cos (turnFrequency L n*p.1) • f p.1 p.2 + (-1:ℝ) •
        (Real.sin (turnFrequency L n*p.1) • planeRotation (Real.pi/2) (f p.1 p.2))
    simp only [normalTurn_apply,neg_one_smul,sub_eq_add_neg]
    congr 2
    rw [planeRotation_apply]
    simp [Real.cos_pi_div_two,Real.sin_pi_div_two,rotPlane]

private theorem family_turn_rate {c L : ℝ} {K : Set P} (hK : UniqueDiffOn ℝ K) {e : P} (n : ℤ)
    {e₁ e₂ : ℝ → P → ℝ³}
    (h₁ : ContDiffOn ℝ ∞ (uncurry e₁) (Domain K))
    (h₂ : ContDiffOn ℝ ∞ (uncurry e₂) (Domain K))
    (s : ℝ) {v : P} (hv : v ∈ K) :
    (familyDirectionalRate K c e (fun s v ↦ (turnFrame L n (e₁ · v) (e₂ · v)).1 s) s v,
      familyDirectionalRate K c e (fun s v ↦ (turnFrame L n (e₁ · v) (e₂ · v)).2 s) s v) =
      ((turnFrame L n (familyDirectionalRate K c e e₁ · v) (familyDirectionalRate K c e e₂ · v)).1 s,
        (turnFrame L n (familyDirectionalRate K c e e₁ · v) (familyDirectionalRate K c e e₂ · v)).2 s) := by
  let a := Real.cos (turnFrequency L n*s)
  let b := Real.sin (turnFrequency L n*s)
  let u := e₁ s
  let w := e₂ s
  have hu : ContDiffOn ℝ ∞ u K := h₁.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun v hv ↦ show (s,v) ∈ Domain K from ⟨mem_univ _,hv⟩)
  have hw : ContDiffOn ℝ ∞ w K := h₂.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun v hv ↦ show (s,v) ∈ Domain K from ⟨mem_univ _,hv⟩)
  have hu' := (hu v hv).differentiableWithinAt (by simp)
  have hw' := (hw v hv).differentiableWithinAt (by simp)
  change (c⁻¹ • fderivWithin ℝ (a • u + b • w) K v e,
      c⁻¹ • fderivWithin ℝ ((-b) • u + a • w) K v e) =
    (a • (c⁻¹ • fderivWithin ℝ u K v e) +
      b • (c⁻¹ • fderivWithin ℝ w K v e),
      -b • (c⁻¹ • fderivWithin ℝ u K v e) +
      a • (c⁻¹ • fderivWithin ℝ w K v e))
  rw [fderivWithin_add (hK v hv) (hu'.const_smul _) (hw'.const_smul _),
    fderivWithin_add (hK v hv) (hu'.const_smul _) (hw'.const_smul _)]
  simp only [fderivWithin_const_smul (hK v hv) hu',fderivWithin_const_smul (hK v hv) hw',
    add_apply, smul_apply, smul_add, smul_smul]
  simp only [u,w,mul_comm c⁻¹]

theorem family_turned_rate_bounds {L c D : ℝ} {K : Set P} {e : P} {n : ℤ} {k : ℕ} {M : ℕ → ℝ}
    (hK : UniqueDiffOn ℝ K) (hD : 1 ≤ D) (hn : |turnFrequency L n| ≤ D)
    {e₁ e₂ : ℝ → P → ℝ³}
    (h₁ : ContDiffOn ℝ ∞ (uncurry e₁) (Domain K))
    (h₂ : ContDiffOn ℝ ∞ (uncurry e₂) (Domain K))
    (hr₁ : IsBoundedFamily k M K (familyDirectionalRate K c e e₁))
    (hr₂ : IsBoundedFamily k M K (familyDirectionalRate K c e e₂)) :
    let V (j : ℕ) := rotationBound j D ℝ³ * orderBound M j
    IsBoundedFamily k V K (familyDirectionalRate K c e (fun s v ↦ (turnFrame L n (e₁ · v) (e₂ · v)).1 s)) ∧
    IsBoundedFamily k V K (familyDirectionalRate K c e (fun s v ↦ (turnFrame L n (e₁ · v) (e₂ · v)).2 s)) := by
  intro V
  have hS : UniqueDiffOn ℝ (Domain K) := uniqueDiffOn_univ.prod hK
  have H {j : ℕ} (hj : j ≤ k) :
      JetBound j (Domain K) (uncurry (familyDirectionalRate K c e e₁)) (orderBound M j) ∧
        JetBound j (Domain K) (uncurry (familyDirectionalRate K c e e₂)) (orderBound M j) := by
    exact ⟨jet_of_family (orderBound_nonneg M j) (finite_family_mono hr₁ hj (fun i hi ↦ le_orderBound M hi)),
      jet_of_family (orderBound_nonneg M j) (finite_family_mono hr₂ hj (fun i hi ↦ le_orderBound M hi))⟩
  constructor <;> apply orderwise_family
  · intro j hj
    have ha := trig_jetBound hK (N := j) hD hn Real.contDiff_cos Real.abs_iteratedDeriv_cos_le_one
    have hb := trig_jetBound hK (N := j) hD hn Real.contDiff_sin Real.abs_iteratedDeriv_sin_le_one
    have HH := (ha.bilinear (lsmul ℝ ℝ (E := ℝ³)) (H hj).1 hS).add
      (hb.bilinear (lsmul ℝ ℝ (E := ℝ³)) (H hj).2 hS) hS
    refine family_of_jet ((HH.mono (le_of_eq (by unfold V rotationBound; ring))).congr ?_)
    intro p hp
    exact congrArg Prod.fst (family_turn_rate (L := L) (c := c) (e := e) hK n h₁ h₂ p.1 hp.2)
  · intro j hj
    have ha := trig_jetBound hK (N := j) hD hn Real.contDiff_cos Real.abs_iteratedDeriv_cos_le_one
    have hb := trig_jetBound hK (N := j) hD hn Real.contDiff_sin Real.abs_iteratedDeriv_sin_le_one
    have HH := (jet_const_smul (hb.bilinear (lsmul ℝ ℝ (E := ℝ³)) (H hj).1 hS)
      hS (by norm_num : |(-1:ℝ)| ≤ 1)).add (ha.bilinear (lsmul ℝ ℝ (E := ℝ³)) (H hj).2 hS) hS
    refine family_of_jet ((HH.mono (le_of_eq (by unfold V rotationBound; ring))).congr ?_)
    intro p hp
    have he := congrArg Prod.snd (family_turn_rate (L := L) (c := c) (e := e) hK n h₁ h₂ p.1 hp.2)
    refine he.trans ?_
    simp only [turnFrame,turnFrequency,neg_smul,one_smul]; rfl

end GPFilament.CurveStep
