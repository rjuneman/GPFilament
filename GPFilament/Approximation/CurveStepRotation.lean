/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CurveStepGeometry
import GPFilament.Phase.ProjectionIdentity
import GPFilament.Inner.RelativePhaseTurn

/-! # Rotation of velocities and of the normal-plane equation -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff InnerProductSpace Matrix Real

namespace GPFilament.CurveStep

open ModulationTime MotionTaylor PhaseKernel ChartMotion RelativePhase EuclideanSpace

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def normalTurn (θ : ℝ) : ℝ² →L[ℝ] ℝ² :=
  Real.cos θ • ContinuousLinearMap.id ℝ ℝ² -
    Real.sin θ • (planeRotation (Real.pi/2)).toLinearIsometry.toContinuousLinearMap

private theorem quarter_eq (v : ℝ²) : planeRotation (Real.pi/2) v = rotPlane v := by
  rw [planeRotation_apply]
  simp [Real.cos_pi_div_two,Real.sin_pi_div_two,rotPlane]

theorem normalTurn_apply (θ : ℝ) (v : ℝ²) :
    normalTurn θ v = Real.cos θ • v - Real.sin θ • rotPlane v := by
  change Real.cos θ • v - Real.sin θ • planeRotation (Real.pi/2) v = _
  rw [quarter_eq]

theorem normalComponents_turn {L : ℝ} (n : ℤ) (e₁ e₂ : ℝ → ℝ³) (s : ℝ) (v : ℝ³) :
    normalComponents (turnFrame L n e₁ e₂).1 (turnFrame L n e₁ e₂).2 s v =
      normalTurn (turnFrequency L n*s) (normalComponents e₁ e₂ s v) := by
  rw [normalTurn_apply]
  ext i
  fin_cases i <;> simp [normalComponents,turnFrame,turnFrequency,rotPlane,
    inner_add_right,real_inner_smul_right]
  ring

private theorem rotPlane_turn (θ : ℝ) (v : ℝ²) : rotPlane (normalTurn θ v) = normalTurn θ (rotPlane v) := by
  simp only [normalTurn_apply]
  ext i
  fin_cases i <;> simp [rotPlane]
  ring

theorem curveDefect_turn {L lam ε R : ℝ} (w : ℝ → ℝ) (n : ℤ)
    (γ e₁ e₂ X : ℝ → ℝ³) (s : ℝ) :
    curveDefect w L lam ε R γ (turnFrame L n e₁ e₂).1 (turnFrame L n e₁ e₂).2 X s =
      normalTurn (turnFrequency L n*s) (curveDefect w L lam ε R γ e₁ e₂ X s) := by
  have H (a b : ℝ → ℝ³) :
      normalCurvature lam γ a b s =
        (lam^2)⁻¹ • normalComponents a b s (deriv (deriv γ) s) := by
    ext i
    fin_cases i <;> simp [normalCurvature,normalComponents,div_eq_inv_mul]
  simp only [curveDefect,normalComponents_turn,H]
  have hs (a : ℝ) (x : ℝ²) : rotPlane (a • x) = a • rotPlane x := projection_rot_smul a x
  simp only [hs,rotPlane_turn,map_add,map_smul]

def rotationBound (k : ℕ) (D : ℝ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : ℝ :=
  2 * ‖lsmul ℝ ℝ (E := E)‖ * (2:ℝ)^k * D^k

theorem rotationBound_nonneg (k : ℕ) {D : ℝ} (hD : 0 ≤ D)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : 0 ≤ rotationBound k D E := by
  unfold rotationBound
  positivity

theorem normal_turn_bound {L : ℝ} {n : ℤ} {T D B : ℝ} {k : ℕ}
    (hT : 0 < T) (hD : 1 ≤ D) (hn : |turnFrequency L n| ≤ D)
    {f : ℝ → ℝ → ℝ²} (hf : JetBound k (Slab T) (uncurry f) B) :
    JetBound k (Slab T) (uncurry fun s t ↦ normalTurn (turnFrequency L n*s) (f s t))
      (rotationBound k D ℝ² * B) := by
  let S := Slab T
  have hS := unique hT
  let Q := (planeRotation (Real.pi/2)).toLinearIsometry.toContinuousLinearMap
  have hQ : ‖Q‖ ≤ 1 := by
    refine Q.opNorm_le_bound zero_le_one fun x ↦ ?_
    change ‖planeRotation (Real.pi/2) x‖ ≤ 1*‖x‖
    rw [LinearIsometryEquiv.norm_map,one_mul]
  have ha := trig_jetBound (uniqueDiffOn_Icc hT) (N := k) hD hn
    Real.contDiff_cos Real.abs_iteratedDeriv_cos_le_one
  have hb := trig_jetBound (uniqueDiffOn_Icc hT) (N := k) hD hn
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
    rw [normalTurn_apply,quarter_eq,neg_one_smul,sub_eq_add_neg]

private theorem turn_time_rate {T A c L : ℝ} (hT : 0 < T) (hA : 0 < A) (n : ℤ)
    {e₁ e₂ : ℝ → Parameter → ℝ³}
    (h₁ : ContDiffOn ℝ ∞ (uncurry e₁) (Domain (params T A)))
    (h₂ : ContDiffOn ℝ ∞ (uncurry e₂) (Domain (params T A)))
    (s : ℝ) {v : Parameter} (hv : v ∈ params T A) :
    (timeRate T A c (fun s v ↦ (turnFrame L n (e₁ · v) (e₂ · v)).1 s) s v,
      timeRate T A c (fun s v ↦ (turnFrame L n (e₁ · v) (e₂ · v)).2 s) s v) =
      ((turnFrame L n (timeRate T A c e₁ · v) (timeRate T A c e₂ · v)).1 s,
        (turnFrame L n (timeRate T A c e₁ · v) (timeRate T A c e₂ · v)).2 s) := by
  let a := Real.cos (turnFrequency L n*s)
  let b := Real.sin (turnFrequency L n*s)
  let u := e₁ s
  let w := e₂ s
  have hu := smooth_param_slice h₁ s
  have hw := smooth_param_slice h₂ s
  have hK := params_unique hT hA
  have hu' := (hu v hv).differentiableWithinAt (by simp)
  have hw' := (hw v hv).differentiableWithinAt (by simp)
  change (c⁻¹ • fderivWithin ℝ (a • u + b • w) (params T A) v tangentTime,
      c⁻¹ • fderivWithin ℝ ((-b) • u + a • w) (params T A) v tangentTime) =
    (a • (c⁻¹ • fderivWithin ℝ u (params T A) v tangentTime) +
      b • (c⁻¹ • fderivWithin ℝ w (params T A) v tangentTime),
      -b • (c⁻¹ • fderivWithin ℝ u (params T A) v tangentTime) +
      a • (c⁻¹ • fderivWithin ℝ w (params T A) v tangentTime))
  rw [fderivWithin_add (hK v hv) (hu'.const_smul _) (hw'.const_smul _),
    fderivWithin_add (hK v hv) (hu'.const_smul _) (hw'.const_smul _)]
  simp only [fderivWithin_const_smul (hK v hv) hu',fderivWithin_const_smul (hK v hv) hw',
    add_apply, smul_apply, smul_add, smul_smul]
  simp only [u,w,mul_comm c⁻¹]

theorem turned_rate_bounds {L T A c D : ℝ} {n : ℤ} {k : ℕ} {M : ℕ → ℝ}
    (hT : 0 < T) (hA : 0 < A) (hD : 1 ≤ D) (hn : |turnFrequency L n| ≤ D)
    {e₁ e₂ : ℝ → Parameter → ℝ³}
    (h₁ : ContDiffOn ℝ ∞ (uncurry e₁) (Domain (params T A)))
    (h₂ : ContDiffOn ℝ ∞ (uncurry e₂) (Domain (params T A)))
    (hr₁ : IsBoundedFamily k M (params T A) (timeRate T A c e₁))
    (hr₂ : IsBoundedFamily k M (params T A) (timeRate T A c e₂)) :
    let V (j : ℕ) := rotationBound j D ℝ³ * orderBound M j
    IsBoundedFamily k V (params T A) (timeRate T A c (fun s v ↦ (turnFrame L n (e₁ · v) (e₂ · v)).1 s)) ∧
    IsBoundedFamily k V (params T A) (timeRate T A c (fun s v ↦ (turnFrame L n (e₁ · v) (e₂ · v)).2 s)) := by
  intro V
  let K := params T A
  have hK := params_unique hT hA
  have hS : UniqueDiffOn ℝ (Domain K) := uniqueDiffOn_univ.prod hK
  have H {j : ℕ} (hj : j ≤ k) :
      JetBound j (Domain K) (uncurry (timeRate T A c e₁)) (orderBound M j) ∧
        JetBound j (Domain K) (uncurry (timeRate T A c e₂)) (orderBound M j) := by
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
    exact congrArg Prod.fst (turn_time_rate (L := L) (c := c) hT hA n h₁ h₂ p.1 hp.2)
  · intro j hj
    have ha := trig_jetBound hK (N := j) hD hn Real.contDiff_cos Real.abs_iteratedDeriv_cos_le_one
    have hb := trig_jetBound hK (N := j) hD hn Real.contDiff_sin Real.abs_iteratedDeriv_sin_le_one
    have HH := (jet_const_smul (hb.bilinear (lsmul ℝ ℝ (E := ℝ³)) (H hj).1 hS)
      hS (by norm_num : |(-1:ℝ)| ≤ 1)).add (ha.bilinear (lsmul ℝ ℝ (E := ℝ³)) (H hj).2 hS) hS
    refine family_of_jet ((HH.mono (le_of_eq (by unfold V rotationBound; ring))).congr ?_)
    intro p hp
    have he := congrArg Prod.snd (turn_time_rate (L := L) (c := c) hT hA n h₁ h₂ p.1 hp.2)
    refine he.trans ?_
    simp only [turnFrame,turnFrequency,neg_smul,one_smul]
    rfl

end GPFilament.CurveStep
