/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.RelativePhaseLimit
public import GPFilament.Inner.RelativePhaseTurn

/-! # Periodicity and the change of the axis phase under a turn -/

@[expose] public noncomputable section

open Set Function Filter MeasureTheory
open scoped ContDiff InnerProductSpace Matrix Real Topology ComplexConjugate

namespace GPFilament.RelativePhase

open PhaseKernel EuclideanSpace

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem slice_periodic_deriv {f : ℝ → ℝ³} {L : ℝ} (hf : Periodic f L) : Periodic (deriv f) L :=
  fun s ↦ (deriv_comp_add_const f L s).symm.trans (congrArg (fun g ↦ deriv g s) (funext hf))

theorem loopField_slice_periodic {L : ℝ} {c : ℝ → ℝ³} (hc : Periodic c L) :
    Periodic (loopField L c) L := by
  have hD := slice_periodic_deriv hc
  have hQ := slice_periodic_deriv hD
  have h₁ (s h : ℝ) : dividedDiff c (s+L) h = dividedDiff c s h := by
    unfold dividedDiff
    apply intervalIntegral.integral_congr
    intro t _
    change deriv c (s+L+t*h) = deriv c (s+t*h)
    rw [add_right_comm s L (t*h),hD (s+t*h)]
  have h₂ (s h : ℝ) : dividedDiffDeriv c (s+L) h = dividedDiffDeriv c s h := by
    unfold dividedDiffDeriv
    apply intervalIntegral.integral_congr
    intro t _
    change t • deriv (deriv c) (s+L+t*h) = t • deriv (deriv c) (s+t*h)
    rw [add_right_comm s L (t*h),hQ (s+t*h)]
  intro s
  unfold loopField
  apply intervalIntegral.integral_congr
  intro t _
  simp only [fieldNumerator,h₁,h₂]

theorem phaseJet_periodic {L lam : ℝ} {c e₁ e₂ : ℝ → ℝ³}
    (hc : Periodic c L) (h₁ : Periodic e₁ L) (h₂ : Periodic e₂ L) (z : ℝ²) :
    Periodic (fun s ↦ phaseJet L lam c e₁ e₂ s z) L := by
  have hQ := slice_periodic_deriv (slice_periodic_deriv hc)
  intro s
  change phaseJet L lam c e₁ e₂ (s+L) z = phaseJet L lam c e₁ e₂ s z
  simp only [phaseJet,normalCurvature,hQ s,h₁ s,h₂ s,loopField_slice_periodic hc s]

theorem normalError_periodic {L lam : ℝ} {c e₁ e₂ : ℝ → ℝ³}
    (hc : Periodic c L) (h₁ : Periodic e₁ L) (h₂ : Periodic e₂ L) (z : ℝ²) :
    Periodic (fun s ↦ normalError L lam c e₁ e₂ s z) L := by
  have hQ := slice_periodic_deriv (slice_periodic_deriv hc)
  intro s
  change normalError L lam c e₁ e₂ (s+L) z = normalError L lam c e₁ e₂ s z
  simp only [normalError,tubePoint,biotSavartMain,normalCurvature,hc s,h₁ s,h₂ s,hQ s,loopField_slice_periodic hc s]

theorem correctedPhase_periodic {L lam : ℝ} {c e₁ e₂ : ℝ → ℝ³}
    (hc : Periodic c L) (h₁ : Periodic e₁ L) (h₂ : Periodic e₂ L) (z : ℝ²) :
    Periodic (fun s ↦ correctedPhase L lam c e₁ e₂ s z) L := by
  intro s
  change correctedPhase L lam c e₁ e₂ (s+L) z = correctedPhase L lam c e₁ e₂ s z
  simp only [correctedPhase,tubePoint,hc s,h₁ s,h₂ s,phaseJet_periodic hc h₁ h₂ z s]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {L m : ℝ} {M : ℕ → ℝ} {N : ℕ} {K : Set P}
variable {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³}

theorem radialRemainder_periodic (hf : IsTubeFamily L N M m K lam γ e₁ e₂) {v : P} (hv : v ∈ K)
    (z : ℝ²) :
    Periodic (fun s ↦ radialRemainder (familyError L lam γ e₁ e₂) (s,v) z) L := by
  obtain ⟨hc,h₁,h₂⟩ := hf.periodic v hv
  intro s
  unfold radialRemainder
  apply intervalIntegral.integral_congr
  intro t _
  simp only [radialIntegrand,familyError,normalError_periodic hc h₁ h₂ (t • z) s]

theorem axisValue_periodic (hf : IsTubeFamily L N M m K lam γ e₁ e₂) {v : P} (hv : v ∈ K) (ρ : ℝ) :
    Periodic (fun s ↦ axisValue (familyCorrected L lam γ e₁ e₂) (familyError L lam γ e₁ e₂) ρ (s,v)) L := by
  obtain ⟨hc,h₁,h₂⟩ := hf.periodic v hv
  intro s
  change axisValue (familyCorrected L lam γ e₁ e₂) (familyError L lam γ e₁ e₂) ρ (s+L,v) =
    axisValue (familyCorrected L lam γ e₁ e₂) (familyError L lam γ e₁ e₂) ρ (s,v)
  have he := radialRemainder_periodic hf hv (radialAnchor ρ) s
  change radialRemainder _ (s+L,v) (radialAnchor ρ) = radialRemainder _ (s,v) (radialAnchor ρ) at he
  simp only [axisValue,he,familyCorrected,correctedPhase_periodic hc h₁ h₂ (radialAnchor ρ) s]

theorem turn_tubePoint {L : ℝ} (n : ℤ) (c e₁ e₂ : ℝ → ℝ³) (s : ℝ) (z : ℝ²) :
    tubePoint c (turnFrame L n e₁ e₂).1 (turnFrame L n e₁ e₂).2 s z =
      tubePoint c e₁ e₂ s (planeRotation (turnFrequency L n*s) z) := by
  let a := Real.cos (turnFrequency L n*s)
  let b := Real.sin (turnFrequency L n*s)
  have h₀ : planeRotation (turnFrequency L n*s) z 0 = a*z 0-b*z 1 := by
    rw [planeRotation_apply]
    rfl
  have h₁ : planeRotation (turnFrequency L n*s) z 1 = b*z 0+a*z 1 := by
    rw [planeRotation_apply]
    rfl
  change c s + z 0 • (a • e₁ s + b • e₂ s) + z 1 • (-b • e₁ s + a • e₂ s) =
    c s + planeRotation (turnFrequency L n*s) z 0 • e₁ s + planeRotation (turnFrequency L n*s) z 1 • e₂ s
  rw [h₀,h₁]
  module

theorem polarUnit_rotation (α : ℝ) (z : ℝ²) :
    polarUnit (planeRotation α z) = unitExp α * polarUnit z := by
  rw [polarUnit,(planeRotation α).norm_map,polarUnit,← mul_div_assoc]
  congr 1
  rw [planeToComplex_apply,planeToComplex_apply,unitExp,mul_comm Complex.I,Complex.exp_mul_I,planeRotation_apply]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,add_comm]

theorem phaseJet_ray_limit {L lam : ℝ} (hL : 0 < L) (hlam : 0 < lam)
    (c e₁ e₂ : ℝ → ℝ³) (s : ℝ) {z : ℝ²} (hz : 0 < ‖z‖) :
    Tendsto (fun t : ℝ ↦ phaseJet L lam c e₁ e₂ s (t • z)) (𝓝[>] 0) (𝓝 0) := by
  let A := ⟪rotPlane (normalCurvature lam c e₁ e₂ s),z⟫_ℝ
  let B := ⟪loopField L c s,z 0 • e₁ s + z 1 • e₂ s⟫_ℝ
  let a := Real.log (L*lam/‖z‖)
  let f (t : ℝ) := (1/2:ℝ) * (A*(t*a-t*Real.log t) + t*B)
  have hF : Continuous f := by
    exact continuous_const.mul (continuous_const.mul
      ((continuous_id.mul continuous_const).sub Real.continuous_mul_log) |>.add
      (continuous_id.mul continuous_const))
  have hf : f 0 = 0 := by simp [f]
  have htend := (hF.continuousAt (x := (0:ℝ))).tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  rw [hf] at htend
  apply htend.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hlog : Real.log (L*lam/(t*‖z‖)) = a-Real.log t := by
    rw [show L*lam/(t*‖z‖) = (L*lam/‖z‖)/t from by ring,
      Real.log_div (div_pos (mul_pos hL hlam) hz).ne' ht.ne']
  change f t = phaseJet L lam c e₁ e₂ s (t • z)
  unfold f phaseJet
  rw [norm_smul,Real.norm_of_nonneg ht.le,hlog,real_inner_smul_right]
  simp only [PiLp.smul_apply,smul_eq_mul,mul_smul,← smul_add,real_inner_smul_right,A,B]
  ring

theorem polarUnit_smul {t : ℝ} (ht : 0 < t) (z : ℝ²) :
    polarUnit (t • z) = polarUnit z := by
  rw [polarUnit,polarUnit,map_smul,norm_smul,Real.norm_of_nonneg ht.le,Complex.ofReal_mul,Complex.real_smul]
  exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr ht.ne')

theorem loopPhase_corrected {L lam : ℝ} (c e₁ e₂ : ℝ → ℝ³) (s : ℝ) {z : ℝ²} (hz : 0 < ‖z‖) :
    loopPhase L c (tubePoint c e₁ e₂ s z) =
      polarUnit z * (correctedPhase L lam c e₁ e₂ s z * unitExp (phaseJet L lam c e₁ e₂ s z)) := by
  have hp : polarUnit z * conj (polarUnit z) = 1 := by
    rw [Complex.mul_conj',polarUnit_norm hz]
    norm_num
  have hunit : unitExp (phaseJet L lam c e₁ e₂ s z) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [unitExp_norm]; norm_num)
  rw [correctedPhase,unitExp_neg,mul_assoc (_ * _),inv_mul_cancel₀ hunit,mul_one,mul_left_comm,hp,mul_one]

theorem loopPhase_ray_limit {L lam : ℝ} (hL : 0 < L) (hlam : 0 < lam)
    {c e₁ e₂ : ℝ → ℝ³} {s : ℝ} {z : ℝ²} (hz : 0 < ‖z‖) {b : ℂ}
    (h : Tendsto (fun t : ℝ ↦ correctedPhase L lam c e₁ e₂ s (t • z)) (𝓝[>] 0) (𝓝 b)) :
    Tendsto (fun t : ℝ ↦ loopPhase L c (tubePoint c e₁ e₂ s (t • z))) (𝓝[>] 0)
      (𝓝 (polarUnit z * b)) := by
  have hE : Continuous unitExp := by unfold unitExp; fun_prop
  have H := h.mul (hE.continuousAt.tendsto.comp (phaseJet_ray_limit hL hlam c e₁ e₂ s hz))
  have HH := H.const_mul (polarUnit z)
  have he : (fun t : ℝ ↦ polarUnit z * (correctedPhase L lam c e₁ e₂ s (t • z) *
    unitExp (phaseJet L lam c e₁ e₂ s (t • z)))) =ᶠ[𝓝[>] 0]
      fun t ↦ loopPhase L c (tubePoint c e₁ e₂ s (t • z)) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have htz : 0 < ‖t • z‖ := by rw [norm_smul,Real.norm_of_nonneg ht.le]; exact mul_pos ht hz
    rw [loopPhase_corrected c e₁ e₂ s htz,polarUnit_smul ht]
  simpa only [unitExp,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one] using HH.congr' he

theorem axis_turn {L lam ρ σ : ℝ} (hL : 0 < L) (hlam : 0 < lam) (hρ : 0 < ρ) (hσ : 0 < σ)
    (n : ℤ) {c e₁ e₂ : ℝ → ℝ³} {s : ℝ} {b b' : ℂ}
    (h : ∀ z ∈ puncturedDisc ρ,
      Tendsto (fun t : ℝ ↦ correctedPhase L lam c e₁ e₂ s (t • z)) (𝓝[>] 0) (𝓝 b))
    (h' : ∀ z ∈ puncturedDisc σ,
      Tendsto (fun t : ℝ ↦ correctedPhase L lam c (turnFrame L n e₁ e₂).1
        (turnFrame L n e₁ e₂).2 s (t • z)) (𝓝[>] 0) (𝓝 b')) :
    b' = unitExp (turnFrequency L n*s) * b := by
  let z := radialAnchor (min ρ σ)
  let α := turnFrequency L n*s
  have hz := radialAnchor_mem (lt_min hρ hσ)
  have hzσ : z ∈ puncturedDisc σ := ⟨hz.1,hz.2.trans_le (min_le_right _ _)⟩
  have hzρ : planeRotation α z ∈ puncturedDisc ρ := by
    change 0 < ‖planeRotation α z‖ ∧ ‖planeRotation α z‖ < ρ
    rw [(planeRotation α).norm_map]
    exact ⟨hz.1,hz.2.trans_le (min_le_left _ _)⟩
  have H := loopPhase_ray_limit hL hlam hzρ.1 (h _ hzρ)
  have H' := loopPhase_ray_limit hL hlam hzσ.1 (h' _ hzσ)
  have he : (fun t : ℝ ↦ loopPhase L c (tubePoint c (turnFrame L n e₁ e₂).1
      (turnFrame L n e₁ e₂).2 s (t • z))) =
      fun t ↦ loopPhase L c (tubePoint c e₁ e₂ s (t • planeRotation α z)) := by
    funext t
    rw [turn_tubePoint]
    change loopPhase L c (tubePoint c e₁ e₂ s (planeRotation α (t • z))) = _
    rw [map_smul]
  rw [he] at H'
  have heq := tendsto_nhds_unique H' H
  rw [polarUnit_rotation,mul_assoc (unitExp α),mul_left_comm (unitExp α)] at heq
  exact mul_left_cancel₀ (polarUnit_nonzero hz.1) heq

end GPFilament.RelativePhase

end
