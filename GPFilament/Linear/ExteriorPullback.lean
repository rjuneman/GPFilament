/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.ExteriorAnnulus
public import GPFilament.Linear.ExteriorRectangle

/-! # The transverse mean and oscillation of a function in a controlled tube -/

@[expose] public noncomputable section

open MeasureTheory Set Function Filter Metric EuclideanSpace
open scoped ContDiff Interval Topology Real InnerProductSpace Matrix

namespace GPFilament.Exterior

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {K L ρ lam : ℝ} {c e₁ e₂ : ℝ → ℝ³}

def quarterTurn (z : ℝ²) : ℝ² := !₂[-z 1,z 0]

theorem norm_quarterTurn (z : ℝ²) : ‖quarterTurn z‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,Fin.sum_univ_two]
  simp only [quarterTurn,Matrix.cons_val_zero,Matrix.cons_val_one,neg_sq,add_comm]

def tubeSpeedBound (K : ℝ) : ℝ := 3/2 + max K 0

theorem tubeSpeedBound_nonneg (K : ℝ) : 0 ≤ tubeSpeedBound K :=
  add_nonneg (by norm_num) (le_max_right _ _)

theorem connection_mul_norm_le (h : IsControlledTube K L ρ lam c e₁ e₂)
    (s : ℝ) {z : ℝ²} (hz : ‖z‖ ≤ ρ) :
    |frameConnection e₁ e₂ s| * ‖z‖ ≤ max K 0 * lam := by
  exact ((mul_le_mul_of_nonneg_left hz (abs_nonneg _)).trans (by rw [mul_comm]; exact h.connection s)).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) h.framed.pos.le)

theorem tubeVelocity_bound (h : IsControlledTube K L ρ lam c e₁ e₂)
    (s : ℝ) {z : ℝ²} (hz : ‖z‖ ≤ ρ) :
    ‖deriv c s + z 0 • deriv e₁ s + z 1 • deriv e₂ s‖ ≤ tubeSpeedBound K * lam := by
  rw [h.framed.tubeVelocity]
  have hN : ‖(-frameConnection e₁ e₂ s*z 1) • e₁ s +
      (frameConnection e₁ e₂ s*z 0) • e₂ s‖ ≤ max K 0*lam := by
    have H : (-frameConnection e₁ e₂ s*z 1) • e₁ s +
        (frameConnection e₁ e₂ s*z 0) • e₂ s =
        frameConnection e₁ e₂ s • ((quarterTurn z) 0 • e₁ s + (quarterTurn z) 1 • e₂ s) := by
      simp only [quarterTurn, Matrix.cons_val_zero, Matrix.cons_val_one]
      module
    rw [H,norm_smul,h.framed.normal_norm,norm_quarterTurn,Real.norm_eq_abs]
    exact connection_mul_norm_le h s hz
  have hh := tubeFactor_bounds h s hz
  have hτ : ‖(lam*tubeFactor lam c e₁ e₂ s z) • framedTangent lam c s‖ ≤ lam*(3/2) := by
    rw [norm_smul,h.framed.norm_tangent,mul_one,Real.norm_of_nonneg (mul_nonneg h.framed.pos.le (by linarith [hh.1]))]
    exact mul_le_mul_of_nonneg_left hh.2 h.framed.pos.le
  rw [add_assoc,← neg_mul]
  refine ((norm_add_le _ _).trans (add_le_add hτ hN)).trans_eq ?_
  unfold tubeSpeedBound
  ring

section Family

variable {F : ℝ³ → ℝ}

def pull (c e₁ e₂ : ℝ → ℝ³) (F : ℝ³ → ℝ) (s : ℝ) (z : ℝ²) : ℝ :=
  F (tubePoint c e₁ e₂ s z)

def pullGrad (c e₁ e₂ : ℝ → ℝ³) (F : ℝ³ → ℝ) (s : ℝ) (z : ℝ²) : ℝ :=
  ‖fderiv ℝ F (tubePoint c e₁ e₂ s z)‖

/-- The probability mean in radius and angle, corresponding to the radial density `1 / ‖z‖`. -/
def tubeMean (c e₁ e₂ : ℝ → ℝ³) (F : ℝ³ → ℝ) (r s : ℝ) : ℝ :=
  intervalMean r (2*r) (fun t ↦ intervalMean (-π) π (fun θ ↦ pull c e₁ e₂ F s (polar t θ)))

def annularEnergy (c e₁ e₂ : ℝ → ℝ³) (F : ℝ³ → ℝ) (r s : ℝ) : ℝ :=
  ∫ z in annulus r (2*r), pullGrad c e₁ e₂ F s z ^ 2

theorem pull_smooth (h : IsControlledTube K L ρ lam c e₁ e₂) {r : ℝ}
    (hF : ContDiffOn ℝ 1 F {x | r/2 < axisDist c x}) :
    ContDiffOn ℝ 1 (uncurry (pull c e₁ e₂ F)) (univ ×ˢ annulus (r/2) ρ) := by
  exact hF.comp ((tubePoint_smooth h.framed).of_le (by simp)).contDiffOn
    (fun p hp ↦ by
      change r/2 < axisDist c (tubePoint c e₁ e₂ p.1 p.2)
      rw [axisDist_tubePoint h p.1 hp.2.2]
      exact hp.2.1)

theorem pullGrad_continuous (h : IsControlledTube K L ρ lam c e₁ e₂) {r : ℝ}
    (hF : ContDiffOn ℝ 1 F {x | r/2 < axisDist c x}) :
    ContinuousOn (uncurry (pullGrad c e₁ e₂ F)) (univ ×ˢ annulus (r/2) ρ) := by
  have ho : IsOpen {x | r/2 < axisDist c x} := isOpen_lt continuous_const (continuous_axisDist c)
  exact ((hF.fderiv_of_isOpen ho (by norm_num : (0:ℕ∞ω)+1 ≤ 1)).continuousOn.norm.comp
    (tubePoint_smooth h.framed).continuous.continuousOn
    (fun p hp ↦ by
      change r/2 < axisDist c (tubePoint c e₁ e₂ p.1 p.2)
      rw [axisDist_tubePoint h p.1 hp.2.2]
      exact hp.2.1))

theorem pull_deriv_s (h : IsControlledTube K L ρ lam c e₁ e₂) {r : ℝ}
    (hF : ContDiffOn ℝ 1 F {x | r/2 < axisDist c x})
    (s : ℝ) {z : ℝ²} (hz : z ∈ annulus (r/2) ρ) :
    ‖deriv (pull c e₁ e₂ F · z) s‖ ≤ tubeSpeedBound K * lam * pullGrad c e₁ e₂ F s z := by
  have ho : IsOpen {x | r/2 < axisDist c x} := isOpen_lt continuous_const (continuous_axisDist c)
  have hx : r/2 < axisDist c (tubePoint c e₁ e₂ s z) := by rw [axisDist_tubePoint h s hz.2]; exact hz.1
  have hfd := ((hF.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hX : HasDerivAt (fun u : ℝ ↦ (u,z)) (1,0) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s z)
  have hD := (hfd.comp (s,z) (h.framed.hasFDerivAt_tubePoint s z)).comp_hasDerivAt s hX
  rw [show deriv (pull c e₁ e₂ F · z) s = _ from hD.deriv]
  change ‖fderiv ℝ F (tubePoint c e₁ e₂ s z)
    (tubeLinear (deriv c s + z 0 • deriv e₁ s + z 1 • deriv e₂ s) (e₁ s) (e₂ s) (1,0))‖ ≤ _
  simp only [tubeLinear_apply,one_smul,WithLp.ofLp_zero,Pi.zero_apply,zero_smul,add_zero]
  exact ((fderiv ℝ F _).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left (tubeVelocity_bound h s hz.2.le) (norm_nonneg _)).trans_eq (mul_comm _ _))

theorem pull_normal_deriv (h : IsControlledTube K L ρ lam c e₁ e₂) {r : ℝ}
    (hF : ContDiffOn ℝ 1 F {x | r/2 < axisDist c x})
    (s : ℝ) {z : ℝ²} (hz : z ∈ annulus (r/2) ρ) (w : ℝ²) :
    ‖fderiv ℝ (pull c e₁ e₂ F s) z w‖ ≤ pullGrad c e₁ e₂ F s z * ‖w‖ := by
  have ho : IsOpen {x | r/2 < axisDist c x} := isOpen_lt continuous_const (continuous_axisDist c)
  have hx : r/2 < axisDist c (tubePoint c e₁ e₂ s z) := by rw [axisDist_tubePoint h s hz.2]; exact hz.1
  have hfd := ((hF.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hD := (hfd.comp (s,z) (h.framed.hasFDerivAt_tubePoint s z)).comp z (hasFDerivAt_prodMk_right s z)
  rw [show fderiv ℝ (pull c e₁ e₂ F s) z = _ from hD.fderiv]
  change ‖fderiv ℝ F (tubePoint c e₁ e₂ s z)
    (tubeLinear (deriv c s + z 0 • deriv e₁ s + z 1 • deriv e₂ s) (e₁ s) (e₂ s) (0,w))‖ ≤ _
  rw [tubeLinear_apply,zero_smul,zero_add]
  have H := (fderiv ℝ F (tubePoint c e₁ e₂ s z)).le_opNorm (w 0 • e₁ s + w 1 • e₂ s)
  rwa [h.framed.normal_norm] at H

theorem pull_normal_norm (h : IsControlledTube K L ρ lam c e₁ e₂) {r : ℝ}
    (hF : ContDiffOn ℝ 1 F {x | r/2 < axisDist c x})
    (s : ℝ) {z : ℝ²} (hz : z ∈ annulus (r/2) ρ) :
    ‖fderiv ℝ (pull c e₁ e₂ F s) z‖ ≤ pullGrad c e₁ e₂ F s z :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (pull_normal_deriv h hF s hz)

theorem polarPull_smooth (h : IsControlledTube K L ρ lam c e₁ e₂) {r : ℝ} (hr : 0 < r)
    (hF : ContDiffOn ℝ 1 F {x | r/2 < axisDist c x}) :
    ContDiffOn ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ pull c e₁ e₂ F q.1.1 (polar q.1.2 q.2))
      ((univ ×ˢ Ioo (r/2) ρ) ×ˢ univ) := by
  let X (q : (ℝ × ℝ) × ℝ) := (q.1.1,polar q.1.2 q.2)
  have hX : ContDiff ℝ 1 X := contDiff_fst.fst.prodMk
    ((contDiff_uncurry_polar.of_le (by simp)).comp (contDiff_fst.snd.prodMk contDiff_snd))
  exact (pull_smooth h hF).comp hX.contDiffOn (fun p hp ↦ ⟨hp.1.1,by
    change r/2 < ‖polar p.1.2 p.2‖ ∧ ‖polar p.1.2 p.2‖ < ρ
    rw [norm_polar_of_pos ((half_pos hr).trans hp.1.2.1)]
    exact hp.1.2⟩)

theorem annularEnergy_nonneg (r s : ℝ) : 0 ≤ annularEnergy c e₁ e₂ F r s :=
  integral_nonneg fun _ ↦ sq_nonneg _

end Family

end GPFilament.Exterior
